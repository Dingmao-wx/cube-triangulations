import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.MeanInequalities

open Real Module
namespace CubeEfficiency

variable {n : ℕ}

theorem hadamard_columns (A : Matrix (Fin n) (Fin n) ℝ) :
    |A.det| ≤ ∏ i, √(∑ j, A j i ^ 2) := by
  letI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) := ⟨finrank_euclideanSpace_fin⟩
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun i => (fun j => A j i)
  have h := b.toBasis.orientation.abs_volumeForm_apply_le v
  have hm : b.toBasis.toMatrix v = A := by
    ext j i
    rw [Basis.toMatrix_apply]
    change b.toBasis.equivFun (v i) j = _
    rw [OrthonormalBasis.coe_toBasis_repr]
    exact EuclideanSpace.basisFun_repr (Fin n) ℝ (v i) j
  rw [Orientation.volumeForm_robust' _ b, Basis.det_apply, hm] at h
  simpa [EuclideanSpace.norm_eq, v] using h

variable (p : Fin (n+1) → ℝ) (v : Fin (n+1) → Fin n → ℝ)

def centroid (i : Fin n) : ℝ := ∑ j, p j * v j i

noncomputable def centeredMatrix : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.of fun j => Fin.cases (√(p j)) (fun i => √(p j) * (v j i - centroid p v i))

variable (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1)
include hp hs

theorem centered_first : ∑ j, centeredMatrix p v j 0 ^ 2 = 1 := by
  simpa [centeredMatrix, Real.sq_sqrt (hp _)] using hs

theorem centered_variance (i : Fin n) :
    ∑ j, centeredMatrix p v j i.succ ^ 2 =
      (∑ j, p j * v j i ^ 2) - centroid p v i ^ 2 := by
  let μ := centroid p v i
  calc
    _ = ∑ j, (p j * v j i ^ 2 - 2 * μ * (p j * v j i) + μ ^ 2 * p j) := by
      apply Finset.sum_congr rfl
      intro j _
      simp [centeredMatrix, mul_pow, Real.sq_sqrt (hp j), μ]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hs]
      unfold μ centroid
      ring

variable (hv : ∀ j i, v j i ∈ Set.Icc (0 : ℝ) 1)
include hv

theorem centered_column_le (i : Fin n) :
    ∑ j, centeredMatrix p v j i.succ ^ 2 ≤ centroid p v i * (1 - centroid p v i) := by
  rw [centered_variance p v hp hs i]
  have h : ∑ j, p j * v j i ^ 2 ≤ centroid p v i := by
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_of_le_one_right (hv j i).1 (hv j i).2) (hp j)
  linarith

theorem centered_det_le :
    |(centeredMatrix p v).det| ≤ ∏ i, √(centroid p v i * (1 - centroid p v i)) := by
  refine (hadamard_columns _).trans ?_
  rw [Fin.prod_univ_succ, centered_first p v hp hs, Real.sqrt_one, one_mul]
  exact Finset.prod_le_prod (fun _ _ => Real.sqrt_nonneg _)
    (fun i _ => Real.sqrt_le_sqrt (centered_column_le p v hp hs hv i))



omit hp hs hv

def unweightedCentered : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.of fun j => Fin.cases 1 (fun i => v j i - centroid p v i)

theorem centered_det_factor :
    (centeredMatrix p v).det = (∏ j, √(p j)) * (unweightedCentered p v).det := by
  have h : centeredMatrix p v =
      Matrix.diagonal (fun j => √(p j)) * unweightedCentered p v := by
    ext j i
    rw [Matrix.diagonal_mul]
    cases i using Fin.cases <;> simp [centeredMatrix, unweightedCentered]
  rw [h, Matrix.det_mul, Matrix.det_diagonal]

include hp hs
theorem scaled_probability_prod :
    ∏ j, ((n : ℝ) + 1) * p j ≤ 1 := by
  let z := fun j => ((n : ℝ) + 1) * p j
  have hz : ∀ j, 0 ≤ z j := fun j => mul_nonneg (by positivity) (hp j)
  have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ => 1) z
    (fun _ _ => zero_le_one) (by simp; positivity) (fun j _ => hz j)
  have hsum : ∑ j, z j = (n : ℝ) + 1 := by simp [z, ← Finset.mul_sum, hs]
  have hm : (n : ℝ) + 1 ≠ 0 := by positivity
  simp [hsum, div_self hm] at h
  have ht := Real.rpow_le_rpow (Real.rpow_nonneg (Finset.prod_nonneg (fun j _ => hz j)) _) h
    (show 0 ≤ (n : ℝ) + 1 by positivity)
  rw [← Real.rpow_mul (Finset.prod_nonneg (fun j _ => hz j)), inv_mul_cancel₀ hm,
    Real.rpow_one, Real.one_rpow] at ht
  exact ht

include hv

/-- Centroid bound conditional on the simplex volume identity and the integral estimate. -/
theorem centroid_volume_le (volB volS : ℝ)
    (hdet : |(unweightedCentered p v).det| = (n.factorial : ℝ) * volS)
    (hJ : volB ≤ volS * ∏ j, ((n : ℝ) + 1) * p j) :
    volB ≤ √(((n : ℝ) + 1) ^ (n+1)) / n.factorial *
      ∏ i, √(centroid p v i * (1 - centroid p v i)) := by
  let M := ((n : ℝ) + 1) ^ (n+1)
  let P := ∏ j, √(p j)
  let D := ∏ i, √(centroid p v i * (1 - centroid p v i))
  have hP : 0 ≤ P := Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _)
  have hM : 0 ≤ M := by unfold M; positivity
  have he : (∏ j, ((n : ℝ) + 1) * p j) = M * P ^ 2 := by
    simp [M, P, Finset.prod_mul_distrib, ← Finset.prod_pow, Real.sq_sqrt (hp _)]
  have hsmall : M * P ≤ √M := by
    have h := scaled_probability_prod p hp hs
    rw [he] at h
    apply Real.le_sqrt_of_sq_le
    calc
      _ = M * (M * P ^ 2) := by ring
      _ ≤ M := mul_le_of_le_one_right hM h
  have hf : 0 < (n.factorial : ℝ) := by positivity
  have hd : |(centeredMatrix p v).det| = P * ((n.factorial : ℝ) * volS) := by
    rw [centered_det_factor, abs_mul, hdet, abs_of_nonneg hP]
  rw [he] at hJ
  calc
    _ ≤ volS * (M * P ^ 2) := hJ
    _ = (M * P / n.factorial) * |(centeredMatrix p v).det| := by
      rw [hd]
      field_simp
      ring
    _ ≤ √M / n.factorial * D :=
      mul_le_mul (div_le_div_of_nonneg_right hsmall hf.le)
        (centered_det_le p v hp hs hv) (abs_nonneg _) (by positivity)

end CubeEfficiency

