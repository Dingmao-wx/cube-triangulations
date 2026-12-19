import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Cube.Layer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
open MeasureTheory Set Real
namespace CubeEfficiency.Sampling
noncomputable section
theorem scalar_mass {k : ℕ} (hk : 0 < k) :
    (∫ s in Icc (0 : ℝ) 1, weight k s) = π - 4 * arcsin (1 / √((k : ℝ) + 2)) := by
  have hp : 0 < (k : ℝ) := by positivity
  let d := 1 + 2 / (k : ℝ)
  let u := fun s : ℝ => (s + 1 / k) / d
  have hd : 0 < d := by unfold d; positivity
  have hu (s) : 1 - u s = (1 - s + 1 / k) / d := by
    unfold u
    field_simp
    unfold d
    field_simp
    ring
  let F := fun s => 2 * arcsin (√(u s))
  have hdv (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) : HasDerivAt F (weight k s) s := by
    rw [uIcc_of_le zero_le_one] at hs
    have ha := hs.1
    have hb := sub_nonneg.mpr hs.2
    have h0 : 0 < u s := by unfold u; positivity
    have h1 : 0 < 1 - u s := by rw [hu]; positivity
    have h2 : √(u s) < 1 := Real.sqrt_lt' one_pos |>.mpr (by linarith)
    have h3 : 0 < √(u s) := by positivity
    have h4 : HasDerivAt u (1 / d) s := ((hasDerivAt_id' s).add_const _).div_const _
    have h5 := ((hasDerivAt_arcsin (by linarith : √(u s) ≠ -1) h2.ne).comp s
      (h4.sqrt h0.ne')).const_mul 2
    convert h5 using 1
    rw [sq_sqrt h0.le, hu, weight]
    unfold u
    rw [sqrt_div (by positivity), sqrt_div (by positivity), sqrt_mul (by positivity)]
    field_simp
    ring_nf
    simp [sq_sqrt hp.le, sq_sqrt hd.le, mul_comm, mul_left_comm, mul_assoc]
  have hi : IntervalIntegrable (weight k) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    unfold weight
    refine continuousOn_const.div (by fun_prop) ?_
    intro s hs
    have ha := hs.1
    have hb := sub_nonneg.mpr hs.2
    positivity
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hdv hi]
  have h0 : u 0 = 1 / ((k : ℝ) + 2) := by unfold u d; field_simp
  have h1 : u 1 = 1 - u 0 := by rw [hu]; simp [u]
  have hn : 0 ≤ u 0 := by rw [h0]; positivity
  have he := arccos_eq_arcsin (sqrt_nonneg (u 0))
  rw [sq_sqrt hn, ← h1, arccos_eq_pi_div_two_sub_arcsin] at he
  unfold F
  rw [← he, h0, sqrt_div zero_le_one, sqrt_one]
  ring

theorem finite_cover_of_tail {n k : ℕ} (hk : 0 < k) {ι : Type} [Fintype ι]
    (v : ι → Fin (n+1) → Fin n → ℝ)
    (hv : ∀ i j, v i j ∈ Icc (0 : Fin n → ℝ) 1)
    (hc : ∀ z ∈ Icc (0 : Fin n → ℝ) 1, ∃ i, z ∈ cell (v i))
    {M : ℝ} (hm : 0 < M)
    (tail : ∀ i, ∀ y ∈ family k (fun j l => v i l j), ∀ r : ℝ,
      volume.real (cell (v i) ∩ {z | r ≤ plane y z}) * exp r ≤ M) :
    (π - 4 * arcsin (1 / √((k : ℝ) + 2))) ^ n /
      (M * ((n+k).choose k : ℝ) * (1 + n * ((k : ℝ) + 2) / 2)) ≤
      (Fintype.card ι : ℝ) := by
  have h := cover_estimate hk v hv hc hm.le tail
  rw [scalar_mass hk] at h
  have hp := Nat.choose_pos (show k ≤ n + k by omega)
  apply (div_le_iff₀ (by positivity)).mpr
  exact h.trans_eq (by ring)

theorem half_le_log {s y : ℝ} (hs : 0 < s) (hy : 0 < y) :
    halfTerm s y ≤ -log s := by
  have h := log_le_sub_one_of_pos (div_pos hs hy)
  rw [log_div hs.ne' hy.ne'] at h
  unfold halfTerm
  linarith

theorem tangent_factor {s y : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    √(s * (1-s)) * exp (tangent s y) ≤ 1 := by
  rcases hs.1.eq_or_lt with h|h
  · simp [← h]
  rcases hs.2.eq_or_lt with h'|h'
  · simp [h']
  have hp := sub_pos.mpr h'
  have ht := add_le_add (half_le_log h hy.1) (half_le_log hp (sub_pos.mpr hy.2))
  have hu : 0 < s * (1-s) := mul_pos h hp
  rw [← exp_log (sqrt_pos.mpr hu), ← exp_add, exp_le_one_iff, log_sqrt hu.le,
    log_mul h.ne' hp.ne']
  unfold tangent
  linarith

theorem tail_of_centroid {n : ℕ} {z y : Fin n → ℝ}
    (hz : z ∈ Icc (0 : Fin n → ℝ) 1) (hy : ∀ j, y j ∈ Ioo (0 : ℝ) 1)
    {M B r : ℝ} (hm : 0 ≤ M)
    (hb : B ≤ M * ∏ j, √(z j * (1-z j))) (hr : r ≤ plane y z) :
    B * exp r ≤ M := by
  have h := Finset.prod_le_one (s := Finset.univ)
    (fun j _ => mul_nonneg (sqrt_nonneg (z j * (1-z j))) (exp_pos (tangent (z j) (y j))).le)
    (fun j _ => tangent_factor ⟨hz.1 j,hz.2 j⟩ (hy j))
  rw [Finset.prod_mul_distrib, ← Real.exp_sum] at h
  refine (mul_le_mul hb (exp_le_exp.mpr hr) (exp_pos _).le
    (mul_nonneg hm (Finset.prod_nonneg fun _ _ => sqrt_nonneg _))).trans ?_
  rw [mul_assoc]
  exact mul_le_of_le_one_right hm h

theorem convex_plane_upper {n : ℕ} (y : Fin n → ℝ) (r : ℝ) :
    Convex ℝ {z | r ≤ plane y z} := by
  intro s hs t ht a b ha hb hab
  change r ≤ plane y s at hs
  change r ≤ plane y t at ht
  change r ≤ plane y (a • s + b • t)
  have he : plane y (a • s + b • t) = a * plane y s + b * plane y t := by
    unfold plane
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, tangent, halfTerm, div_eq_mul_inv]
    rw [show b = 1-a by linarith]
    ring
  rw [he]
  exact (show r = a*r+b*r by rw [← add_mul, hab, one_mul]).le.trans
    (add_le_add (mul_le_mul_of_nonneg_left hs ha) (mul_le_mul_of_nonneg_left ht hb))

theorem cell_tail {n : ℕ} (v : Fin (n+1) → Fin n → ℝ)
    (hv : ∀ j, v j ∈ Icc (0 : Fin n → ℝ) 1) {M : ℝ} (hm : 0 ≤ M)
    (cent : ∀ B ⊆ cell v, IsCompact B → volume B ≠ 0 →
      volume.real B ≤ M * ∏ j, √((⨍ x in B, x ∂volume) j * (1 - (⨍ x in B, x ∂volume) j)))
    (y : Fin n → ℝ) (hy : ∀ j, y j ∈ Ioo (0 : ℝ) 1) (r : ℝ) :
    volume.real (cell v ∩ {z | r ≤ plane y z}) * exp r ≤ M := by
  let B := cell v ∩ {z | r ≤ plane y z}
  change volume.real B * exp r ≤ M
  by_cases h : volume B = 0
  · simpa [Measure.real,h] using hm
  have hc : IsCompact B := (finite_range v).isCompact_convexHull.inter_right
    (isClosed_le continuous_const (plane_continuous y))
  have hcv : Convex ℝ B := (convex_convexHull ℝ _).inter (convex_plane_upper y r)
  have hav : (⨍ x in B, x ∂volume) ∈ B := hcv.set_average_mem hc.isClosed h hc.measure_lt_top.ne
    (ae_restrict_mem hc.measurableSet) (continuous_id.continuousOn.integrableOn_compact hc)
  have hsub : cell v ⊆ Icc 0 1 := convexHull_min (range_subset_iff.mpr hv) (convex_Icc _ _)
  exact tail_of_centroid (hsub hav.1) hy hm (cent B inter_subset_left hc h) hav.2

theorem finite_cover_of_centroid {n k : ℕ} (hk : 0 < k) {ι : Type} [Fintype ι]
    (v : ι → Fin (n+1) → Fin n → ℝ)
    (hv : ∀ i j, v i j ∈ Icc (0 : Fin n → ℝ) 1)
    (hc : ∀ z ∈ Icc (0 : Fin n → ℝ) 1, ∃ i, z ∈ cell (v i))
    {M : ℝ} (hm : 0 < M)
    (cent : ∀ i, ∀ B ⊆ cell (v i), IsCompact B → volume B ≠ 0 →
      volume.real B ≤ M * ∏ j, √((⨍ x in B, x ∂volume) j * (1 - (⨍ x in B, x ∂volume) j))) :
    (π - 4 * arcsin (1 / √((k : ℝ) + 2))) ^ n /
      (M * ((n+k).choose k : ℝ) * (1 + n * ((k : ℝ) + 2) / 2)) ≤
      (Fintype.card ι : ℝ) := by
  apply finite_cover_of_tail hk v hv hc hm
  intro i y hy
  apply cell_tail (v i) (hv i) hm.le (cent i) y
  intro j
  have h := family_bounds (fun a b => v i b a)
    (fun a b => ⟨(hv i b).1 a,(hv i b).2 a⟩) hy j
  have hp : 0 < 1 / ((k : ℝ) + 2) := by positivity
  exact ⟨hp.trans_le h.1,h.2.trans_lt (sub_lt_self _ hp)⟩

end
end CubeEfficiency.Sampling
