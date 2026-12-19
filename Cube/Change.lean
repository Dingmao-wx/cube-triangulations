import Cube.CubeMoment
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Matrix
namespace CubeEfficiency

theorem integral_mulVec {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (hA : A.det ≠ 0) (f : (I → ℝ) → ℝ) :
    (∫ y, f y) = |A.det| * ∫ u, f (A.mulVec u) := by
  have h : LinearMap.det (toLin' A) ≠ 0 := by rwa [LinearMap.det_toLin']
  let e := ((toLin' A).equivOfDetNeZero h).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have he : (∫ y, f y ∂Measure.map (toLin' A) volume) = ∫ u, f (A.mulVec u) :=
    integral_map_equiv e f
  rw [← he, Measure.map_linearMap_addHaar_pi_eq_smul_addHaar h, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), LinearMap.det_toLin', abs_inv, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hA), one_mul]

variable {n : ℕ}

theorem integral_option_split (g : ℝ × (Fin n → ℝ) → ℝ) :
    (∫ u : Option (Fin n) → ℝ, g (u none, fun j => u (some j))) = ∫ z, g z := by
  have h := volume_measurePreserving_piCongrLeft (fun _ => ℝ) (finSuccEquiv n)
  have k := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  rw [← h.integral_comp' (fun u => g (u none, fun j => u (some j))), ← k.integral_comp' g]
  congr 1

theorem augmented_mulVec (v : Tuple n) (u : Option (Fin n) → ℝ) :
    (augmented v).mulVec u = fun i =>
      u none + ∑ j, u (some j) * (if v i j then 1 else 0) := by
  ext i
  simp [mulVec, dotProduct, Fintype.sum_option, augmented, rows, X, mul_comm]

theorem integral_augmented (v : Tuple n) (hv : (augmented v).det ≠ 0)
    (f : (Option (Fin n) → ℝ) → ℝ) :
    (∫ y, f y) = |(augmented v).det| *
      ∫ z : ℝ × (Fin n → ℝ), f (fun i => z.1 + ∑ j, z.2 j * (if v i j then 1 else 0)) := by
  rw [integral_mulVec _ hv f, ← integral_option_split]
  simp only [augmented_mulVec]

theorem integral_augmented_iterated (v : Tuple n) (hv : (augmented v).det ≠ 0)
    (f : (Option (Fin n) → ℝ) → ℝ)
    (hf : Integrable (fun z : ℝ × (Fin n → ℝ) =>
      f (fun i => z.1 + ∑ j, z.2 j * (if v i j then 1 else 0)))) :
    (∫ y, f y) = |(augmented v).det| *
      ∫ s : ℝ, ∫ a : Fin n → ℝ, f (fun i => s + ∑ j, a j * (if v i j then 1 else 0)) := by
  rw [integral_augmented v hv f]
  exact congrArg (fun x => |(augmented v).det| * x) (integral_prod _ hf)

theorem integrable_mulVec {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (hA : A.det ≠ 0) (f : (I → ℝ) → ℝ) (hf : Integrable f) :
    Integrable (fun u => f (A.mulVec u)) := by
  have h : LinearMap.det (toLin' A) ≠ 0 := by rwa [LinearMap.det_toLin']
  let e := ((toLin' A).equivOfDetNeZero h).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hm : Integrable f (Measure.map (toLin' A) volume) := by
    rw [Measure.map_linearMap_addHaar_pi_eq_smul_addHaar h]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact (integrable_map_equiv e f).mp hm

theorem integrable_augmented (v : Tuple n) (hv : (augmented v).det ≠ 0)
    (f : (Option (Fin n) → ℝ) → ℝ) (hf : Integrable f) :
    Integrable (fun z : ℝ × (Fin n → ℝ) =>
      f (fun i => z.1 + ∑ j, z.2 j * (if v i j then 1 else 0))) := by
  have h := volume_measurePreserving_piCongrLeft (fun _ => ℝ) (finSuccEquiv n)
  have k := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  apply (k.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mp
  have hi := integrable_mulVec _ hv f hf
  simp only [augmented_mulVec] at hi
  exact (h.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hi

theorem integral_augmented_rev (v : Tuple n) (hv : (augmented v).det ≠ 0)
    (f : (Option (Fin n) → ℝ) → ℝ) (hf : Integrable f) :
    (∫ y, f y) = |(augmented v).det| *
      ∫ a : Fin n → ℝ, ∫ s : ℝ, f (fun i => s + ∑ j, a j * (if v i j then 1 else 0)) := by
  rw [integral_augmented v hv f]
  exact congrArg (fun x => |(augmented v).det| * x)
    (integral_prod_symm _ (integrable_augmented v hv f hf))

noncomputable def fit (v : Tuple n) (y : Option (Fin n) → ℝ) :=
  ((augmented v)⁻¹).mulVec y

theorem continuous_fit (v : Tuple n) : Continuous (fit v) :=
  (toLin' ((augmented v)⁻¹)).continuous_of_finiteDimensional

theorem fit_augmented (v : Tuple n) (hv : (augmented v).det ≠ 0) (s : ℝ) (a : Fin n → ℝ) :
    fit v (fun i => s + ∑ j, a j * (if v i j then 1 else 0)) = fun i => Option.elim i s a := by
  let u := fun i => Option.elim i s a
  have h : (augmented v).mulVec u = fun i => s + ∑ j, a j * (if v i j then 1 else 0) :=
    augmented_mulVec v u
  rw [← h, fit, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hv), one_mulVec]

end CubeEfficiency

