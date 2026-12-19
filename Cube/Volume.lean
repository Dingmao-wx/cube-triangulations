import Cube.Definitions
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open Set MeasureTheory
open scoped Classical
namespace CubeEfficiency

/-- Volume under a linear map followed by a translation.
The Haar measure identity also holds for singular matrices. -/
theorem image_volume_bound {n : ℕ} (b : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (s : Set (Fin n → ℝ)) (_hs : MeasurableSet s) :
    volume ((fun y => b + A.mulVec y) '' s) = ENNReal.ofReal |A.det| * volume s := by
  have he : (fun y => b + A.mulVec y) '' s =
      (fun x => -b + x) ⁻¹' ((Matrix.toLin' A) '' s) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, by simp [Matrix.toLin'_apply]⟩
    · rintro ⟨y, hy, he⟩
      exact ⟨y, hy, by simpa [Matrix.toLin'_apply] using congrArg (b + ·) he⟩
  rw [he, measure_preimage_add, Measure.addHaar_image_linearMap, LinearMap.det_toLin']

/-- A uniform volume bound on cells gives a lower bound on their number. -/
theorem sum_cover_bound {n : ℕ} (C : Set (Set (Corner n))) (ht : isTri C)
    (B : ℝ) (hB : 0 ≤ B) (h : ∀ S ∈ C, volume (hull S) ≤ ENNReal.ofReal B) :
    (1 : ℝ) ≤ (Nat.card C : ℝ) * B := by
  have hc : Icc (0 : Fin n → ℝ) 1 ⊆ ⋃ S : C, hull S.val := by
    intro x hx
    obtain ⟨S, hS, hm⟩ := ht.2.2 x hx
    exact mem_iUnion.mpr ⟨⟨S, hS⟩, hm⟩
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) hB)).mp
  calc
    ENNReal.ofReal 1 = volume (Icc (0 : Fin n → ℝ) 1) := by simp [Real.volume_Icc_pi]
    _ ≤ volume (⋃ S : C, hull S.val) := measure_mono hc
    _ ≤ ∑ S : C, volume (hull S.val) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ : C, ENNReal.ofReal B := Finset.sum_le_sum fun S _ => h S.val S.property
    _ = ENNReal.ofReal ((Nat.card C : ℝ) * B) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      simp [Nat.card_eq_fintype_card, nsmul_eq_mul]

end CubeEfficiency
