import Cube.Definitions
import Cube.Height

open MeasureTheory Set CubeHeight
open scoped Classical
namespace CubeEfficiency

theorem choose_height {n : ℕ} (B : ℝ)
    (hB : ∑ v : Tuple n, (∫ h in lowerEvent v, ∏ u, CubeHeight.density (h u)) ≤ B)
    (hmeas : ∀ v : Tuple n, MeasurableSet (lowerEvent v))
    (htri : ∀ᵐ h : Corner n → ℝ, isTri (fullCells h)) :
    ∃ h : Corner n → ℝ, isTri (fullCells h) ∧
      (Nat.card {v : Tuple n // h ∈ lowerEvent v} : ℝ) ≤ B := by
  let d := fun h : Corner n → ℝ => ∏ u, density (h u)
  have hd : Integrable d := integrable_prod_density _
  let f := fun v : Tuple n => (lowerEvent v).indicator d
  have hf (v : Tuple n) : Integrable (f v) := hd.indicator (hmeas v)
  have hi : (∫ h, ∑ v, f v h) ≤ B := by
    rw [integral_finset_sum _ (fun v _ => hf v)]
    unfold f
    simp only [integral_indicator (hmeas _)]
    exact hB
  refine Classical.byContradiction (fun hn => ?_)
  push_neg at hn
  have hm : ∀ᵐ h : Corner n → ℝ, ((⌊B⌋ : ℝ) + 1) * d h ≤ ∑ v, f v h := by
    filter_upwards [htri] with h ht
    have hlt := hn h ht
    have hint : ⌊B⌋ < (Nat.card {v : Tuple n // h ∈ lowerEvent v} : ℤ) :=
      Int.floor_lt.mpr (by simpa using hlt)
    have hle := Int.add_one_le_of_lt hint
    have hreal : (⌊B⌋ : ℝ) + 1 ≤ (Nat.card {v : Tuple n // h ∈ lowerEvent v} : ℝ) := by
      exact_mod_cast hle
    have hpos : 0 ≤ d h := Finset.prod_nonneg (fun _ _ => density_nonneg _)
    refine (mul_le_mul_of_nonneg_right hreal hpos).trans_eq ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp [f, Set.indicator, ← Finset.sum_filter]
  have hbound := (integral_mono_ae (hd.const_mul ((⌊B⌋ : ℝ) + 1))
    (integrable_finset_sum _ (fun v _ => hf v)) hm).trans hi
  rw [integral_const_mul, show (∫ h, d h) = 1 from integral_prod_density _, mul_one] at hbound
  exact not_le_of_gt (Int.lt_floor_add_one B) hbound

end CubeEfficiency

