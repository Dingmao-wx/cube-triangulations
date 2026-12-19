import Cube.Main
import Cube.Orthant
import Cube.Volume
import Cube.Enclosure

open MeasureTheory Real Filter Topology
namespace CubeEfficiency

private lemma root_lower (n : ℕ) (hn : 0 < n)
    (h : 1 ≤ (minimum n : ℝ) * ((√(n:ℝ))^n * (exp 1 / (n:ℝ))^n)) :
    1 / (exp 1 * √(n:ℝ)) ≤ ((minimum n : ℝ) / n.factorial) ^ (1 / (n:ℝ)) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hf : (n.factorial:ℝ) ≤ (n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
  have h0 : 0 < exp 1 * √(n:ℝ) := by positivity
  have ha : (1 / (exp 1 * √(n:ℝ))) ^ n ≤ (minimum n:ℝ) / n.factorial := by
    apply (le_div_iff₀ (by positivity)).mpr
    refine (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ (1 / (exp 1 * √(n:ℝ))) ^ n)).trans ?_
    rw [← mul_pow, one_div, inv_mul_eq_div, div_pow]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [← mul_pow, ← mul_div_assoc, mul_comm (√(n:ℝ)), div_pow, ← mul_div_assoc] at h
    simpa using (le_div_iff₀ (by positivity : 0 < (n:ℝ)^n)).mp h
  rw [one_div (n:ℝ)]
  have hb := Real.rpow_le_rpow (by positivity) ha (inv_nonneg.mpr hn'.le)
  rw [Real.pow_rpow_inv_natCast (by positivity) hn.ne'] at hb
  exact hb

theorem efficiency_lower (n : ℕ) (hn : 0 < n) :
    1 / (exp 1 * √(n:ℝ)) ≤ ((minimum n : ℝ) / n.factorial) ^ (1 / (n:ℝ)) := by
  apply root_lower n hn
  obtain ⟨C, ht, hc⟩ := minimum_attained n
  rw [← hc]
  refine sum_cover_bound C ht _ (by positivity) ?_
  intro S hS
  obtain ⟨b, A, _, hdet, hsub⟩ := hull_enclosure S (ht.1 S hS).1 (ht.1 S hS).2
  have hm : MeasurableSet {y : Fin n → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1} := by
    change MeasurableSet (Set.Ici (0 : Fin n → ℝ) ∩ {y | ∑ i, y i ≤ 1})
    exact measurableSet_Ici.inter (measurableSet_le (by fun_prop) measurable_const)
  refine (measure_mono hsub).trans ?_
  rw [image_volume_bound b A _ hm, ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hdet) (orthant_bound n hn)

/-- Two positive, dimension-independent bounds for the scaled efficiency. -/
theorem efficiency_order :
    ∀ᶠ n : ℕ in atTop, √(n : ℝ) * ((minimum n : ℝ) / n.factorial) ^ (1 / (n : ℝ))
      ∈ Set.Icc (1 / exp 1) (π * √(exp 1)) := by
  have hu := eventually_efficiency_le (T := fun n => (minimum n : ℝ))
    (fun n _ => Nat.cast_nonneg (minimum n)) (fun n _ => minimum_le n)
  filter_upwards [hu, eventually_ge_atTop 1] with n h hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (efficiency_lower n hn) (Real.sqrt_nonneg _))
    have hs : 0 < √(n:ℝ) := by positivity
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm (exp 1)]
  · refine (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans_eq ?_
    rw [mul_left_comm, ← Real.sqrt_mul hn'.le, mul_div_cancel₀ _ hn'.ne']

end CubeEfficiency
