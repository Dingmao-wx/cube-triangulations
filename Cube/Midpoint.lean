import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Cube.Beta
import Cube.Scalar
import Cube.Exact
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
open MeasureTheory Real Finset Set
open scoped Classical
namespace CubeEfficiency.Profile
noncomputable section
lemma inv_sqrt_middle {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : a+b ≤ 2*c) :
    2 * (1 / √c) ≤ 1 / √a + 1 / √b := by
  have hcp : 0 < c := by linarith
  have h1 : √a + √b ≤ 2 * √c := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_sqrt ha.le, sq_sqrt hb.le, sq_sqrt hcp.le, sq_nonneg (√a - √b)]
  field_simp
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [sq_nonneg (√a - √b), mul_le_mul_of_nonneg_right h1
    (show 0 ≤ √a + √b by positivity)]

lemma weight_middle {k : ℕ} (hk : 0 < k) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) :
    2 * Sampling.weight k ((x+y)/2) ≤ Sampling.weight k x + Sampling.weight k y := by
  have h1 := hx.1
  have h2 := sub_nonneg.mpr hx.2
  have h3 := hy.1
  have h4 := sub_nonneg.mpr hy.2
  unfold Sampling.weight
  exact inv_sqrt_middle (by positivity) (by positivity) (by nlinarith [sq_nonneg (x-y)])

lemma weight_cont {k : ℕ} (hk : 0 < k) : ContinuousOn (Sampling.weight k) (Icc 0 1) := by
  unfold Sampling.weight
  refine continuousOn_const.div (by fun_prop) ?_
  intro s hs
  have ha := hs.1
  have hb := sub_nonneg.mpr hs.2
  positivity

lemma mid_integral {k : ℕ} (hk : 0 < k) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (b-a) * Sampling.weight k ((a+b)/2) ≤ ∫ x in a..b, Sampling.weight k x := by
  let f := Sampling.weight k
  have hi : IntervalIntegrable f volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (weight_cont hk).mono (Icc_subset_Icc ha hb)
  have hr : IntervalIntegrable (fun x => f (a+b-x)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    apply (weight_cont hk).comp (by fun_prop)
    intro x hx
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have he := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_const (c := 2 * f ((a+b)/2))) (hi.add hr)
    (by
      intro x hx
      have h := weight_middle hk (Icc_subset_Icc ha hb hx)
        (show a+b-x ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hx.2],by linarith [hx.1]⟩)
      rw [show x+(a+b-x) = a+b by ring] at h
      exact h)
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_add hi hr,
    intervalIntegral.integral_comp_sub_left f (a+b), add_sub_cancel_right,
    add_sub_cancel_left] at he
  change (b-a)*f ((a+b)/2) ≤ ∫ x in a..b, f x
  linarith


lemma pi_four : π < 4 := by
  have h := lt_tan (show 0 < π/4 by positivity) (by linarith [pi_pos])
  rw [tan_pi_div_four] at h
  linarith

def grid (n i : ℕ) := (i : ℝ) / n

lemma grid_bounds {n i : ℕ} (hi : i < n) :
    0 ≤ grid n i ∧ grid n i ≤ grid n (i+1) ∧ grid n (i+1) ≤ 1 := by
  have hn : 0 < n := by omega
  unfold grid
  exact ⟨by positivity, div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity),
    (div_le_one (by positivity)).mpr (by exact_mod_cast hi)⟩

lemma mid_eq {n i : ℕ} (hi : i < n) :
    summand n (i+1) = √(((n : ℝ)+1)/n) *
      ((grid n (i+1) - grid n i) *
        Sampling.weight (2*n) ((grid n i + grid n (i+1))/2)) := by
  have hn : 0 < n := by omega
  unfold summand grid Sampling.weight
  push_cast
  congr 1
  rw [show ((i : ℝ)+1)/n - i/n = 1/(n : ℝ) by field_simp,
    show ((i : ℝ)/n+(i+1)/n)/2+1/(2*n) = (i+1)/n by field_simp; ring,
    show 1-((i : ℝ)/n+(i+1)/n)/2+1/(2*n) = (n+1-(i+1))/n by field_simp; ring,
    div_mul_div_comm ((i : ℝ)+1) (n : ℝ) _ _, ← sq (n : ℝ), sqrt_div (by
      have h : (i : ℝ) < n := by exact_mod_cast hi
      exact mul_nonneg (by positivity) (by linarith)), sqrt_sq (by positivity)]
  rw [one_div, one_div, one_div, inv_div, ← mul_div_assoc, inv_mul_cancel₀ (by positivity), one_div]

lemma mid_sum {n : ℕ} (hn : 0 < n) :
    R n ≤ √(((n : ℝ)+1)/n) * (π - 4 * arcsin (1 / √(2 * (n : ℝ) + 2))) := by
  have hk : 0 < 2*n := by omega
  have he := Sampling.scalar_mass hk
  push_cast at he
  rw [← he, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hi (i : ℕ) (h : i < n) :
      IntervalIntegrable (Sampling.weight (2*n)) volume (grid n i) (grid n (i+1)) := by
    obtain ⟨ha,hab,hb⟩ := grid_bounds h
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (weight_cont hk).mono (Icc_subset_Icc ha hb)
  have h := intervalIntegral.sum_integral_adjacent_intervals hi
  rw [show grid n 0 = 0 by simp [grid], show grid n n = 1 by simp [grid,hn.ne']] at h
  rw [← h, mul_sum]
  apply sum_le_sum
  intro i hii
  have hh := Finset.mem_range.mp hii
  obtain ⟨ha,hab,hb⟩ := grid_bounds hh
  rw [mid_eq hh]
  exact mul_le_mul_of_nonneg_left (mid_integral hk ha hab hb) (by positivity)

lemma R_nonneg (n : ℕ) : 0 ≤ R n := by
  unfold R summand
  exact sum_nonneg fun _ _ => by positivity

lemma R_estimate {n : ℕ} (hn : 0 < n) :
    R n ≤ π + π / (2*n) - 2 * √2 / √(n : ℝ) := by
  have hp : 0 < (n : ℝ) := by positivity
  let a := √(((n : ℝ)+1)/n)
  have ha : a ≤ 1 + 1/(2*n) := by
    apply le_of_sq_le_sq _ (by positivity)
    unfold a
    rw [sq_sqrt (by positivity), add_div, div_self hp.ne',
      show 1 / (2*(n : ℝ)) = (1/n)/2 by ring]
    nlinarith [sq_nonneg (1/(n : ℝ))]
  let u := 1 / √(2*(n : ℝ)+2)
  have hu : 0 < u := by unfold u; positivity
  have hu1 : u ≤ 1 := by
    unfold u
    exact (div_le_one (by positivity)).mpr (le_sqrt_of_sq_le (by linarith))
  have hs := Real.sin_le (arcsin_nonneg.mpr hu.le)
  rw [sin_arcsin (by linarith) hu1] at hs
  have he : a * (4*u) = 2 * √2 / √(n : ℝ) := by
    unfold a u
    rw [show 2*(n : ℝ)+2 = 2*(n+1) by ring, sqrt_mul (by norm_num), sqrt_div (by positivity)]
    field_simp
    ring_nf
    rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  refine (mid_sum hn).trans ?_
  change a * (π - 4 * arcsin u) ≤ _
  rw [← he, mul_sub]
  refine sub_le_sub ?_ (mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg _))
  exact (mul_le_mul_of_nonneg_right ha pi_pos.le).trans_eq (by ring)

theorem R_strict {n : ℕ} (hn : 0 < n) : R n < π := by
  have h : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) := by positivity
  have hs : √(n : ℝ) ≤ n := by
    apply sqrt_le_iff.mpr
    exact ⟨hp.le, by nlinarith⟩
  have h2 : 1 ≤ √2 := le_sqrt_of_sq_le (by norm_num)
  apply lt_of_le_of_lt (R_estimate hn)
  have ha : π / (2*n) < 2 * √2 / √(n : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_lt_mul_of_pos_right pi_four hp, mul_le_mul_of_nonneg_left hs pi_pos.le,
      mul_le_mul_of_nonneg_right h2 hp.le]
  linarith

theorem R_decay {n : ℕ} (hn : 0 < n) :
    (R n / π)^n ≤ exp (1/2 - (2 * √2 / π) * √(n : ℝ)) := by
  let t := (π / (2*n) - 2 * √2 / √(n : ℝ)) / π
  have hp : 0 < (n : ℝ) := by positivity
  have h : R n / π ≤ exp t := by
    refine le_trans ?_ (Real.add_one_le_exp t)
    unfold t
    rw [show (1 : ℝ) = π / π from (div_self pi_pos.ne').symm, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith [R_estimate hn]) pi_pos.le
  refine (pow_le_pow_left₀ (div_nonneg (R_nonneg _) pi_pos.le) h n).trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 1
  unfold t
  have hs : (n : ℝ) / √(n : ℝ) = √(n : ℝ) := by
    rw [div_eq_iff (by positivity), ← sq, sq_sqrt hp.le]
  rw [← mul_div_assoc, mul_sub, ← mul_div_assoc, ← mul_div_assoc,
      show (n : ℝ) * π / (2*n) = π / 2 by field_simp; ring,
      show (n : ℝ) * (2 * √2) / √(n : ℝ) = 2 * √2 * √(n : ℝ) by
        rw [mul_comm (n : ℝ), mul_div_assoc, hs]]
  field_simp
  
theorem minimum_le_expectation (n : ℕ) : (minimum n : ℝ) ≤ slopeCount n := by
  have hi : (∑ v : Tuple n, ∫ h in lowerEvent v, ∏ u, CubeHeight.density (h u)) ≤
      ∑ v : Tuple n, graphIntegral v :=
    le_of_eq (Finset.sum_congr rfl fun v _ => event_probability v)
  obtain ⟨h, ht, hb⟩ := choose_height _ hi measurable_lowerEvent (ae_isTri n)
  have hc : (Nat.card (fullCells h) : ℝ) * (↑(n+1).factorial : ℝ) ≤
      (Nat.card {v : Tuple n // h ∈ lowerEvent v} : ℝ) := by
    exact_mod_cast ordered_card_le h ht (lower_of_enum h ht)
  rw [← ordered_count_eq n]
  exact le_trans (Nat.cast_le.mpr (Nat.sInf_le (s := counts n) ⟨fullCells h, ht, rfl⟩))
    ((le_div_iff₀ (by positivity)).mpr (hc.trans hb))

theorem proposition_five {n : ℕ} (hn : 0 < n) :
    let E := ∫ h : Corner n → ℝ, (Nat.card (fullCells h) : ℝ) * ∏ x, CubeHeight.density (h x)
    (minimum n : ℝ) ≤ E ∧ E ≤ √((n.factorial : ℝ) / (n+1)) * R n ^ n ∧
      R n < π ∧ (R n / π)^n ≤ exp (1/2 - (2 * √2 / π) * √(n : ℝ)) := by
  dsimp only
  rw [expected_cells]
  exact ⟨minimum_le_expectation n, refined_upper hn, R_strict hn, R_decay hn⟩

end
end CubeEfficiency.Profile
