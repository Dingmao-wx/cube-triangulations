import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Real Filter Topology
namespace CubeEfficiency

lemma eventually_factorial :
    ∀ᶠ n : ℕ in atTop, ((n : ℝ) / exp 1) ^ n ≤ (n.factorial : ℝ) := by
  have hp : 0 < √π := by positivity
  filter_upwards [Stirling.tendsto_stirlingSeq_sqrt_pi.eventually
    (lt_mem_nhds (show √π / 2 < √π by linarith)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((2 / √π)^2)),
    eventually_ge_atTop 1] with n hs hn hn'
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn'
  have h : 2 / √π ≤ √(2 * (n : ℝ)) :=
    Real.le_sqrt_of_sq_le (by change (2 / √π)^2 ≤ (n : ℝ) at hn; linarith)
  have h1 : 1 ≤ √π / 2 * √(2 * (n : ℝ)) := by
    have := (div_le_iff₀ hp).mp h
    linarith
  unfold Stirling.stirlingSeq at hs
  exact (le_mul_of_one_le_left (by positivity) h1).trans
    (by rw [mul_assoc]; exact ((lt_div_iff₀ (by positivity)).mp hs).le)

variable {T : ℕ → ℝ}

theorem eventually_efficiency_le
    (h0 : ∀ n ≥ 1, 0 ≤ T n)
    (h : ∀ n ≥ 1, T n ≤ π ^ n * √((n.factorial : ℝ) / (n + 1))) :
    ∀ᶠ n : ℕ in atTop, (T n / n.factorial) ^ (1 / (n : ℝ)) ≤
      π * √(exp 1 / n) := by
  filter_upwards [eventually_factorial, eventually_ge_atTop 1] with n hf hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hf0 : 0 < (n.factorial : ℝ) := by positivity
  have ht := h0 n hn
  have ht' : T n ≤ π ^ n * √(n.factorial : ℝ) :=
    (h n hn).trans (mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt (div_le_self hf0.le (by linarith))) (by positivity))
  have hk : 1 ≤ (exp 1 / (n : ℝ)) ^ n * n.factorial := by
    rw [← inv_div, inv_pow, inv_mul_eq_div]
    exact (one_le_div (by positivity)).mpr hf
  have hb : T n / n.factorial ≤ (π * √(exp 1 / (n : ℝ))) ^ n := by
    apply (div_le_iff₀ hf0).mpr
    rw [mul_pow, mul_assoc]
    refine ht'.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, pow_right_comm, Real.sq_sqrt (by positivity), sq, ← mul_assoc]
    exact le_mul_of_one_le_left hf0.le hk
  rw [one_div]
  exact (Real.rpow_le_rpow (by positivity) hb (by positivity)).trans_eq
    (Real.pow_rpow_inv_natCast (by positivity) (by omega))

theorem tendsto_efficiency_zero
    (h0 : ∀ n ≥ 1, 0 ≤ T n)
    (h : ∀ n ≥ 1, T n ≤ π ^ n * √((n.factorial : ℝ) / (n + 1))) :
    Tendsto (fun n : ℕ => (T n / n.factorial) ^ (1 / (n : ℝ))) atTop (𝓝 0) := by
  have hu : Tendsto (fun n : ℕ => π * √(exp 1 / (n : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := π)).mul
      (tendsto_const_nhds.div_atTop (a := exp 1)
        (tendsto_natCast_atTop_atTop (R := ℝ))).sqrt)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_
    (eventually_efficiency_le h0 h)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have := h0 n hn
  positivity

theorem limsup_scaled_efficiency_le
    (h0 : ∀ n ≥ 1, 0 ≤ T n)
    (h : ∀ n ≥ 1, T n ≤ π ^ n * √((n.factorial : ℝ) / (n + 1))) :
    limsup (fun n : ℕ => √(n : ℝ) * (T n / n.factorial) ^ (1 / (n : ℝ))) atTop ≤
      π * √(exp 1) := by
  apply limsup_le_of_le
  · apply isCoboundedUnder_le_of_eventually_le _ (x := 0)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have := h0 n hn
    positivity
  · filter_upwards [eventually_efficiency_le h0 h, eventually_ge_atTop 1] with n hb hn
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
    refine (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg (n : ℝ))).trans_eq ?_
    rw [mul_left_comm, ← Real.sqrt_mul hn0.le, mul_div_cancel₀ _ hn0.ne']

end CubeEfficiency

