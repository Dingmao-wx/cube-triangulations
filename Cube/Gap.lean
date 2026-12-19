import Cube.Comparison
open Real Filter Topology
namespace CubeEfficiency.Rate
open Profile
noncomputable section

def cutoff (n : ℕ) := ⌈(scale n)^2⌉₊
def upper (n : ℕ) := √((n.factorial : ℝ)/(n+1)) * R n ^ n
def lower (n k : ℕ) := mass k ^ n /
  (√(((n : ℝ)+1)^(n+1)) / n.factorial * ((n+k).choose k : ℝ) *
    (1 + n * ((k : ℝ)+2)/2))

theorem gap_bounds : ∀ᶠ n : ℕ in atTop,
    1/2 + (log (R n) - log π) - 1 / scale n ≤
      log (upper n / lower n (cutoff n)) / n ∧
    log (upper n / lower n (cutoff n)) / n ≤ 1/2 + 13 / scale n := by
  filter_upwards [eventually_factorial, factorial_upper, R_tendsto.eventually (lt_mem_nhds pi_pos), scale_top.eventually (eventually_ge_atTop 4),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop 4),
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop 1)] with n hf hfu hR ht hn hl
  change 1 ≤ log n at hl
  have hp : 0 < (n : ℝ) := by linarith
  have ht0 : 0 < scale n := by linarith
  have hlog : 0 < log n := by linarith
  obtain ⟨hs,he⟩ := scale_eq hp hlog
  let k := ⌈(scale n)^2⌉₊
  have hk1 : (scale n)^2 ≤ (k : ℝ) := Nat.le_ceil _
  have hk2 : (k : ℝ) < (scale n)^2 + 1 := Nat.ceil_lt_add_one (sq_nonneg _)
  have hk : 0 < k := Nat.cast_pos (α := ℝ) |>.mp (by nlinarith)
  have hll : log n ≤ loss n := by
    nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (scale n)^2 by nlinarith) hlog.le]
  have hkl : (k : ℝ) * log n ≤ 2 * loss n := by
    nlinarith [mul_le_mul_of_nonneg_right hk2.le hlog.le]
  have hkn : (k : ℝ) ≤ 2 * n := by
    nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) k)]
  obtain ⟨hmp,hml⟩ := mass_loss ht hk1
  have hml' : (n : ℝ) * log π - 4 * loss n ≤ n * log (mass k) := by
    have hu := mul_le_mul_of_nonneg_left hml hp.le
    rw [mul_sub, ← mul_div_assoc, show (n : ℝ) * 4 / scale n = 4 * loss n by
      rw [div_eq_iff ht0.ne']; nlinarith] at hu
    exact hu
  have hfl := log_le_log (by positivity) hf
  rw [log_pow, log_div hp.ne' (exp_pos _).ne', log_exp] at hfl
  have hch := choose_loss hn hkn
  have hpoly := poly_loss hn hkn
  have hsq := sqrt_loss hn hl
  have hcp := Nat.choose_pos (show k ≤ n+k by omega)

  have hfr := log_le_log (by positivity) hfu
  rw [log_div (by positivity) (by positivity), log_pow, log_div hp.ne' (exp_pos _).ne', log_exp] at hfr
  have hR' := log_le_log hR (R_strict (n := n) (by exact_mod_cast hp)).le
  have hmass := log_le_log hmp (show mass k ≤ π by
    unfold mass
    exact sub_le_self _ (by exact mul_nonneg (by norm_num) (arcsin_nonneg.mpr (by positivity))))
  have hlog1 := log_le_log hp (show (n : ℝ) ≤ n+1 by linarith)
  have hlog2 := log_le_log (by positivity : 0 < (n : ℝ)+1)
    (show (n : ℝ)+1 ≤ (n : ℝ)^2 by nlinarith)
  rw [log_pow] at hlog2
  push_cast at hlog2
  have hc0 := log_natCast_nonneg ((n+k).choose k)
  have hp0 := log_nonneg (show 1 ≤ 1 + (n : ℝ)*(k+2)/2 by
    exact le_add_of_nonneg_right (by positivity))
  have hdiv (a : ℝ) : a / scale n * n = a * loss n := by
    rw [div_mul_eq_mul_div,div_eq_iff ht0.ne',← he]; ring
  change 0 < R n at hR
  change 1/2 + (log (R n) - log π) - 1 / scale n ≤ log (upper n / lower n k) / n ∧
    log (upper n / lower n k) / n ≤ 1/2 + 13 / scale n
  unfold upper lower
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_sqrt (by positivity), log_div (by positivity) (by positivity), log_pow,
    log_div (by positivity) (by positivity), log_pow, log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_div (by positivity) (by positivity),
    le_div_iff₀ hp, div_le_iff₀ hp, sub_mul, add_mul (1/2 : ℝ) (13 / scale n), hdiv, hdiv]
  constructor
  · rw [log_sqrt (by positivity), log_pow]
    push_cast
    linarith only [hfr,hlog2,hll,hc0,hp0,mul_le_mul_of_nonneg_left hlog1 hp.le,
      mul_le_mul_of_nonneg_left hmass hp.le]
  · linarith only [hsq,hfl,hll,hch,hpoly,hkl,hml',hlog,hlog1,mul_le_mul_of_nonneg_left hR' hp.le]

theorem gap_limit :
    Tendsto (fun n : ℕ => log (upper n / lower n (cutoff n)) / n) atTop (𝓝 (1/2)) := by
  have h := (R_tendsto.log pi_pos.ne').sub (tendsto_const_nhds (x := log π))
  have ha := ((tendsto_const_nhds (x := (1/2 : ℝ))).add h).sub
    (tendsto_const_nhds.div_atTop (a := (1 : ℝ)) scale_top)
  have hb := (tendsto_const_nhds (x := (1/2 : ℝ))).add
    (tendsto_const_nhds.div_atTop (a := (13 : ℝ)) scale_top)
  simp only [sub_self,add_zero,sub_zero] at ha hb
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ha hb
    (gap_bounds.mono fun _ h => h.1) (gap_bounds.mono fun _ h => h.2)
theorem constant_ratio : (π / √(exp 1)) / (π / exp 1) = √(exp 1) := by
  field_simp
  rw [← mul_assoc, ← sq, sq_sqrt (exp_pos 1).le, mul_comm]

theorem beats_geometric {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (minimum n : ℝ) / (c^n * n.factorial)) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [efficiency_limit.eventually (gt_mem_nhds (show 0 < c/2 by positivity)),
    eventually_gt_atTop 0] with n he hn
  have ht := pow_le_pow_left₀ (by positivity) he.le n
  rw [one_div, Real.rpow_inv_natCast_pow (by positivity) hn.ne'] at ht
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at ht
  exact ht.trans_eq (by rw [div_pow,div_pow]; ring)

end
end CubeEfficiency.Rate
