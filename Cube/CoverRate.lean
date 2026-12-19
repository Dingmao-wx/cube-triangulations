import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Cube.ConeCell
import Cube.Efficiency
open Real Filter Topology
namespace CubeEfficiency.Rate
noncomputable section
def mass (k : ℕ) := π - 4 * arcsin (1 / √((k : ℝ) + 2))

lemma mass_loss {t : ℝ} (ht : 4 ≤ t) {k : ℕ} (hk : t^2 ≤ (k : ℝ)) :
    0 < mass k ∧ log π - 4/t ≤ log (mass k) := by
  have hp := pi_pos
  have ht0 : 0 < t := by linarith
  have hs : t ≤ √((k : ℝ) + 2) := le_sqrt_of_sq_le (by linarith)
  have hu := one_div_le_one_div_of_le ht0 hs
  have hh := Real.mul_le_sin (arcsin_nonneg.mpr (by positivity : 0 ≤ 1 / √((k : ℝ) + 2)))
    (arcsin_le_pi_div_two _)
  rw [sin_arcsin (by linarith [show 0 ≤ 1 / √((k : ℝ) + 2) by positivity])
    (hu.trans (one_div_le_one_div_of_le (by norm_num) ht |>.trans (by norm_num)))] at hh
  have he : (π - mass k) * t ≤ 2 * π := by
    have h := hh.trans hu
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hp ht0] at h
    unfold mass
    linarith
  have hm : π/2 ≤ mass k := by
    apply le_of_mul_le_mul_right _ ht0
    nlinarith
  have hm0 : 0 < mass k := by linarith
  refine ⟨hm0, ?_⟩
  have h := log_le_sub_one_of_pos (div_pos hp hm0)
  rw [log_div hp.ne' hm0.ne'] at h
  have hb : π / mass k - 1 ≤ 4/t := by
    rw [div_sub_one hm0.ne', div_le_div_iff₀ hm0 ht0]
    linarith
  linarith


lemma choose_loss {n k : ℕ} (hn : 4 ≤ (n : ℝ)) (hk : (k : ℝ) ≤ 2 * n) :
    log ((n+k).choose k : ℝ) ≤ 2 * k * log n := by
  have hc := Nat.choose_pos (show k ≤ n+k by omega)
  have hp : 0 < (n : ℝ) := by linarith
  have he : ((n+k).choose k : ℝ) ≤ ((n : ℝ) + k) ^ k := by
    exact_mod_cast Nat.choose_le_pow (n+k) k
  refine (log_le_log (by positivity) he).trans ?_
  rw [log_pow]
  have h := log_le_log (by positivity : 0 < (n : ℝ)+k)
    (show (n : ℝ) + k ≤ (n : ℝ)^2 by nlinarith)
  rw [log_pow] at h
  push_cast at h
  nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k)]

lemma poly_loss {n k : ℕ} (hn : 4 ≤ (n : ℝ)) (hk : (k : ℝ) ≤ 2 * n) :
    log (1 + (n : ℝ) * (k + 2) / 2) ≤ 3 * log n := by
  have h : 1 + (n : ℝ) * (k + 2) / 2 ≤ (n : ℝ)^3 := by
    nlinarith [mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_right hn (sq_nonneg (n : ℝ))]
  simpa only [log_pow, Nat.cast_ofNat] using log_le_log (by positivity) h

lemma sqrt_loss {n : ℕ} (hn : 4 ≤ (n : ℝ)) (hl : 1 ≤ log n) :
    log √(((n : ℝ)+1)^(n+1)) ≤ (n : ℝ)/2 * log n + 2 * log n := by
  have hp : 0 < (n : ℝ) := by linarith
  have h := log_le_sub_one_of_pos (show 0 < ((n : ℝ)+1)/n by positivity)
  rw [log_div (by positivity) hp.ne', add_div, div_self hp.ne'] at h
  have he : (n : ℝ) * (log (n+1) - log n) ≤ 1 := by
    rw [mul_comm, ← le_div_iff₀ hp]
    linarith
  have ht : 1 / (n : ℝ) ≤ 1 := (div_le_one hp).mpr (by linarith)
  rw [log_sqrt (by positivity), log_pow]
  push_cast
  linarith

def scale (n : ℕ) := ((n : ℝ) / log n) ^ (1/3 : ℝ)
def loss (n : ℕ) := (n : ℝ) ^ (2/3 : ℝ) * (log n) ^ (1/3 : ℝ)

lemma scale_top : Tendsto scale atTop atTop := by
  have h : Tendsto (fun n : ℕ => log n / (n : ℝ)) atTop (𝓝 0) := by
    simpa using ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hp : ∀ᶠ n : ℕ in atTop, 0 < log n / (n : ℝ) := by
    filter_upwards [eventually_gt_atTop 1] with n hn
    have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
    exact div_pos (log_pos hn') (by linarith)
  have ht := tendsto_inv_nhdsGT_zero.comp (show Tendsto (fun n : ℕ => log n / (n : ℝ)) atTop (𝓝[>] 0) from tendsto_inf.mpr ⟨h, tendsto_principal.mpr hp⟩)
  unfold scale
  simpa [Function.comp_def] using (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/3)).comp ht

lemma scale_eq {n : ℕ} (hn : 0 < (n : ℝ)) (hl : 0 < log n) :
    (scale n)^2 * log n = loss n ∧ scale n * loss n = n := by
  unfold scale loss
  rw [div_rpow hn.le hl.le, div_pow, ← rpow_mul_natCast hn.le, ← rpow_mul_natCast hl.le]
  norm_num
  constructor
  · rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
    have he : log n ^ (1/3 : ℝ) * log n ^ (2/3 : ℝ) = log n := by
      rw [← rpow_add hl]; norm_num
    ring_nf at he ⊢
    rw [he, mul_comm]
  · rw [div_mul_eq_mul_div, div_eq_iff (by positivity), ← mul_assoc, ← rpow_add hn]
    norm_num

theorem cover_rate :
    ∀ᶠ n : ℕ in atTop, ∀ {ι : Type} [Fintype ι] (v : ι → Fin (n+1) → Fin n → ℝ),
      (∀ i j, v i j ∈ Set.Icc (0 : Fin n → ℝ) 1) →
      (∀ z ∈ Set.Icc (0 : Fin n → ℝ) 1, ∃ i, z ∈ Sampling.cell (v i)) →
      (n : ℝ)/2 * log n + n * log (π / exp 1) - 13 * loss n ≤ log (Fintype.card ι) := by
  filter_upwards [eventually_factorial, scale_top.eventually (eventually_ge_atTop 4),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop 4),
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop 1)] with n hf ht hn hl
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
  intro ι _ v hv hc
  have h := Cone.finite_cover hk v hv hc
  unfold mass at hmp hml'
  have hu := log_le_log (by positivity) h
  rw [log_div (by positivity) (by positivity), log_pow,
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_div (by positivity) (by positivity)] at hu
  rw [log_div pi_pos.ne' (exp_pos _).ne', log_exp]
  linarith only [hu, hml', hfl, hch, hpoly, hsq, hkl, hll]

end
end CubeEfficiency.Rate
