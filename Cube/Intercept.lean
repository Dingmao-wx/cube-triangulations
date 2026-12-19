import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.Jacobian

open MeasureTheory Real Set
namespace CubeIntercept

theorem integral_intercept (n : ℕ) {Z : ℝ} (hZ : 0 < Z) :
    (∫ s : ℝ, exp (((n : ℝ) + 1) * s) * exp (-exp s * Z)) =
      (n.factorial : ℝ) / Z ^ (n + 1) := by
  let f := fun s : ℝ => exp s * Z
  have hd : ∀ s ∈ (univ : Set ℝ), HasDerivWithinAt f (f s) univ s :=
    fun s _ => ((Real.hasDerivAt_exp s).mul_const Z).hasDerivWithinAt
  have hi : InjOn f univ := by
    intro a _ b _ hab
    exact Real.exp_injective (mul_right_cancel₀ hZ.ne' hab)
  have hr : f '' univ = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨s, _, rfl⟩
      exact mul_pos (exp_pos _) hZ
    · intro hx
      refine ⟨Real.log (x / Z), mem_univ _, ?_⟩
      exact (congrArg (· * Z) (Real.exp_log (div_pos hx hZ))).trans
        (div_mul_cancel₀ x hZ.ne')
  have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hd hi
    (fun x => exp (-x) * x ^ n)
  rw [hr, setIntegral_univ] at h
  rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_eq_integral (by positivity),
    add_sub_cancel_right]
  simp_rw [Real.rpow_natCast]
  rw [h, ← integral_div]
  apply integral_congr_ae
  filter_upwards with s
  dsimp [f]
  rw [abs_of_pos (mul_pos (exp_pos _) hZ), add_mul, one_mul,
    Real.exp_add, Real.exp_nat_mul, mul_pow, pow_succ, neg_mul]
  field_simp
  ring

theorem integrable_intercept (n : ℕ) {Z : ℝ} (hZ : 0 < Z) :
    Integrable (fun s : ℝ => exp (((n : ℝ) + 1) * s) * exp (-exp s * Z)) := by
  by_contra hn
  have h := integral_intercept n hZ
  rw [integral_undef hn] at h
  exact (show 0 < (n.factorial : ℝ) / Z ^ (n+1) by positivity).ne h

end CubeIntercept

