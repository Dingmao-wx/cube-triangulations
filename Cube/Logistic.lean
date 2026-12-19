import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open MeasureTheory Filter Real Topology Set
namespace CubeLogistic
noncomputable section

def kernel (a : ℝ) : ℝ := √((exp a / (1 + exp a)) * (1 - exp a / (1 + exp a)))

lemma kernel_eq (a : ℝ) : kernel a = exp (a / 2) / (1 + exp a) := by
  have he : exp (a / 2) ^ 2 = exp a := by
    rw [sq, ← exp_add, add_halves]
  unfold kernel
  rw [← Real.sqrt_sq (show 0 ≤ exp (a / 2) / (1 + exp a) by positivity),
    div_pow, he]
  congr 1
  field_simp
  ring

def primitive (a : ℝ) := 2 * arctan (exp (a / 2))

lemma primitive_deriv (a : ℝ) : HasDerivAt primitive (kernel a) a := by
  have he : exp (a / 2) ^ 2 = exp a := by
    rw [sq, ← exp_add, add_halves]
  convert (((hasDerivAt_id' a).div_const 2).exp.arctan.const_mul 2) using 1
  rw [kernel_eq, he]
  ring

lemma primitive_top : Tendsto primitive atTop (𝓝 π) := by
  have h := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)))
  convert h.const_mul 2 using 2
  ring

lemma primitive_bot : Tendsto primitive atBot (𝓝 0) := by
  have h := (Real.continuous_arctan.tendsto 0).comp
    (Real.tendsto_exp_atBot.comp (tendsto_id.atBot_div_const (by norm_num : (0 : ℝ) < 2)))
  convert h.const_mul 2 using 2
  simp

lemma kernel_neg (a : ℝ) : kernel (-a) = kernel a := by
  unfold kernel
  rw [exp_neg]
  congr 1
  field_simp
  ring

theorem integrable_kernel : Integrable kernel := by
  have h : IntegrableOn kernel (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ => primitive_deriv x)
      (fun x _ => Real.sqrt_nonneg _) primitive_top
  have h' : IntegrableOn kernel (Iio 0) := by
    simpa [kernel_neg] using h.comp_neg
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact (integrableOn_Iic_iff_integrableOn_Iio.mpr h').union h

theorem integral_kernel : (∫ a, kernel a) = π := by
  simpa using integral_of_hasDerivAt_of_tendsto primitive_deriv integrable_kernel
    primitive_bot primitive_top

theorem integrable_prod_kernel (ι : Type*) [Fintype ι] :
    Integrable (fun x : ι → ℝ => ∏ i, kernel (x i)) :=
  Integrable.fintype_prod (f := fun _ : ι => kernel) (fun _ => integrable_kernel)

theorem integral_prod_kernel (ι : Type*) [Fintype ι] :
    (∫ x : ι → ℝ, ∏ i, kernel (x i)) = π ^ Fintype.card ι := by
  rw [integral_fintype_prod_eq_pow ι kernel, integral_kernel]

end
end CubeLogistic

