import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open MeasureTheory Filter Real Topology Set
namespace CubeHeight
noncomputable section

def density (s : ℝ) : ℝ := exp s * exp (-exp s)

lemma density_nonneg (s : ℝ) : 0 ≤ density s := by
  unfold density
  positivity

lemma continuous_density : Continuous density := by
  unfold density
  fun_prop

def primitive (s : ℝ) : ℝ := -exp (-exp s)

lemma primitive_deriv (s : ℝ) : HasDerivAt primitive (density s) s := by
  convert (Real.hasDerivAt_exp s).neg.exp.neg using 1
  unfold density
  ring

lemma primitive_top : Tendsto primitive atTop (𝓝 0) := by
  simpa [primitive, Function.comp_def] using
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp Real.tendsto_exp_atTop)).neg

lemma primitive_bot : Tendsto primitive atBot (𝓝 (-1)) := by
  simpa [primitive, Function.comp_def] using ((Real.continuous_exp.tendsto (-0)).comp Real.tendsto_exp_atBot.neg).neg

theorem integral_density_Ioi (a : ℝ) :
    (∫ s in Ioi a, density s) = exp (-exp a) := by
  simpa [primitive] using integral_Ioi_of_hasDerivAt_of_nonneg' (a := a)
    (fun s _ => primitive_deriv s) (fun s _ => density_nonneg s) primitive_top

theorem integrable_density : Integrable density := by
  refine integrable_of_intervalIntegral_norm_tendsto (0 - (-1))
    (fun i => continuous_density.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    tendsto_neg_atTop_atBot (tendsto_id (α := ℝ)) ?_
  simp_rw [Real.norm_of_nonneg (density_nonneg _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => primitive_deriv s) (continuous_density.intervalIntegrable _ _)]
  exact primitive_top.sub (primitive_bot.comp tendsto_neg_atTop_atBot)

theorem integral_density : (∫ s, density s) = 1 := by
  simpa using integral_of_hasDerivAt_of_tendsto primitive_deriv integrable_density
    primitive_bot primitive_top

variable {ι : Type*} [Fintype ι]

theorem integrable_prod_density (ι : Type*) [Fintype ι] :
    Integrable (fun x : ι → ℝ => ∏ i, density (x i)) :=
  Integrable.fintype_prod (f := fun _ : ι => density) (fun _ => integrable_density)

theorem integral_prod_density (ι : Type*) [Fintype ι] :
    (∫ x : ι → ℝ, ∏ i, density (x i)) = 1 := by
  rw [integral_fintype_prod_eq_pow ι density, integral_density, one_pow]

theorem integral_prod_density_Ioi (a : ι → ℝ) :
    (∫ x in {x : ι → ℝ | ∀ i, a i < x i}, ∏ i, density (x i)) =
      exp (-(∑ i, exp (a i))) := by
  classical
  have hm : MeasurableSet {x : ι → ℝ | ∀ i, a i < x i} := by
    rw [setOf_forall]
    exact MeasurableSet.iInter (fun i => measurableSet_lt measurable_const (measurable_pi_apply i))
  rw [← integral_indicator hm]
  have he : {x : ι → ℝ | ∀ i, a i < x i}.indicator (fun x => ∏ i, density (x i)) =
      fun x => ∏ i, (Ioi (a i)).indicator density (x i) := by
    funext x
    by_cases hx : ∀ i, a i < x i
    · rw [indicator_of_mem (show x ∈ {x : ι → ℝ | ∀ i, a i < x i} from hx)]
      exact Finset.prod_congr rfl (fun i _ => (indicator_of_mem (hx i : x i ∈ Ioi (a i)) density).symm)
    · rw [indicator_of_not_mem (show x ∉ {x : ι → ℝ | ∀ i, a i < x i} from hx)]
      push_neg at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i)
        (indicator_of_not_mem (show x i ∉ Ioi (a i) from not_lt.mpr hi) density)).symm
  rw [he, integral_fintype_prod_eq_prod ι (E := fun _ => ℝ)
    (fun i => (Ioi (a i)).indicator density)]
  simp_rw [integral_indicator measurableSet_Ioi, integral_density_Ioi]
  rw [← Real.exp_sum, Finset.sum_neg_distrib]

end
end CubeHeight

