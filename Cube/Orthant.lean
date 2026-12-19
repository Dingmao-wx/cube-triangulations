import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi

open MeasureTheory Real Set
namespace CubeEfficiency

theorem orthant_bound (n : ℕ) (hn : 0 < n) :
    volume {y : Fin n → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1} ≤
      ENNReal.ofReal ((Real.exp 1 / (n : ℝ)) ^ n) := by
  let S := {y : Fin n → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1}
  have hs : MeasurableSet S := by
    change MeasurableSet (Ici (0 : Fin n → ℝ) ∩ {y | ∑ i, y i ≤ 1})
    exact measurableSet_Ici.inter (measurableSet_le (by fun_prop) measurable_const)
  have hfin : volume S ≠ ⊤ := by
    apply ne_of_lt
    refine lt_of_le_of_lt (measure_mono (t := Icc (0 : Fin n → ℝ) 1) ?_)
      (isCompact_Icc.measure_lt_top)
    intro y hy
    exact ⟨hy.1, fun i => (Finset.single_le_sum (f := y) (fun j _ => hy.1 j)
      (Finset.mem_univ i)).trans hy.2⟩
  have hn' : -(n : ℝ) < 0 := neg_lt_zero.mpr (by positivity)
  let f : ℝ → ℝ := (Ici 0).indicator (fun x => exp 1 * exp (-(n : ℝ) * x))
  have hf : Integrable f := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Ici
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_mul_Ioi hn' 0).const_mul _
  have hfi : (∫ x, f x) = exp 1 / n := by
    unfold f
    rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      integral_const_mul, integral_exp_mul_Ioi hn']
    simp [div_eq_mul_inv]
  let F := fun y : Fin n → ℝ => ∏ i, f (y i)
  have hF : Integrable F :=
    Integrable.fintype_prod (f := fun _ : Fin n => f) (fun _ => hf)
  have hpos (y : Fin n → ℝ) : 0 ≤ F y := by
    exact Finset.prod_nonneg fun i _ => indicator_nonneg (fun _ _ => by positivity) _
  have hlarge (y : Fin n → ℝ) (hy : y ∈ S) : 1 ≤ F y := by
    have he : F y = exp (∑ i, (1 + -(n : ℝ) * y i)) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      unfold f
      rw [indicator_of_mem (show y i ∈ Ici 0 from hy.1 i), exp_add]
    rw [he, Real.one_le_exp_iff, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    nlinarith [hy.2, (show (0 : ℝ) < n by positivity)]
  have hb : volume.real S ≤ (exp 1 / (n : ℝ)) ^ n := by
    calc
      volume.real S = ∫ _ in S, (1 : ℝ) := by simp
      _ ≤ ∫ y in S, F y := setIntegral_mono_on
        (integrableOn_const.mpr (Or.inr (lt_top_iff_ne_top.mpr hfin))) hF.integrableOn hs hlarge
      _ ≤ ∫ y, F y := setIntegral_le_integral hF (Filter.Eventually.of_forall hpos)
      _ = _ := by
        unfold F
        rw [integral_fintype_prod_eq_pow (Fin n) f, hfi, Fintype.card_fin]
  exact (ENNReal.ofReal_toReal hfin).symm.le.trans (ENNReal.ofReal_le_ofReal hb)

end CubeEfficiency

