import Cube.Definitions
import Cube.Event
open MeasureTheory Real CubeHeight Set Finset
open scoped Classical
namespace CubeEfficiency
noncomputable section
variable {n : ℕ}

theorem predicted_continuous (v : Tuple n) : Continuous (predicted v) := by
  unfold predicted score
  have hc := continuous_fit v
  refine continuous_pi fun x => ?_
  exact ((continuous_apply none).comp hc).add
    (continuous_finset_sum _ fun j _ =>
      ((continuous_apply (some j)).comp hc).mul continuous_const)

lemma event_eq (v : Tuple n) (hv : (augmented v).det ≠ 0) :
    lowerEvent v = CubeEvent.event v (predicted v) := by
  ext h
  exact ⟨fun h => h.2, fun h => ⟨hv, h⟩⟩

lemma event_empty (v : Tuple n) (hv : (augmented v).det = 0) :
    lowerEvent v = ∅ := by
  ext h
  simp [lowerEvent, hv]

theorem measurable_lowerEvent (v : Tuple n) : MeasurableSet (lowerEvent v) := by
  by_cases hv : (augmented v).det = 0
  · rw [event_empty v hv]
    exact MeasurableSet.empty
  rw [event_eq v hv]
  exact CubeEvent.measurable_event v (predicted_continuous v)

lemma tuple_injective (v : Tuple n) (hv : (augmented v).det ≠ 0) :
    Function.Injective v := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit] at hv
  intro i j hij
  apply hv.injective
  funext k
  simp [Matrix.row, augmented, rows, hij]

def basisDensity (v : Tuple n) (y : Option (Fin n) → ℝ) :=
  (∏ i, density (y i)) * exp (-(∑ x, exp (predicted v y x)))

lemma basisDensity_integrable (v : Tuple n) : Integrable (basisDensity v) := by
  have hc : Continuous (basisDensity v) := by
    unfold basisDensity
    exact (continuous_finset_prod _ fun i _ =>
      continuous_density.comp (continuous_apply i)).mul
      (continuous_finset_sum _ fun x _ =>
        ((continuous_apply x).comp (predicted_continuous v)).rexp).neg.rexp
  apply (integrable_prod_density (Option (Fin n))).mono' hc.aestronglyMeasurable
  filter_upwards with y
  have hp : 0 ≤ ∏ i, density (y i) :=
    prod_nonneg fun i _ => density_nonneg _
  unfold basisDensity
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp (exp_pos _).le)]
  exact mul_le_of_le_one_right hp
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sum_nonneg fun _ _ => (exp_pos _).le)))

lemma basis_subst (v : Tuple n) (hv : (augmented v).det ≠ 0)
    (s : ℝ) (a : Fin n → ℝ) :
    basisDensity v (fun i => s + score a (v i)) = graphWeight v a s := by
  let X := {x : Corner n // x ∉ range v}
  let e : Option (Fin n) ⊕ X ≃ Corner n :=
    (Equiv.sumCongr (Equiv.ofInjective v (tuple_injective v hv)) (Equiv.refl X)).trans
      (Equiv.sumCompl (· ∈ range v))
  have he : ∑ x : Corner n, exp (s + score a x) =
      (∑ i, exp (s + score a (v i))) + (∑ x : X, exp (s + score a x.val)) := by
    rw [← e.sum_comp (fun x => exp (s + score a x)), Fintype.sum_sum_type]
    rfl
  have hl (x : X) : predicted v (fun i => s + score a (v i)) x = s + score a x.val := by
    rw [predicted, show fit v (fun i => s + score a (v i)) = _ from fit_augmented v hv s a]
    rfl
  unfold basisDensity graphWeight density
  simp_rw [hl]
  rw [he, prod_mul_distrib, ← Real.exp_sum, ← Real.exp_sum, Finset.sum_neg_distrib, neg_add,
    Real.exp_add (-_), mul_assoc]

private lemma change_basis (v : Tuple n) (hv : (augmented v).det ≠ 0) :
    (∫ y, basisDensity v y) = graphIntegral v := by
  refine (integral_augmented_rev v hv (basisDensity v) (basisDensity_integrable v)).trans ?_
  exact congrArg (fun t : ℝ => |(augmented v).det| * t)
    (congrArg (fun f : (Fin n → ℝ) → ℝ => ∫ a, f a)
      (funext fun a => congrArg (fun g : ℝ → ℝ => ∫ s, g s)
        (funext fun s => basis_subst v hv s a)))

private lemma event_basis (v : Tuple n) (hv : (augmented v).det ≠ 0) :
    (∫ h in lowerEvent v, ∏ u, density (h u)) = ∫ y, basisDensity v y := by
  rw [event_eq v hv]
  refine (CubeEvent.integral_event v (tuple_injective v hv) (predicted_continuous v)).trans ?_
  apply integral_congr_ae
  filter_upwards with y
  unfold basisDensity
  apply congrArg (fun z : ℝ => (∏ i, density (y i)) * exp (-z))
  apply congrArg (fun t : Finset {x : Corner n // x ∉ range v} =>
    ∑ i ∈ t, exp (predicted v y i))
  exact congrArg (@Finset.univ {x : Corner n // x ∉ range v}) (Subsingleton.elim _ _)

private lemma event_singular (v : Tuple n) (hv : (augmented v).det = 0) :
    (∫ h in lowerEvent v, ∏ u, density (h u)) = graphIntegral v := by
  rw [event_empty v hv, setIntegral_empty, graphIntegral, hv, abs_zero, zero_mul]

theorem event_probability (v : Tuple n) :
    (∫ h in lowerEvent v, ∏ u, density (h u)) = graphIntegral v := by
  by_cases hv : (augmented v).det = 0
  · exact event_singular v hv
  · exact (event_basis v hv).trans (change_basis v hv)

end
end CubeEfficiency
