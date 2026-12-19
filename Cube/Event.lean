import Cube.Height

open MeasureTheory Set Real CubeHeight
open scoped Classical
namespace CubeEvent

variable {I U : Type*} [Fintype I] [Fintype U]

def event (v : I → U) (g : (I → ℝ) → {x : U // x ∉ range v} → ℝ) :
    Set (U → ℝ) := {h | ∀ x, g (h ∘ v) x < h x.val}

omit [Fintype I] in
lemma measurable_event (v : I → U) {g : (I → ℝ) → {x : U // x ∉ range v} → ℝ}
    (hg : Continuous g) : MeasurableSet (event v g) := by
  unfold event
  rw [setOf_forall]
  apply MeasurableSet.iInter
  intro x
  exact measurableSet_lt (((continuous_apply x).comp (hg.comp
    (continuous_pi fun i => continuous_apply (v i)))).measurable) (measurable_pi_apply x.val)

theorem integral_event (v : I → U) (hv : Function.Injective v)
    {g : (I → ℝ) → {x : U // x ∉ range v} → ℝ} (hg : Continuous g) :
    (∫ h in event v g, ∏ u, density (h u)) =
      ∫ y : I → ℝ, (∏ i, density (y i)) * exp (-(∑ x, exp (g y x))) := by
  let X := {x : U // x ∉ range v}
  let e : I ⊕ X ≃ U := (Equiv.sumCongr (Equiv.ofInjective v hv) (Equiv.refl X)).trans
    (Equiv.sumCompl (· ∈ range v))
  let A := MeasurableEquiv.piCongrLeft (fun _ : U => ℝ) e
  let B := (MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ X => ℝ)).symm
  have ha : MeasurePreserving A := volume_measurePreserving_piCongrLeft _ e
  have hb : MeasurePreserving B := volume_measurePreserving_sumPiEquivProdPi_symm _
  let F := (event v g).indicator (fun h => ∏ u, density (h u))
  have hf : Integrable F := (integrable_prod_density U).indicator (measurable_event v hg)
  have hf' : Integrable (F ∘ A) := (ha.integrable_comp hf.aestronglyMeasurable).mpr hf
  have hf'' : Integrable ((F ∘ A) ∘ B) := (hb.integrable_comp hf'.aestronglyMeasurable).mpr hf'
  rw [← integral_indicator (measurable_event v hg)]
  change (∫ h, F h) = _
  rw [← ha.integral_comp' F, ← hb.integral_comp' (fun h => F (A h))]
  refine (integral_prod _ hf'').trans ?_
  apply integral_congr_ae
  filter_upwards with y
  let S := {z : X → ℝ | ∀ x, g y x < z x}
  have hs : MeasurableSet S := by
    unfold S
    rw [setOf_forall]
    exact MeasurableSet.iInter (fun x => measurableSet_lt measurable_const (measurable_pi_apply x))
  rw [← integral_prod_density_Ioi (g y), ← integral_indicator hs, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  have he (j : I ⊕ X) : A (B (y,z)) (e j) = B (y,z) j :=
    Equiv.piCongrLeft_apply_apply (fun _ : U => ℝ) e _ j
  have hy : A (B (y,z)) ∘ v = y := funext (fun i => he (Sum.inl i))
  have hz (x : X) : A (B (y,z)) x.val = z x := he (Sum.inr x)
  have hm : A (B (y,z)) ∈ event v g ↔ z ∈ S := by
    change (∀ x : X, g (A (B (y,z)) ∘ v) x < A (B (y,z)) x.val) ↔ _
    simp_rw [hy, hz]
    rfl
  change F (A (B (y,z))) = _
  unfold F
  by_cases h : z ∈ S
  · rw [indicator_of_mem (hm.mpr h), indicator_of_mem h,
      ← e.prod_comp (fun u => density (A (B (y,z)) u)), Fintype.prod_sum_type]
    simp_rw [he]
    rfl
  · rw [indicator_of_not_mem (mt hm.mp h), indicator_of_not_mem h, mul_zero]

end CubeEvent

