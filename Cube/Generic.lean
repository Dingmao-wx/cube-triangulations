import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.AffineSpace.Independent

open MeasureTheory
namespace CubeEfficiency
variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]

private def graphHeights (p : ι → E) (S : Set ι) : Submodule ℝ (ι → ℝ) where
  carrier := {h | ∃ f : E →ᵃ[ℝ] ℝ, ∀ i : S, f (p i) = h i}
  zero_mem' := ⟨0, fun _ => rfl⟩
  add_mem' := by
    rintro h k ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨f + g, fun i => congrArg₂ (· + ·) (hf i) (hg i)⟩
  smul_mem' := by
    rintro a h ⟨f, hf⟩
    exact ⟨a • f, fun i => congrArg (a • ·) (hf i)⟩

/-- If all heights can be interpolated on S then every affine dependence
vanishes, by testing it against the individual coordinate functions. -/
private theorem independent_of_graphHeights_top (p : ι → E) (S : Set ι)
    (ht : graphHeights p S = ⊤) : AffineIndependent ℝ (fun i : S => p i) := by
  classical
  rw [affineIndependent_iff]
  intro s w hw hp i hi
  let h : ι → ℝ := fun j => if j = i.val then 1 else 0
  have hm : h ∈ graphHeights p S := by rw [ht]; exact Submodule.mem_top
  obtain ⟨f, hf⟩ := hm
  have he : ∑ j ∈ s, w j • f (p j) = 0 := by
    rw [f.decomp]
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, ← map_smul,
      ← map_sum, ← Finset.sum_smul, hw, hp, map_zero, zero_smul, add_zero]
  simp only [hf, h, ← Subtype.ext_iff, smul_eq_mul, mul_ite, mul_zero,
    mul_one, Finset.sum_ite_eq', if_pos hi] at he
  exact he

/-- Almost every height vector simultaneously excludes every dependent
subset from every affine graph, including those not supporting the hull. -/
theorem ae_independent_interpolation [Fintype ι] (p : ι → E) :
    ∀ᵐ h : ι → ℝ, ∀ S : Set ι, (∃ f : E →ᵃ[ℝ] ℝ, ∀ i : S, f (p i) = h i) →
      AffineIndependent ℝ (fun i : S => p i) := by
  classical
  apply ae_all_iff.mpr
  intro S
  by_cases hi : AffineIndependent ℝ (fun i : S => p i)
  · exact Filter.Eventually.of_forall fun _ _ => hi
  have hne : graphHeights p S ≠ ⊤ := fun ht => hi (independent_of_graphHeights_top p S ht)
  apply ae_iff.mpr
  apply measure_mono_null _ (Measure.addHaar_submodule volume _ hne)
  intro h hh
  exact Classical.byContradiction fun hn => hh (fun hm => (hn hm).elim)

theorem ae_independent_contacts [Fintype ι] (p : ι → E) :
    ∀ᵐ h : ι → ℝ, ∀ f : E →ᵃ[ℝ] ℝ,
      AffineIndependent ℝ (fun i : {j | f (p j) = h j} => p i) := by
  filter_upwards [ae_independent_interpolation p] with h hh f
  exact hh _ ⟨f, fun i => i.property⟩

/-- In finite dimension, every full-dimensional contact cell is a simplex
with exactly one more vertex than the ambient dimension. -/
theorem ae_full_contact_simplex {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [Fintype ι] (p : ι → F) :
    ∀ᵐ h : ι → ℝ, ∀ f : F →ᵃ[ℝ] ℝ,
      let T := {j | f (p j) = h j}
      let q : T → F := fun i => p i
      (interior (convexHull ℝ (Set.range q))).Nonempty →
        AffineIndependent ℝ q ∧ Nat.card T = Module.finrank ℝ F + 1 := by
  classical
  filter_upwards [ae_independent_contacts p] with h hh f
  intro T q hi
  have ha : AffineIndependent ℝ q := hh f
  refine ⟨ha, ?_⟩
  rw [Nat.card_eq_fintype_card]
  exact ha.affineSpan_eq_top_iff_card_eq_finrank_add_one.mp
    (interior_convexHull_nonempty_iff_affineSpan_eq_top.mp hi)

end CubeEfficiency
