import Cube.Definitions
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Data.Set.Card

namespace CubeEfficiency
open Set

theorem hull_subset_cube {n : ℕ} (S : Set (Corner n)) :
    hull S ⊆ Set.Icc 0 1 := by
  apply convexHull_min _ (convex_Icc _ _)
  rintro _ ⟨x, _, rfl⟩
  constructor <;> intro i <;> simp [point] <;> split <;> simp

private theorem card_full {n : ℕ} (U : Set (Corner n))
    (hi : AffineIndependent ℝ (fun x : U => point x.val))
    (hu : (interior (hull U)).Nonempty) : Nat.card U = n + 1 := by
  classical
  have ha := affineSpan_eq_top_of_nonempty_interior (s := point '' U) hu
  have he : Set.range (fun x : U => point x.val) = point '' U := by
    ext y
    simp
  rw [← he, hi.affineSpan_eq_top_iff_card_eq_finrank_add_one] at ha
  simpa [Nat.card_eq_fintype_card] using ha

theorem interiors_disjoint {n : ℕ} {C : Set (Set (Corner n))} (ht : isTri C)
    {S T : Set (Corner n)} (hs : S ∈ C) (ht' : T ∈ C) (hne : S ≠ T) :
    Disjoint (interior (hull S)) (interior (hull T)) := by
  classical
  rw [Set.disjoint_iff_inter_eq_empty, ← interior_inter, ht.2.1 S hs T ht']
  by_contra h
  let e : ↥(S ∩ T : Set (Corner n)) ↪ S :=
    ⟨fun x => ⟨x.val, x.property.1⟩,
      fun _ _ h => Subtype.ext (congrArg (fun z : S => z.val) h)⟩
  have hi : AffineIndependent ℝ (fun x : ↥(S ∩ T : Set (Corner n)) => point x.val) :=
    (ht.1 S hs).1.comp_embedding e
  have hc := card_full (S ∩ T) hi (Set.nonempty_iff_ne_empty.mpr h)
  have hS : S ∩ T = S := Set.eq_of_subset_of_ncard_le inter_subset_left
    (by rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, (ht.1 S hs).2, hc])
  have hT : S ∩ T = T := Set.eq_of_subset_of_ncard_le inter_subset_right
    (by rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, (ht.1 T ht').2, hc])
  exact hne (hS.symm.trans hT)

end CubeEfficiency

