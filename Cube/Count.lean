import Cube.Definitions

open Set
open scoped Classical
namespace CubeEfficiency

theorem ordered_card_le {n : ℕ} (h : Corner n → ℝ) (ht : isTri (fullCells h))
    (henum : ∀ (S : Set (Corner n)), S ∈ fullCells h → ∀ e : Option (Fin n) ≃ S,
      h ∈ lowerEvent (fun i => (e i).val)) :
    Nat.card (fullCells h) * (n+1).factorial ≤ Nat.card {v : Tuple n // h ∈ lowerEvent v} := by
  let E (S : fullCells h) : Option (Fin n) ≃ S.val :=
    Fintype.equivOfCardEq (by
      have hc := (ht.1 S.val S.property).2
      rw [Nat.card_eq_fintype_card] at hc
      simp [hc])
  let F : fullCells h × Equiv.Perm (Option (Fin n)) → {v : Tuple n // h ∈ lowerEvent v} :=
    fun p => ⟨_, henum p.1.val p.1.property (p.2.trans (E p.1))⟩
  have hr (S : fullCells h) (p : Equiv.Perm (Option (Fin n))) :
      range (F (S,p)).val = S.val := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (E S (p i)).property
    · intro hx
      obtain ⟨i, hi⟩ := (p.trans (E S)).surjective ⟨x,hx⟩
      exact ⟨i, congrArg Subtype.val hi⟩
  have hi : Function.Injective F := by
    rintro ⟨S,p⟩ ⟨T,q⟩ hpq
    have hst : S = T := Subtype.ext (by rw [← hr S p, ← hr T q, hpq])
    subst T
    have hp : p = q := by
      apply Equiv.ext
      intro i
      exact (E S).injective (Subtype.ext (congrFun (congrArg Subtype.val hpq) i))
    rw [hp]
  have hc := Nat.card_le_card_of_injective F hi
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Equiv.Perm (Option (Fin n))),
    Fintype.card_perm, Fintype.card_option, Fintype.card_fin] at hc
  exact hc

end CubeEfficiency

