import Cube.Main

open MeasureTheory Set CubeHeight
open scoped Classical
namespace CubeEfficiency
noncomputable section
variable {n : ℕ}

theorem ae_event_cell (n : ℕ) :
    ∀ᵐ h : Corner n → ℝ, ∀ v : Tuple n, h ∈ lowerEvent v → range v ∈ fullCells h := by
  filter_upwards [ae_independent_contacts (point (n := n))] with h hh v hv
  let u := fit v (h ∘ v)
  let l : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    ∑ j : Fin n, u (some j) • LinearMap.proj j
  let f := l.toAffineMap + AffineMap.const ℝ (Fin n → ℝ) (u none)
  have hf (x : Corner n) : f (point x) = u none + score (fun j => u (some j)) x := by
    change l (point x) + u none = _
    rw [add_comm]
    simp [l, LinearMap.sum_apply, point, score]
  have he (i) : f (point (v i)) = h (v i) := by
    have hm : (augmented v).mulVec u = h ∘ v := by
      unfold u fit
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hv.1),
        Matrix.one_mulVec]
    rw [augmented_mulVec] at hm
    exact (hf _).trans (congrFun hm i)
  have hs (x) (hx : x ∉ range v) : f (point x) < h x := by
    rw [hf]
    exact hv.2 ⟨x,hx⟩
  have hc : range v = contacts h f := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact he i
    · intro hx
      exact Classical.byContradiction fun hn => (hs x hn).ne hx
  refine ⟨f, ?_, hc, ?_⟩
  · intro x
    by_cases hx : x ∈ range v
    · obtain ⟨i,rfl⟩ := hx
      exact (he i).le
    · exact (hs x hx).le
  · have hi : AffineIndependent ℝ (fun i : range v => point i.val) := by
      rw [hc]
      exact hh f
    unfold hull
    rw [image_eq_range, interior_convexHull_nonempty_iff_affineSpan_eq_top,
      hi.affineSpan_eq_top_iff_card_eq_finrank_add_one,
      ← Fintype.card_congr (Equiv.ofInjective v (tuple_injective v hv.1))]
    simp [Module.finrank_pi]


theorem ordered_card_eq {n : ℕ} (h : Corner n → ℝ) (ht : isTri (fullCells h))
    (hevent : ∀ v : Tuple n, h ∈ lowerEvent v → range v ∈ fullCells h)
    (henum : ∀ (S : Set (Corner n)), S ∈ fullCells h → ∀ e : Option (Fin n) ≃ S,
      h ∈ lowerEvent (fun i => (e i).val)) :
    Nat.card (fullCells h) * (n+1).factorial = Nat.card {v : Tuple n // h ∈ lowerEvent v} := by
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
  have hs : Function.Surjective F := by
    rintro ⟨v,hv⟩
    let S : fullCells h := ⟨range v, hevent v hv⟩
    let e := Equiv.ofInjective v (tuple_injective v hv.1)
    refine ⟨(S, e.trans (E S).symm), Subtype.ext ?_⟩
    funext i
    exact congrArg Subtype.val ((E S).apply_symm_apply (e i))
  have hc := Nat.card_congr (Equiv.ofBijective F ⟨hi,hs⟩)
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Equiv.Perm (Option (Fin n))),
    Fintype.card_perm, Fintype.card_option, Fintype.card_fin] at hc
  exact hc


theorem expected_cells (n : ℕ) :
    (∫ h : Corner n → ℝ, (Nat.card (fullCells h) : ℝ) * ∏ x, density (h x)) =
      slopeCount n := by
  let d := fun h : Corner n → ℝ => ∏ x, density (h x)
  let f := fun v : Tuple n => (lowerEvent v).indicator d
  have hf (v : Tuple n) : Integrable (f v) :=
    (integrable_prod_density _).indicator (measurable_lowerEvent v)
  rw [← ordered_count_eq]
  simp_rw [← event_probability, ← integral_indicator (measurable_lowerEvent _)]
  change _ = (∑ v, ∫ h, f v h) / _
  rw [← integral_finset_sum _ (fun v _ => hf v), ← integral_div]
  apply integral_congr_ae
  filter_upwards [ae_isTri n, ae_event_cell n] with h ht he
  have hc : (Nat.card (fullCells h) : ℝ) * (↑(n+1).factorial : ℝ) =
      (Nat.card {v : Tuple n // h ∈ lowerEvent v} : ℝ) := by
    exact_mod_cast ordered_card_eq h ht he (lower_of_enum h ht)
  apply (eq_div_iff (by positivity)).mpr
  rw [mul_right_comm, hc, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [f, d, Set.indicator, ← Finset.sum_filter]

end
end CubeEfficiency