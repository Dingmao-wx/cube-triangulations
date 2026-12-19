import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Convex.Topology

namespace CubeEfficiency

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  {V : Set E} {h : E → ℝ} {x : E}

/-- Convex hull of a finite configuration lifted by arbitrary heights. -/
def liftedHull (V : Set E) (h : E → ℝ) : Set (E × ℝ) :=
  convexHull ℝ ((fun v => (v, h v)) '' V)

theorem liftedHull_fst (V : Set E) (h : E → ℝ) :
    Prod.fst '' liftedHull V h = convexHull ℝ V := by
  change (LinearMap.fst ℝ E ℝ) '' convexHull ℝ _ = _
  rw [LinearMap.image_convexHull, Set.image_image]
  simp

def isLowestLift (V : Set E) (h : E → ℝ) (x : E) (t : ℝ) : Prop :=
  (x, t) ∈ liftedHull V h ∧ ∀ u : ℝ, (x, u) ∈ liftedHull V h → t ≤ u

theorem exists_unique_lowest_lift [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (hV : V.Finite) (h : E → ℝ) (hx : x ∈ convexHull ℝ V) :
    ∃! t, isLowestLift V h x t := by
  rw [← liftedHull_fst V h] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  have hc : IsCompact (liftedHull V h) := (hV.image _).isCompact_convexHull
  have hs := hc.inter_right (isClosed_eq (continuous_fst : Continuous (@Prod.fst E ℝ))
    (continuous_const (y := p.1)))
  obtain ⟨⟨y, t⟩, ⟨ht, he⟩, hm⟩ := hs.exists_isMinOn ⟨p, hp, rfl⟩ continuous_snd.continuousOn
  change y = p.1 at he
  subst y
  have ha : isLowestLift V h p.1 t := ⟨ht, fun u hu => hm (show (p.1, u) ∈ _ from ⟨hu, rfl⟩)⟩
  exact ⟨t, ha, fun u hu => le_antisymm (hu.2 t ht) (ha.2 u hu.1)⟩

theorem lowest_lift_convex {y : E} {s t u a b : ℝ}
    (hx : isLowestLift V h x s) (hy : isLowestLift V h y t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hz : isLowestLift V h (a • x + b • y) u) : u ≤ a * s + b * t :=
  hz.2 _ ((convex_convexHull ℝ _) hx.1 hy.1 ha hb hab)

private theorem graph_eval_sum {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (z : ι → E) (hw : ∑ i, w i = 1) (f : E →ᵃ[ℝ] ℝ) :
    f (∑ i, w i • z i) = ∑ i, w i * f (z i) := by
  rw [← Finset.affineCombination_eq_linear_combination _ z w hw,
    Finset.map_affineCombination _ z w hw f,
    Finset.affineCombination_eq_linear_combination _ _ w hw]
  simp only [Function.comp_apply, smul_eq_mul]

theorem support_le_lift {f : E →ᵃ[ℝ] ℝ} (hf : ∀ v ∈ V, f v ≤ h v)
    {t : ℝ} (ht : (x, t) ∈ liftedHull V h) : f x ≤ t := by
  obtain ⟨ι, _, w, z, hw, h1, hz, he⟩ := mem_convexHull_iff_exists_fintype.mp ht
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx hy
  rw [← hx, ← hy, graph_eval_sum _ h1 f]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i)
  obtain ⟨v, hv, hvz⟩ := hz i
  rw [← hvz]
  exact hf v hv

theorem lowest_lift_of_contact_hull {f : E →ᵃ[ℝ] ℝ} (hf : ∀ v ∈ V, f v ≤ h v)
    (hx : x ∈ convexHull ℝ {v ∈ V | f v = h v}) : isLowestLift V h x (f x) := by
  refine ⟨?_, fun _ ht => support_le_lift hf ht⟩
  obtain ⟨ι, _, w, z, hw, h1, hz, he⟩ := mem_convexHull_iff_exists_fintype.mp hx
  refine mem_convexHull_of_exists_fintype w (fun i => (z i, f (z i))) hw h1
    (fun i => ⟨z i, (hz i).1, Prod.ext rfl (hz i).2.symm⟩) ?_
  apply Prod.ext
  · simpa only [Prod.fst_sum, Prod.smul_fst] using he
  · simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul]
    rw [← he, graph_eval_sum _ h1 f]

/-- A supporting graph reaches the lower hull precisely over its contact cell. -/
theorem lowest_lift_iff_contact_hull {f : E →ᵃ[ℝ] ℝ} (hf : ∀ v ∈ V, f v ≤ h v) :
    isLowestLift V h x (f x) ↔ x ∈ convexHull ℝ {v ∈ V | f v = h v} := by
  classical
  refine ⟨fun hx => ?_, lowest_lift_of_contact_hull hf⟩
  obtain ⟨ι, _, w, z, hw, h1, hz, he⟩ := mem_convexHull_iff_exists_fintype.mp hx.1
  have hfst := congrArg Prod.fst he
  have hsnd := congrArg Prod.snd he
  simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hfst hsnd
  have hle : ∀ i, f (z i).1 ≤ (z i).2 := by
    intro i
    obtain ⟨v, hv, hvz⟩ := hz i
    rw [← hvz]
    exact hf v hv
  have tight (i : ι) (hi : 0 < w i) : f (z i).1 = (z i).2 := by
    refine (hle i).eq_of_not_lt fun hlt => ?_
    have hlt' : ∑ j, w j * f (z j).1 < ∑ j, w j * (z j).2 :=
      Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hle j) (hw j))
        ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left hlt hi⟩
    rw [← graph_eval_sum (fun j => (z j).1) h1 f, hfst, hsnd] at hlt'
    exact lt_irrefl _ hlt'
  let t := Finset.univ.filter fun i => 0 < w i
  have hzero : ∀ i ∈ Finset.univ, i ∉ t → w i = 0 := by
    intro i hu hi
    exact le_antisymm (le_of_not_gt fun hp => hi (Finset.mem_filter.mpr ⟨hu, hp⟩)) (hw i)
  have ht : t ⊆ Finset.univ := Finset.subset_univ _
  have hsum : ∑ i ∈ t, w i = 1 := (Finset.sum_subset ht hzero).trans h1
  have hrep : ∑ i ∈ t, w i • (z i).1 = x := by
    rw [Finset.sum_subset ht _, hfst]
    intro i hu hi
    rw [hzero i hu hi, zero_smul]
  rw [← hrep]
  apply (convex_convexHull ℝ _).sum_mem (fun i _ => hw i) hsum
  intro i hi
  apply subset_convexHull
  have hti := tight i (Finset.mem_filter.mp hi).2
  obtain ⟨v, hv, hvz⟩ := hz i
  rw [← hvz] at hti ⊢
  exact ⟨hv, hti⟩

section Coverage

variable [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

omit [AddCommGroup E] [Module ℝ E] [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
private theorem interior_union_thin {s t : Set E} (ht : IsClosed t)
    (hs : ¬ (interior s).Nonempty) : interior (s ∪ t) ⊆ t := by
  intro x hx
  by_contra hxt
  apply hs
  have hu : interior (s ∪ t) ∩ tᶜ ⊆ s := by
    intro y hy
    exact (interior_subset hy.1 : y ∈ s ∪ t).resolve_right hy.2
  exact ⟨x, interior_maximal hu (isOpen_interior.inter ht.isOpen_compl) ⟨hx, hxt⟩⟩

private theorem discard_thin_cells {C : Set (Set E)} (hC : C.Finite)
    (hf : ∀ s ∈ C, s.Finite) :
    interior (⋃ s ∈ C, convexHull ℝ s) ⊆
      ⋃ s ∈ C, ⋃ (_ : (interior (convexHull ℝ s)).Nonempty), convexHull ℝ s := by
  induction C, hC using Set.Finite.induction_on with
  | empty => simp
  | @insert s C hs hC ih =>
    simp only [Set.biUnion_insert]
    by_cases hi : (interior (convexHull ℝ s)).Nonempty
    · simp only [hi, Set.iUnion_true]
      intro x hx
      by_cases hx' : x ∈ convexHull ℝ s
      · exact Or.inl hx'
      apply Or.inr
      apply ih (fun t ht => hf t (Set.mem_insert_of_mem _ ht))
      have hc := (hf s (Set.mem_insert _ _)).isClosed_convexHull
      apply interior_maximal (t := interior (convexHull ℝ s ∪ ⋃ t ∈ C, convexHull ℝ t) ∩
        (convexHull ℝ s)ᶜ) _ (isOpen_interior.inter hc.isOpen_compl) (show x ∈ _ from ⟨hx, hx'⟩)
      intro y hy
      exact (interior_subset hy.1 : y ∈ convexHull ℝ s ∪ ⋃ t ∈ C, convexHull ℝ t).resolve_left hy.2
    · have hfc : ∀ t ∈ C, Set.Finite t := fun t ht => hf t (Set.mem_insert_of_mem _ ht)
      exact (interior_maximal (interior_union_thin (hC.isClosed_biUnion fun t ht =>
        (hfc t ht).isClosed_convexHull) hi) isOpen_interior).trans (by
          intro x hx
          exact Or.inr (ih hfc (by exact hx)))

/-- For a finite configuration, coverage of the interior by any family of
vertex cells implies coverage of the whole polytope by its full-dimensional cells. -/
theorem full_cells_cover {C : Set (Set E)} (hV : V.Finite) (hC : ∀ s ∈ C, s ⊆ V)
    (hi : (interior (convexHull ℝ V)).Nonempty)
    (hcover : interior (convexHull ℝ V) ⊆ ⋃ s ∈ C, convexHull ℝ s) :
    convexHull ℝ V ⊆ ⋃ s ∈ C, ⋃ (_ : (interior (convexHull ℝ s)).Nonempty), convexHull ℝ s := by
  have hc : C.Finite := hV.powerset.subset fun s hs => hC s hs
  have hf : ∀ s ∈ C, s.Finite := fun s hs => hV.subset (hC s hs)
  have hsub := (interior_maximal hcover isOpen_interior).trans (discard_thin_cells hc hf)
  have hclosed := hc.isClosed_biUnion (f := fun s =>
    ⋃ (_ : (interior (convexHull ℝ s)).Nonempty), convexHull ℝ s) (by
      intro s hs
      by_cases h : (interior (convexHull ℝ s)).Nonempty
      · simpa [h] using (hf s hs).isClosed_convexHull
      · simp [h])
  have hcl := closure_minimal hsub hclosed
  rw [(convex_convexHull ℝ V).closure_interior_eq_closure_of_nonempty_interior hi] at hcl
  exact subset_closure.trans hcl



theorem interior_support_exists (hV : V.Finite) (h : E → ℝ)
    (hx : x ∈ interior (convexHull ℝ V)) :
    ∃ f : E →ᵃ[ℝ] ℝ, (∀ v ∈ V, f v ≤ h v) ∧ isLowestLift V h x (f x) := by
  obtain ⟨t, ht, _⟩ := exists_unique_lowest_lift hV h (interior_subset hx)
  let U : Set (E × ℝ) := {p | ∃ r, (p.1, r) ∈ liftedHull V h ∧ r ≤ p.2}
  have hu : Convex ℝ U := by
    rintro p ⟨r, hr, hr'⟩ q ⟨s, hs, hs'⟩ a b ha hb hab
    exact ⟨a * r + b * s, (convex_convexHull ℝ _) hr hs ha hb hab,
      add_le_add (mul_le_mul_of_nonneg_left hr' ha) (mul_le_mul_of_nonneg_left hs' hb)⟩
  have hn : (x, t) ∉ interior U := by
    intro hi
    have hpre : (fun r : ℝ => (x, r)) ⁻¹' interior U ⊆ Set.Ici t := by
      intro r hr
      obtain ⟨u, hu', hur⟩ := (interior_subset (show (x, r) ∈ interior U from hr) : (x,r) ∈ U)
      exact (ht.2 u hu').trans hur
    have hmem : t ∈ interior (Set.Ici t) := interior_maximal hpre
      (isOpen_interior.preimage (continuous_const.prodMk continuous_id)) hi
    simp at hmem
  have hc : IsCompact (liftedHull V h) := (hV.image _).isCompact_convexHull
  obtain ⟨M, hM⟩ := hc.bddAbove_image continuous_snd.continuousOn
  have hbox : interior (convexHull ℝ V) ×ˢ Set.Ioi M ⊆ U := by
    rintro ⟨y, u⟩ ⟨hy, hu'⟩
    have hy' : y ∈ convexHull ℝ V := interior_subset hy
    rw [← liftedHull_fst V h] at hy'
    obtain ⟨p, hp, rfl⟩ := hy'
    exact ⟨p.2, hp, (hM (Set.mem_image_of_mem Prod.snd hp)).trans (le_of_lt hu')⟩
  have htop : (x, M + 1) ∈ interior U := interior_maximal hbox
    (isOpen_interior.prod isOpen_Ioi) ⟨hx, lt_add_one M⟩
  obtain ⟨L, hL⟩ := geometric_hahn_banach_point_open hu.interior isOpen_interior hn
  have hall : U ⊆ {p | L (x,t) ≤ L p} := by
    have hsub : interior U ⊆ {p | L (x,t) ≤ L p} := fun p hp => (hL p hp).le
    have hc' := closure_minimal hsub (isClosed_le continuous_const L.continuous)
    rw [hu.closure_interior_eq_closure_of_nonempty_interior ⟨_, htop⟩] at hc'
    exact subset_closure.trans hc'
  let c := L (0, 1)
  have hsplit (y : E) (r : ℝ) : L (y,r) = L (y,0) + r * c := by
    have he : (y,r) = (y,0) + r • ((0,1) : E × ℝ) := by simp
    rw [he, map_add, map_smul]
    rfl
  have hpos : 0 < c := by
    have hl := hL _ htop
    rw [hsplit x t, hsplit x (M+1), add_lt_add_iff_left] at hl
    have htm : t ≤ M := hM (Set.mem_image_of_mem Prod.snd ht.1)
    exact pos_of_mul_pos_right (show 0 < (M + 1 - t) * c by
      rw [sub_mul]; exact sub_pos.mpr hl) (sub_nonneg.mpr (htm.trans (lt_add_one M).le))
  let f : E →ᵃ[ℝ] ℝ := c⁻¹ • (AffineMap.const ℝ E (L (x,t)) -
    (L.toLinearMap.comp (LinearMap.inl ℝ E ℝ)).toAffineMap)
  have hval (y : E) : f y = (L (x,t) - L (y,0)) / c := by
    rw [div_eq_inv_mul]
    rfl
  refine ⟨f, ?_, ?_⟩
  · intro v hv
    have hv' : L (x,t) ≤ L (v,h v) :=
      hall ⟨h v, subset_convexHull ℝ _ ⟨v,hv,rfl⟩, le_rfl⟩
    rw [hsplit v, add_comm] at hv'
    rw [hval, div_le_iff₀ hpos, sub_le_iff_le_add]
    exact hv'
  · rw [hval, hsplit x t, add_sub_cancel_left, mul_div_cancel_right₀ _ hpos.ne']
    exact ht

/-- Full-dimensional projected lower cells cover the entire polytope. -/
theorem full_lower_cells_cover (hV : V.Finite) (h : E → ℝ)
    (hi : (interior (convexHull ℝ V)).Nonempty) (hx : x ∈ convexHull ℝ V) :
    ∃ f : E →ᵃ[ℝ] ℝ, (∀ v ∈ V, f v ≤ h v) ∧
      (interior (convexHull ℝ {v ∈ V | f v = h v})).Nonempty ∧
      x ∈ convexHull ℝ {v ∈ V | f v = h v} := by
  let C : Set (Set E) := {s | ∃ f : E →ᵃ[ℝ] ℝ, (∀ v ∈ V, f v ≤ h v) ∧
    s = {v ∈ V | f v = h v}}
  have hC : ∀ s ∈ C, s ⊆ V := by
    rintro _ ⟨f, _, rfl⟩ v hv
    exact hv.1
  have hcover : interior (convexHull ℝ V) ⊆ ⋃ s ∈ C, convexHull ℝ s := by
    intro y hy
    obtain ⟨f, hf, he⟩ := interior_support_exists hV h hy
    exact Set.mem_iUnion₂.mpr ⟨_, ⟨f, hf, rfl⟩, (lowest_lift_iff_contact_hull hf).mp he⟩
  obtain ⟨s, ⟨f, hf, rfl⟩, hm⟩ := Set.mem_iUnion₂.mp (full_cells_cover hV hC hi hcover hx)
  obtain ⟨hfull, hmem⟩ := Set.mem_iUnion.mp hm
  exact ⟨f, hf, hfull, hmem⟩

end Coverage
end CubeEfficiency
