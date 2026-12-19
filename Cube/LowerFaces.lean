import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Real.Basic

namespace CubeEfficiency

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  {V : Set E} {h : E → ℝ} {f g : E →ᵃ[ℝ] ℝ} {x : E}

/-- Vertices on the graph of a lower supporting affine function. -/
def lowerContacts (V : Set E) (h : E → ℝ) (f : E →ᵃ[ℝ] ℝ) : Set E :=
  {v ∈ V | f v = h v}

private theorem graph_sum {ι : Type*} [Fintype ι] {w : ι → ℝ} {z : ι → E}
    (hw : ∑ i, w i = 1) (hx : ∑ i, w i • z i = x) (a : E →ᵃ[ℝ] ℝ) :
    ∑ i, w i * a (z i) = a x := by
  rw [← hx, ← Finset.affineCombination_eq_linear_combination _ z w hw,
    Finset.map_affineCombination _ z w hw a,
    Finset.affineCombination_eq_linear_combination _ _ w hw]
  simp only [Function.comp_apply, smul_eq_mul]

theorem le_on_contact_hull (hg : ∀ v ∈ V, g v ≤ h v)
    (hx : x ∈ convexHull ℝ (lowerContacts V h f)) : g x ≤ f x := by
  obtain ⟨ι, _, w, z, hw, h1, hz, he⟩ := mem_convexHull_iff_exists_fintype.mp hx
  rw [← graph_sum h1 he g, ← graph_sum h1 he f]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left ((hg _ (hz i).1).trans_eq (hz i).2.symm) (hw i)

/-- Any positive coefficient in the first representation forces contact
with the other graph. Interchanging the graphs gives the converse direction. -/
theorem positive_weight_common_contact {ι : Type*} [Fintype ι]
    {w : ι → ℝ} {z : ι → E} (hf : ∀ v ∈ V, f v ≤ h v)
    (hg : ∀ v ∈ V, g v ≤ h v) (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (hz : ∀ i, z i ∈ lowerContacts V h f) (he : ∑ i, w i • z i = x)
    (hx : x ∈ convexHull ℝ (lowerContacts V h g)) (i : ι) (hi : 0 < w i) :
    z i ∈ lowerContacts V h f ∩ lowerContacts V h g := by
  refine ⟨hz i, (hz i).1, (hg _ (hz i).1).eq_of_not_lt ?_⟩
  intro hlt
  apply not_lt_of_ge (le_on_contact_hull hf hx)
  rw [← graph_sum h1 he g, ← graph_sum h1 he f]
  exact Finset.sum_lt_sum
    (fun j _ => mul_le_mul_of_nonneg_left ((hg _ (hz j).1).trans_eq (hz j).2.symm) (hw j))
    ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left (hlt.trans_eq (hz i).2.symm) hi⟩

/-- Projected lower cells meet in the hull of their common vertices. -/
theorem lower_cell_inter (hf : ∀ v ∈ V, f v ≤ h v) (hg : ∀ v ∈ V, g v ≤ h v) :
    convexHull ℝ (lowerContacts V h f) ∩ convexHull ℝ (lowerContacts V h g) =
      convexHull ℝ (lowerContacts V h f ∩ lowerContacts V h g) := by
  classical
  refine Set.Subset.antisymm ?_ (Set.subset_inter
    (convexHull_mono Set.inter_subset_left) (convexHull_mono Set.inter_subset_right))
  rintro x ⟨hx, hy⟩
  obtain ⟨ι, _, w, z, hw, h1, hz, he⟩ := mem_convexHull_iff_exists_fintype.mp hx
  let t := Finset.univ.filter fun i => 0 < w i
  have hzero : ∀ i ∈ Finset.univ, i ∉ t → w i = 0 := by
    intro i hu hi
    exact le_antisymm (le_of_not_gt fun hp => hi (Finset.mem_filter.mpr ⟨hu, hp⟩)) (hw i)
  have ht : t ⊆ Finset.univ := Finset.subset_univ _
  have hsum : ∑ i ∈ t, w i = 1 := (Finset.sum_subset ht hzero).trans h1
  have hrep : ∑ i ∈ t, w i • z i = x := by
    rw [Finset.sum_subset ht _, he]
    intro i hu hi
    rw [hzero i hu hi, zero_smul]
  rw [← hrep]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => hw i) hsum fun i hi =>
    subset_convexHull ℝ _ (positive_weight_common_contact hf hg hw h1 hz he hy i
      (Finset.mem_filter.mp hi).2)

end CubeEfficiency

