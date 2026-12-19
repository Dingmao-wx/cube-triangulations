import Cube.Definitions
import Cube.Existence
import Cube.Generic
import Cube.LowerFaces

open Set MeasureTheory
open scoped Classical

namespace CubeEfficiency
noncomputable section
variable {n : ℕ}

theorem point_injective : Function.Injective (point (n := n)) := by
  intro x y he
  funext i
  have h := congrFun he i
  cases hx : x i <;> cases hy : y i <;> simp_all [point]

private theorem cube_pi (n : ℕ) :
    convexHull ℝ (range (point (n := n))) =
      (univ : Set (Fin n)).pi (fun _ => Icc (0 : ℝ) 1) := by
  have hr : range (point (n := n)) =
      (univ : Set (Fin n)).pi (fun _ => ({0,1} : Set ℝ)) := by
    ext x
    constructor
    · rintro ⟨v, rfl⟩ i _
      cases hi : v i <;> simp [point, hi]
    · intro hx
      refine ⟨fun i => decide (x i = 1), ?_⟩
      funext i
      have hi : x i = 0 ∨ x i = 1 := hx i (mem_univ _)
      rcases hi with hi | hi <;> simp [point, hi]
  rw [hr, convexHull_pi]
  simp only [convexHull_pair, segment_eq_Icc (zero_le_one : (0 : ℝ) ≤ 1)]

theorem cube_hull (n : ℕ) :
    convexHull ℝ (range (point (n := n))) = Icc (0 : Fin n → ℝ) 1 := by
  rw [cube_pi]
  ext x
  exact ⟨fun h => ⟨fun i => (h i (mem_univ _)).1, fun i => (h i (mem_univ _)).2⟩,
    fun h i _ => ⟨h.1 i, h.2 i⟩⟩

private theorem cube_interior (n : ℕ) :
    (interior (convexHull ℝ (range (point (n := n))))).Nonempty := by
  rw [cube_pi, interior_pi_set (finite_univ)]
  refine ⟨fun _ => (1 / 2 : ℝ), fun i _ => ?_⟩
  rw [interior_Icc]
  exact ⟨by norm_num, by norm_num⟩

private def heightExt (h : Corner n → ℝ) : (Fin n → ℝ) → ℝ :=
  Function.extend point h (fun _ => 0)

private theorem heightExt_point (h : Corner n → ℝ) (i : Corner n) :
    heightExt h (point i) = h i := point_injective.extend_apply _ _ _

private theorem contact_image (h : Corner n → ℝ) (f : (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    point '' contacts h f = lowerContacts (range point) (heightExt h) f := by
  apply Set.Subset.antisymm
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨mem_range_self _, (show f (point v) = h v from hv).trans (heightExt_point h v).symm⟩
  · rintro _ ⟨⟨v, rfl⟩, hv⟩
    exact ⟨v, hv.trans (heightExt_point h v), rfl⟩

private theorem support_ext {h : Corner n → ℝ} {f : (Fin n → ℝ) →ᵃ[ℝ] ℝ}
    (hf : ∀ i, f (point i) ≤ h i) : ∀ v ∈ range point, f v ≤ heightExt h v := by
  rintro _ ⟨i, rfl⟩
  rw [heightExt_point]
  exact hf i

theorem fullCells_inter (h : Corner n → ℝ) {S T : Set (Corner n)}
    (hS : S ∈ fullCells h) (hT : T ∈ fullCells h) :
    hull S ∩ hull T = hull (S ∩ T) := by
  obtain ⟨f, hf, rfl, _⟩ := hS
  obtain ⟨g, hg, rfl, _⟩ := hT
  unfold hull
  rw [image_inter point_injective, contact_image, contact_image]
  exact lower_cell_inter (support_ext hf) (support_ext hg)

theorem fullCells_cover_cube (h : Corner n → ℝ) (x : Fin n → ℝ) (hx : x ∈ Icc 0 1) :
    ∃ S ∈ fullCells h, x ∈ hull S := by
  rw [← cube_hull] at hx
  obtain ⟨f, hf, hi, hm⟩ := full_lower_cells_cover (finite_range point) (heightExt h)
    (cube_interior n) hx
  have he : hull (contacts h f) =
      convexHull ℝ {v ∈ range point | f v = heightExt h v} := by
    unfold hull
    rw [contact_image]
    rfl
  rw [← he] at hi hm
  refine ⟨contacts h f, ⟨f, ?_, rfl, hi⟩, hm⟩
  intro i
  exact (hf (point i) (mem_range_self _)).trans_eq (heightExt_point h i)

theorem ae_isTri (n : ℕ) : ∀ᵐ h : Corner n → ℝ, isTri (fullCells h) := by
  filter_upwards [ae_full_contact_simplex (point (n := n))] with h hh
  refine ⟨?_, fun _ hS _ hT => fullCells_inter h hS hT, fullCells_cover_cube h⟩
  rintro _ ⟨f, _, rfl, hi⟩
  unfold hull at hi
  rw [image_eq_range] at hi
  obtain ⟨ha, hc⟩ := hh f hi
  rw [Module.finrank_pi, Fintype.card_fin] at hc
  exact ⟨ha, hc⟩

end
end CubeEfficiency
