import Cube.Definitions

namespace CubeEfficiency
open Set Matrix
variable {n : ℕ}

theorem augmented_det_of_independent (v : Tuple n)
    (hi : AffineIndependent ℝ (fun i => point (v i))) : (augmented v).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit, Fintype.linearIndependent_iff]
  intro w hw i
  have h0 : ∑ j, w j = 0 := by
    simpa [Finset.sum_apply, Matrix.row, augmented, rows, X] using congrFun hw none
  have h1 : ∑ j, w j • point (v j) = 0 := by
    ext k
    simpa [Finset.sum_apply, Matrix.row, augmented, rows, X, point] using congrFun hw (some k)
  exact hi.eq_zero_of_sum_eq_zero h0 h1 i (Finset.mem_univ _)

theorem affine_score (f : (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    ∃ s a, ∀ x : Corner n, f (point x) = s + score a x := by
  refine ⟨f 0, fun j => f.linear (Pi.single j 1), fun x => ?_⟩
  have h : point x = ∑ j, point x j • (Pi.single j 1 : Fin n → ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have h' : f (point x) = f.linear (point x) + f 0 := by
    simpa using f.map_vadd 0 (point x)
  rw [h', add_comm, h, map_sum]
  simp only [map_smul, smul_eq_mul, point, score, mul_comm]

theorem lower_of_enum (h : Corner n → ℝ) (ht : isTri (fullCells h))
    (S : Set (Corner n)) (hS : S ∈ fullCells h) (e : Option (Fin n) ≃ S) :
    h ∈ lowerEvent (fun i => (e i).val) := by
  let v : Tuple n := fun i => (e i).val
  have hv := augmented_det_of_independent v ((ht.1 S hS).1.comp_embedding e.toEmbedding)
  obtain ⟨f, hle, heq, _⟩ := hS
  obtain ⟨s, a, ha⟩ := affine_score f
  have hy : h ∘ v = fun i => s + score a (v i) := by
    funext i
    have hm : v i ∈ contacts h f := heq ▸ (e i).property
    exact (show f (point (v i)) = h (v i) from hm).symm.trans (ha _)
  refine ⟨hv, ?_⟩
  intro x
  change predicted v (h ∘ v) x < h x.val
  have hx : x.val ∉ S := by
    intro hx
    apply x.property
    exact ⟨e.symm ⟨x.val, hx⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
  have hs : f (point x.val) < h x.val := by
    apply lt_of_le_of_ne (hle _)
    intro he
    exact hx ((Set.ext_iff.mp heq x.val).mpr he)
  rw [predicted, hy, show fit v (fun i => s + score a (v i)) = _ from fit_augmented v hv s a]
  rw [ha] at hs
  exact hs

end CubeEfficiency

