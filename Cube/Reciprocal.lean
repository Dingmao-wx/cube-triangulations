import Cube.Centroid

open Finset
namespace CubeEfficiency

/-- Sum over the choices of the omitted draw. No independence is needed. -/
theorem leave_one_out {I : Type*} [Fintype I] [DecidableEq I]
    (x : I → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i, x i / (1 + ∑ j ∈ univ.erase i, x j) ≤ 1 := by
  let t := ∑ i, x i
  have ht : 0 ≤ t := sum_nonneg fun i _ => (hx i).1
  by_cases hz : t = 0
  · have hzero (i : I) : x i = 0 := by
      apply le_antisymm _ (hx i).1
      exact (single_le_sum (f := x) (fun j _ => (hx j).1) (mem_univ i)).trans_eq hz
    simp [hzero]
  have hp := lt_of_le_of_ne ht (Ne.symm hz)
  calc
    _ ≤ ∑ i, x i / t := by
      apply sum_le_sum
      intro i _
      apply div_le_div_of_nonneg_left (hx i).1 hp
      unfold t
      rw [← add_sum_erase _ x (mem_univ i)]
      exact add_le_add (hx i).2 le_rfl
    _ = 1 := by rw [← sum_div]; exact div_self hz

/-- A finite exchangeable law. The mass and the draws are preserved by
the given permutations of the sample space. -/
theorem exchangeable_reciprocal {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω]
    (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w) (hs : ∑ w, p w = 1)
    (x : Ω → I → ℝ) (hx : ∀ w i, x w i ∈ Set.Icc (0 : ℝ) 1)
    (a : I) (e : I → Ω ≃ Ω)
    (he : ∀ i w, p (e i w) = p w)
    (hswap : ∀ i w j, x (e i w) j = x w (Equiv.swap a i j)) :
    (Fintype.card I : ℝ) *
      (∑ w, p w * (x w a / (1 + ∑ j ∈ univ.erase a, x w j))) ≤ 1 := by
  let f := fun i w => p w * (x w i / (1 + ∑ j ∈ univ.erase i, x w j))
  have hm (i : I) : ∑ w, f a w = ∑ w, f i w := by
    rw [← (e i).sum_comp (f a)]
    apply sum_congr rfl
    intro w _
    have ht : ∑ j, x (e i w) j = ∑ j, x w j := by
      simp_rw [hswap]
      exact Equiv.sum_comp (Equiv.swap a i) (x w)
    rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ (x w) (mem_univ i),
      hswap, Equiv.swap_apply_left] at ht
    unfold f
    rw [he, hswap, Equiv.swap_apply_left, add_left_cancel ht]
  calc
    _ = ∑ i : I, ∑ w, f a w := by simp [f]
    _ = ∑ i, ∑ w, f i w := sum_congr rfl fun i _ => hm i
    _ ≤ 1 := by
      rw [sum_comm, ← hs]
      apply sum_le_sum
      intro w _
      unfold f
      rw [← mul_sum]
      exact mul_le_of_le_one_right (hp w) (leave_one_out _ (hx w))

end CubeEfficiency

