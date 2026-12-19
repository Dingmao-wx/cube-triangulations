import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace CubeEfficiency
variable {n : ℕ} (p : Fin n → ℝ)

def q (v : Fin n → Bool) : ℝ :=
  ∏ k, if v k then p k else 1 - p k

def X (v : Fin n → Bool) : Option (Fin n) → ℝ
  | none => 1
  | some k => (if v k then 1 else 0) - p k

def variance : Option (Fin n) → ℝ
  | none => 1
  | some k => p k * (1 - p k)

theorem q_nonneg (hp : ∀ k, 0 ≤ p k) (hp' : ∀ k, p k ≤ 1) (v : Fin n → Bool) :
    0 ≤ q p v := by
  apply Finset.prod_nonneg
  intro k _
  split
  · exact hp k
  · exact sub_nonneg.mpr (hp' k)

theorem sum_q : ∑ v, q p v = 1 := by
  unfold q
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool)
    (fun k b => if b then p k else 1 - p k)]
  apply Finset.prod_eq_one
  intro k _
  simp

private def factor (i : Option (Fin n)) (k : Fin n) (b : Bool) : ℝ :=
  if i = some k then (if b then 1 else 0) - p k else 1

private theorem factor_prod (v : Fin n → Bool) (i : Option (Fin n)) :
    X p v i = ∏ k, factor p i k (v k) := by
  cases i <;> simp [factor, X]

theorem sum_q_X_X (i j : Option (Fin n)) :
    ∑ v, q p v * X p v i * X p v j = if i = j then variance p i else 0 := by
  let f := fun (k : Fin n) (b : Bool) =>
    (if b then p k else 1 - p k) * factor p i k b * factor p j k b
  have h : ∑ v, q p v * X p v i * X p v j = ∏ k, ∑ b, f k b := by
    rw [Fintype.prod_sum (κ := fun _ : Fin n => Bool) f]
    simp only [f, Finset.prod_mul_distrib, ← factor_prod, q]
  rw [h]
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    cases i with
    | none => simp [f, factor, variance]
    | some a =>
      suffices ∀ k, ∑ b, f k b = if a = k then p k * (1 - p k) else 1 by
        simp only [this]
        simp [variance]
      intro k
      by_cases ha : a = k <;> simp [f, factor, ha]
      ring
  rw [if_neg hij]
  cases i with
  | none =>
    cases j with
    | none => exact (hij rfl).elim
    | some a =>
      apply Finset.prod_eq_zero (Finset.mem_univ a)
      simp [f, factor]
      ring
  | some a =>
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    simp [f, factor, Ne.symm hij]
    ring

end CubeEfficiency

