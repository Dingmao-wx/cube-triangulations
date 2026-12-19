import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset
open Finset Matrix
open scoped BigOperators

namespace CubeEfficiency
noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
def rows (X : V → I → ℝ) (v : I → V) : Matrix I I ℝ :=
  Matrix.of (fun i j => X (v i) j)
def mass (q : V → ℝ) (v : I → V) : ℝ := ∏ i, q (v i)

theorem mass_sum (q : V → ℝ) (hq : ∑ v, q v = 1) :
    ∑ v : I → V, mass q v = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (fun (_ : I) (v : V) => q v)]
  simp [hq]

private theorem perm_moment (X : V → I → ℝ) (q : V → ℝ) (d : I → ℝ)
    (h : ∀ i j, ∑ v, q v * X v i * X v j = if i = j then d i else 0)
    (σ τ : Equiv.Perm I) :
    (∑ v : I → V, mass q v * (∏ i, X (v i) (σ i)) * (∏ i, X (v i) (τ i))) =
    if σ = τ then (∏ i, d i) else 0 := by
  unfold mass
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (v : V) => q v * X v (σ i) * X v (τ i))]
  simp_rw [h]
  split
  next he =>
    subst τ
    simpa using Equiv.prod_comp σ d
  next he =>
    obtain ⟨i, hi⟩ : ∃ i, σ i ≠ τ i := by
      by_contra hnone
      exact he (Equiv.ext fun i => by by_contra hn; exact hnone ⟨i, hn⟩)
    exact Finset.prod_eq_zero (mem_univ i) (if_neg hi)

private theorem sign_square (σ : Equiv.Perm I) :
    ((↑(Equiv.Perm.sign σ) : ℤ) : ℝ) * ((↑(Equiv.Perm.sign σ) : ℤ) : ℝ) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

theorem det_second_moment (X : V → I → ℝ) (q : V → ℝ) (d : I → ℝ)
    (h : ∀ i j, ∑ v, q v * X v i * X v j = if i = j then d i else 0) :
    ∑ v : I → V, mass q v * (rows X v).det ^ 2 =
        (Fintype.card I).factorial * ∏ i, d i := by
  have expand (v : I → V) :
      (rows X v).det = ∑ σ : Equiv.Perm I,
          ((↑(Equiv.Perm.sign σ) : ℤ) : ℝ) * ∏ i, X (v i) (σ i) := by
    rw [← det_transpose, det_apply']
    rfl
  simp_rw [expand, pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have inner (σ : Equiv.Perm I) :
      (∑ v : I → V, ∑ τ : Equiv.Perm I, mass q v *
        ((((↑(Equiv.Perm.sign σ) : ℤ) : ℝ) * ∏ i, X (v i) (σ i)) *
         (((↑(Equiv.Perm.sign τ) : ℤ) : ℝ) * ∏ i, X (v i) (τ i)))) =
           ∏ i, d i := by
    rw [Finset.sum_comm, Finset.sum_eq_single σ]
    · simp_rw [show ∀ (a b c : ℝ), a * (b * c * (b * c)) =
           b * b * (a * c * c) by intros; ring,
         sign_square, one_mul]
      simpa using perm_moment X q d h σ σ
    · intro τ _ ht
      simp_rw [show ∀ (a b c e f : ℝ), a * (b * c * (e * f)) =
           b * e * (a * c * f) by intros; ring]
      rw [← Finset.mul_sum, perm_moment X q d h, if_neg (Ne.symm ht), mul_zero]
    · simp
  simp_rw [inner]
  simp [Fintype.card_perm]

theorem abs_det_le_root (X : V → I → ℝ) (q : V → ℝ) (d : I → ℝ)
    (hq : ∑ v, q v = 1) (hpos : ∀ v, 0 ≤ q v)
    (h : ∀ i j, ∑ v, q v * X v i * X v j = if i = j then d i else 0) :
    ∑ v : I → V, mass q v * |(rows X v).det| ≤
        Real.sqrt ((Fintype.card I).factorial * ∏ i, d i) := by
  have hp (v : I → V) : 0 ≤ mass q v :=
    Finset.prod_nonneg fun i _ => hpos (v i)
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun v : I → V => Real.sqrt (mass q v))
    (fun v => Real.sqrt (mass q v) * |(rows X v).det|)
  simp only [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (hp _), sq_abs] at cs
  rw [mass_sum q hq, one_mul, det_second_moment X q d h] at cs
  exact (Real.le_sqrt_of_sq_le cs)

end
end CubeEfficiency
