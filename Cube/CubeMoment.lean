import Cube.Bernoulli
import Cube.Moment

namespace CubeEfficiency
noncomputable section
open Matrix Finset

abbrev Corner (n : ℕ) := Fin n → Bool
abbrev Tuple (n : ℕ) := Option (Fin n) → Corner n
variable {n : ℕ}

/-- The matrix of lifted affine coordinates before centering. -/
def augmented (v : Tuple n) := rows (X (fun _ => 0)) v

theorem center_det (p : Fin n → ℝ) (v : Tuple n) :
    (rows (X p) v).det = (augmented v).det := by
  classical
  let A (s : Finset (Fin n)) := rows (X (fun j => if j ∈ s then p j else 0)) v
  have aux (s : Finset (Fin n)) : (A s).det = (augmented v).det := by
    induction s using Finset.induction_on with
    | empty => simp [A, augmented]
    | @insert j s hj ih =>
      have hA : A (insert j s) =
          (A s).updateCol (some j) (fun i => A s i (some j) + (-p j) • A s i none) := by
        ext i k
        cases k with
        | none => simp [A, rows, X]
        | some l =>
          by_cases h : l = j
          · subst l
            simp [A, rows, X, hj, sub_eq_add_neg]
          · simp [A, rows, X, h]
      rw [hA, Matrix.det_updateCol_add_smul_self _ (by simp) _, ih]
  simpa [A] using aux univ

def meanAbs (p : Fin n → ℝ) :=
  ∑ v : Tuple n, mass (q p) v * |(augmented v).det|

theorem cube_second_moment (p : Fin n → ℝ) :
    ∑ v : Tuple n, mass (q p) v * (augmented v).det ^ 2 =
      (↑(n+1).factorial : ℝ) * ∏ j, p j * (1 - p j) := by
  have h := det_second_moment (X p) (q p) (variance p) (sum_q_X_X p)
  simp only [center_det, Fintype.card_option, Fintype.card_fin,
    Fintype.prod_option, variance, one_mul] at h
  exact h

theorem cube_first_moment (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j)
    (hp' : ∀ j, p j ≤ 1) :
    meanAbs p ≤ Real.sqrt (↑(n+1).factorial : ℝ) *
        ∏ j, Real.sqrt (p j * (1 - p j)) := by
  have h := abs_det_le_root (X p) (q p) (variance p) (sum_q p) (q_nonneg p hp hp')
    (sum_q_X_X p)
  simp only [center_det, Fintype.card_option, Fintype.card_fin,
    Fintype.prod_option, variance, one_mul] at h
  have hprod (s : Finset (Fin n)) :
      Real.sqrt (∏ j ∈ s, p j * (1 - p j)) =
        ∏ j ∈ s, Real.sqrt (p j * (1 - p j)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
        rw [prod_insert hj, prod_insert hj, Real.sqrt_mul
          (mul_nonneg (hp j) (sub_nonneg.mpr (hp' j))), ih]
  rw [Real.sqrt_mul (Nat.cast_nonneg _), hprod] at h
  exact h

end
end CubeEfficiency
