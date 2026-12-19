import Cube.Definitions
import Cube.Centroid

namespace CubeEfficiency
open Set Matrix

variable {n : ℕ}

private theorem convex_region :
    Convex ℝ {y : Fin n → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1} := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro i
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    exact (add_le_add (mul_le_of_le_one_right ha hx.2)
      (mul_le_of_le_one_right hb hy.2)).trans_eq hab

theorem hull_enclosure (S : Set (Corner n))
    (hi : AffineIndependent ℝ (fun i : S => point (n:=n) i.val))
    (hc : Nat.card S = n + 1) :
    ∃ (b : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ),
      A.det ≠ 0 ∧ |A.det| ≤ (Real.sqrt (n : ℝ)) ^ n ∧
      hull S ⊆ (fun y => b + A.mulVec y) ''
        {y : Fin n → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1} := by
  classical
  let e : Option (Fin n) ≃ S := Fintype.equivOfCardEq (by
    simpa [Nat.card_eq_fintype_card] using hc.symm)
  let p := fun i => point (e i).val
  let b := p none
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => p (some j) i - b i
  refine ⟨b, A, ?_, ?_, ?_⟩
  · have hi' : AffineIndependent ℝ p := hi.comp_embedding e.toEmbedding
    have hl := (affineIndependent_iff_linearIndependent_vsub ℝ p none).mp hi'
    let g : Fin n → {i : Option (Fin n) // i ≠ none} := fun j => ⟨some j, by simp⟩
    have hg : Function.Injective g := by
      intro i j h
      exact Option.some.inj (congrArg Subtype.val h)
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.linearIndependent_cols_iff_isUnit]
    exact hl.comp g hg
  · refine (hadamard_columns A).trans ?_
    have h : ∀ j, ∑ i, A i j ^ 2 ≤ (n : ℝ) := by
      intro j
      calc
        _ ≤ ∑ _ : Fin n, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          simp [A, b, p, point]
          split_ifs <;> norm_num
        _ = _ := by simp
    simpa using (Finset.prod_le_prod (s := Finset.univ)
      (fun j _ => Real.sqrt_nonneg (∑ i, A i j ^ 2)) (fun j _ => Real.sqrt_le_sqrt (h j)))
  · let f : (Fin n → ℝ) →ᵃ[ℝ] (Fin n → ℝ) :=
      AffineMap.const ℝ _ b + (toLin' A).toAffineMap
    refine convexHull_min ?_ (Convex.affine_image f convex_region)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
    have he : point x = p i := by simp [p, hi]
    rw [he]
    cases i with
    | none =>
      refine ⟨0, by simp, ?_⟩
      change b + A.mulVec 0 = b
      simp
    | some j =>
      refine ⟨Pi.single j 1, ?_, ?_⟩
      · constructor
        · intro i
          simp [Pi.single_apply]
          split <;> simp
        · simp [Pi.single_apply]
      · change b + A.mulVec (Pi.single j 1) = p (some j)
        ext i
        simp [Matrix.mulVec, dotProduct, Pi.single_apply, A]

end CubeEfficiency

