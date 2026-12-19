import Cube.Cone
open MeasureTheory Set Real Matrix
open scoped Classical
namespace CubeEfficiency.Cone
noncomputable section
variable {n : ℕ}
theorem mat_weights (v : Fin (n+1) → Fin n → ℝ) (p w : Fin (n+1) → ℝ)
    (hw : ∑ i, w i = 1) :
    ((unweightedCentered p v)ᵀ).mulVec w = pack 1 (centroid w v - centroid p v) := by
  ext j
  cases j using Fin.cases
  · simp [Matrix.mulVec, dotProduct, unweightedCentered, pack, hw]
  · simp [Matrix.mulVec, dotProduct, unweightedCentered, pack, centroid, sub_mul, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hw, mul_comm]


theorem cell_det (v : Fin (n+1) → Fin n → ℝ) (p : Fin (n+1) → ℝ)
    (hs : ∑ i, p i = 1) (B : Set (Fin n → ℝ)) (hB : B ⊆ Sampling.cell v)
    (hb : volume B ≠ 0) : ((unweightedCentered p v)ᵀ).det ≠ 0 := by
  let A := (unweightedCentered p v)ᵀ
  let R := LinearMap.range (toLin' A)
  let f : (Fin n → ℝ) →ₗ[ℝ] (Fin (n+1) → ℝ) :=
    { toFun := pack 0
      map_add' := by intro x y; ext i; cases i using Fin.cases <;> simp [pack]
      map_smul' := by intro a x; ext i; cases i using Fin.cases <;> simp [pack] }
  have h1 : pack 1 (0 : Fin n → ℝ) ∈ R := by
    refine ⟨p, ?_⟩
    simpa [A] using mat_weights v p p hs
  have htop : R.comap f = ⊤ := by
    by_contra hn
    have hsub : B ⊆ (fun x => x + -centroid p v) ⁻¹' (↑(R.comap f) : Set _) := by
      intro x hx
      obtain ⟨w,_,hw,he⟩ := Sampling.cell_weights v x (hB hx)
      have h2 : pack 1 (x - centroid p v) ∈ R := by
        refine ⟨w, ?_⟩
        rw [show x = centroid w v from funext he]
        exact mat_weights v p w hw
      change pack 0 (x + -centroid p v) ∈ R
      convert R.sub_mem h2 h1 using 1
      ext i
      cases i using Fin.cases <;> simp [pack,sub_eq_add_neg]
    exact hb (measure_mono_null hsub (by
      rw [measure_preimage_add_right, Measure.addHaar_submodule volume _ hn]))
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit]
  intro z
  have hz : pack 0 (Fin.tail z) ∈ R :=
    (show Fin.tail z ∈ R.comap f by rw [htop]; trivial)
  change z ∈ R
  convert R.add_mem (R.smul_mem (z 0) h1) hz using 1
  ext j
  cases j using Fin.cases <;> simp [pack]
  rfl

theorem cell_integral (v : Fin (n+1) → Fin n → ℝ) (p : Fin (n+1) → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (B : Set (Fin n → ℝ)) (hB : B ⊆ Sampling.cell v)
    (hc : MeasurableSet B) (hb : volume B ≠ 0)
    (he : (⨍ x in B, x ∂volume) = centroid p v) :
    volume.real B * n.factorial ≤ |(unweightedCentered p v).det| *
      ∏ i, ((n : ℝ) + 1) * p i := by
  let A := (unweightedCentered p v)ᵀ
  let m := (n : ℝ) + 1
  have hm : 0 < m := by unfold m; positivity
  have ha : A.det ≠ 0 := cell_det v p hs B hB hb
  have hw (w : Fin (n+1) → ℝ) (hsw : ∑ i, w i = 1) (r : ℝ) :
      (A⁻¹).mulVec (pack r (r • (centroid w v - centroid p v))) = r • w := by
    have heq : pack r (r • (centroid w v - centroid p v)) = A.mulVec (r • w) := by
      rw [mulVec_smul, show A.mulVec w = _ from mat_weights v p w hsw]
      ext j
      cases j using Fin.cases <;> simp [pack]
    rw [heq, mulVec_mulVec, nonsing_inv_mul A (isUnit_iff_ne_zero.mpr ha), one_mulVec]
  let g := fun t : ℝ => |A.det| * ∏ i, (m * p i + t)
  have hcont : Continuous g := by unfold g; fun_prop
  have hlim : volume.real B * n.factorial ≤ g 0 := by
    apply ge_of_tendsto (hcont.continuousWithinAt (s := Ioi 0) (x := 0))
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    refine cone_estimate B hc (finite_range v).isCompact_convexHull hB hb _ he A ha (fun i => m * p i + t)
      (fun i => add_pos_of_nonneg_of_pos (mul_nonneg hm.le (hp i)) ht') ?_ ?_
    · intro r hr
      have hz := hw p hs r
      rw [sub_self, smul_zero] at hz
      rw [hz]
      have hh : ∑ _ : Fin (n+1), -(r / m) = -r := by
        simp [m]
        field_simp
      rw [← hh]
      apply Finset.sum_le_sum
      intro i _
      rw [Pi.smul_apply, smul_eq_mul, neg_mul, neg_le_neg_iff]
      have hd := add_pos_of_nonneg_of_pos (mul_nonneg hm.le (hp i)) ht'
      field_simp
      apply (div_le_div_iff₀ hd hm).mpr
      nlinarith
    · intro r hr x hx i
      obtain ⟨w,hp',h1,hx'⟩ := Sampling.cell_weights v x (hB hx)
      rw [show x = centroid w v from funext hx', hw w h1, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg hr.le (hp' i)
  simpa [g, A, m] using hlim

theorem centroid_measurable (v : Fin (n+1) → Fin n → ℝ)
    (hv : ∀ i, v i ∈ Icc (0 : Fin n → ℝ) 1)
    (B : Set (Fin n → ℝ)) (hB : B ⊆ Sampling.cell v)
    (hc : MeasurableSet B) (hb : volume B ≠ 0) :
    volume.real B ≤ √(((n : ℝ) + 1) ^ (n+1)) / n.factorial *
      ∏ j, √((⨍ x in B, x ∂volume) j * (1 - (⨍ x in B, x ∂volume) j)) := by
  have hcomp : IsCompact (Sampling.cell v) := (finite_range v).isCompact_convexHull
  have hm : (⨍ x in B, x ∂volume) ∈ Sampling.cell v :=
    (convex_convexHull ℝ _).set_average_mem hcomp.isClosed hb (lt_of_le_of_lt (measure_mono hB) hcomp.measure_lt_top).ne
      ((ae_restrict_mem hc).mono fun _ hx => hB hx)
      ((continuous_id.continuousOn.integrableOn_compact hcomp).mono_set hB)
  obtain ⟨p,hp,hs,hc'⟩ := Sampling.cell_weights v _ hm
  have he : (⨍ x in B, x ∂volume) = centroid p v := funext hc'
  have hi := cell_integral v p hp hs B hB hc hb he
  rw [he]
  have hfac : 0 < (n.factorial : ℝ) := by positivity
  apply centroid_volume_le p v hp hs (fun i j => ⟨(hv i).1 j,(hv i).2 j⟩)
    _ (|(unweightedCentered p v).det| / n.factorial)
  · rw [mul_div_cancel₀ _ hfac.ne']
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hfac).mpr hi

theorem finite_cover {k : ℕ} (hk : 0 < k) {ι : Type} [Fintype ι]
    (v : ι → Fin (n+1) → Fin n → ℝ)
    (hv : ∀ i j, v i j ∈ Icc (0 : Fin n → ℝ) 1)
    (hc : ∀ z ∈ Icc (0 : Fin n → ℝ) 1, ∃ i, z ∈ Sampling.cell (v i)) :
    (π - 4 * arcsin (1 / √((k : ℝ) + 2))) ^ n /
      (√(((n : ℝ) + 1) ^ (n+1)) / n.factorial * ((n+k).choose k : ℝ) *
      (1 + n * ((k : ℝ) + 2) / 2)) ≤ (Fintype.card ι : ℝ) :=
  Sampling.finite_cover_of_centroid hk v hv hc (by positivity)
    (fun i B hB hcomp => centroid_measurable (v i) (hv i) B hB hcomp.measurableSet)

end
end CubeEfficiency.Cone
