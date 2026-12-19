import Cube.Scalar
import Cube.Change
import Cube.Orthant
import Cube.Intercept
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
open MeasureTheory Set Real Matrix
open scoped Classical
namespace CubeEfficiency.Cone
noncomputable section
variable {n : ℕ}
def pack (r : ℝ) (x : Fin n → ℝ) : Fin (n+1) → ℝ := Fin.cons r x

theorem cone_lower (F : (Fin (n+1) → ℝ) → ℝ) (hf : Integrable F)
    (hp : ∀ z, 0 ≤ F z) (B : Set (Fin n → ℝ))
    (hl : ∀ r : ℝ, 0 < r → Integrable (fun x => F (pack r (r • x))) → volume.real B * exp (-r) ≤
      ∫ x : Fin n → ℝ, F (pack r (r • x))) :
    volume.real B * n.factorial ≤ ∫ z, F z := by
  let G := fun z : ℝ × (Fin n → ℝ) => F (pack z.1 z.2)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have he : MeasurePreserving e := volume_preserving_piFinSuccAbove _ _
  have heq : G ∘ e = F := by
    funext z
    change F (Fin.cons (z 0) (fun j => z ((0 : Fin (n+1)).succAbove j))) = _
    simp only [Fin.succAbove_zero]
    exact congrArg F (Fin.cons_self_tail z)
  have hg : Integrable G :=
    (he.integrable_comp_emb e.measurableEmbedding).mp (by rw [heq]; exact hf)
  have hi : (∫ z, F z) = ∫ r : ℝ, ∫ x : Fin n → ℝ, G (r,x) :=
    (congrArg (fun f : (Fin (n+1) → ℝ) → ℝ => ∫ z, f z) heq.symm).trans
      ((he.integral_comp' G).trans (integral_prod G hg))
  rw [hi, ← Real.Gamma_nat_eq_factorial, Gamma_eq_integral (by positivity), add_sub_cancel_right,
    ← integral_const_mul]
  simp_rw [Real.rpow_natCast]
  refine le_trans ?_ (setIntegral_le_integral (s := Ioi (0 : ℝ)) hg.integral_prod_left
    (Filter.Eventually.of_forall fun r => integral_nonneg (fun x => hp _)))
  apply integral_mono_of_nonneg
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have h : 0 < r := hr
    exact mul_nonneg measureReal_nonneg (by positivity)
  · exact hg.integral_prod_left.integrableOn
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hg.prod_right_ae] with r hr hgr
  have h : 0 < r := hr
  have hu := hl r h (by
    exact hgr.comp_smul h.ne')
  rw [Measure.integral_comp_smul_of_nonneg volume (fun x => F (pack r x)) r (hR := h.le),
    Module.finrank_pi, Fintype.card_fin, smul_eq_mul] at hu
  rw [← mul_assoc, mul_comm _ (r ^ n)]
  exact (le_inv_mul_iff₀ (by positivity : 0 < r ^ n)).mp hu

def kernel (d : Fin (n+1) → ℝ) (z : Fin (n+1) → ℝ) :=
  ∏ i, (Ici (0 : ℝ)).indicator (fun x => exp (-(d i)⁻¹ * x)) (z i)

theorem kernel_integral (d : Fin (n+1) → ℝ) (hd : ∀ i, 0 < d i) :
    (∫ z, kernel d z) = ∏ i, d i := by
  unfold kernel
  rw [integral_fintype_prod_eq_prod _ (fun i => (Ici (0 : ℝ)).indicator
    (fun x => exp (-(d i)⁻¹ * x)))]
  apply Finset.prod_congr rfl
  intro i _
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr (hd i)))]
  simp


theorem eval_int {m : ℕ} {B : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → Fin m → ℝ} (hf : IntegrableOn f B) (i : Fin m) :
    (∫ x in B, f x) i = ∫ x in B, f x i :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).integral_comp_comm hf).symm

theorem pack_cont (r : ℝ) (c : Fin n → ℝ) :
    Continuous (fun x => pack r (r • (x - c))) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases <;> simp [pack] <;> fun_prop

theorem pack_average (B : Set (Fin n → ℝ)) {K : Set (Fin n → ℝ)} (hc : IsCompact K) (hsub : B ⊆ K) (hb : volume B ≠ 0)
    (r : ℝ) (c : Fin n → ℝ) (hmean : (⨍ x in B, x ∂volume) = c) :
    (⨍ x in B, pack r (r • (x - c)) ∂volume) = pack r (0 : Fin n → ℝ) := by
  have hp : volume.real B ≠ 0 := (ENNReal.toReal_pos hb (lt_of_le_of_lt (measure_mono hsub) hc.measure_lt_top).ne).ne'
  have hi : IntegrableOn (fun x => pack r (r • (x - c))) B := by
    exact ((pack_cont r c).continuousOn.integrableOn_compact hc).mono_set hsub
  rw [setAverage_eq] at hmean ⊢
  have hx : IntegrableOn (fun x : Fin n → ℝ => x) B :=
    (continuous_id.continuousOn.integrableOn_compact hc).mono_set hsub
  ext i
  rw [Pi.smul_apply, eval_int hi]
  cases i using Fin.cases
  · simp [pack, hp]
  · rename_i j
    have he := congrFun hmean j
    rw [Pi.smul_apply, eval_int hx] at he
    simp only [pack, Fin.cons_succ, Pi.zero_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at *
    rw [integral_const_mul, integral_sub
      (((continuous_apply j).continuousOn.integrableOn_compact hc).mono_set hsub)
      (integrableOn_const.mpr (.inr (lt_of_le_of_lt (measure_mono hsub) hc.measure_lt_top))), setIntegral_const, smul_eq_mul]
    field_simp at he ⊢
    rw [he]
    ring


theorem slice_bound (B : Set (Fin n → ℝ)) (hmb : MeasurableSet B) {K : Set (Fin n → ℝ)} (hc : IsCompact K) (hsub : B ⊆ K) (hb : volume B ≠ 0)
    (c : Fin n → ℝ) (hmean : (⨍ x in B, x ∂volume) = c)
    (L : (Fin (n+1) → ℝ) →L[ℝ] ℝ)
    (F : (Fin (n+1) → ℝ) → ℝ) (hp : ∀ z, 0 ≤ F z)
    (r : ℝ) (hi : Integrable (fun x => F (pack r (r • x))))
    (hL : -r ≤ L (pack r 0))
    (he : ∀ x ∈ B, exp (L (pack r (r • (x - c)))) ≤ F (pack r (r • (x - c)))) :
    volume.real B * exp (-r) ≤ ∫ x : Fin n → ℝ, F (pack r (r • x)) := by
  let f := fun x => pack r (r • (x - c))
  have hfi : IntegrableOn f B := ((pack_cont r c).continuousOn.integrableOn_compact hc).mono_set hsub
  have hgi := ((continuous_exp.comp (L.continuous.comp (pack_cont r c))).continuousOn.integrableOn_compact
    (μ := volume) hc).mono_set hsub
  have hj := convexOn_exp.map_set_average_le continuous_exp.continuousOn isClosed_univ
    hb (lt_of_le_of_lt (measure_mono hsub) hc.measure_lt_top).ne (Filter.Eventually.of_forall fun _ => mem_univ _)
    (((L.continuous.comp (pack_cont r c)).continuousOn.integrableOn_compact hc).mono_set hsub) hgi
  have hmu : (⨍ x in B, L (f x) ∂volume) = L (pack r 0) := by
    rw [← pack_average B hc hsub hb r c hmean, setAverage_eq, setAverage_eq,
      L.integral_comp_comm hfi, map_smul]
  change exp (⨍ x in B, L (f x) ∂volume) ≤ ⨍ x in B, exp (L (f x)) ∂volume at hj
  rw [hmu, setAverage_eq, smul_eq_mul] at hj
  have hu := (le_inv_mul_iff₀ (ENNReal.toReal_pos hb (lt_of_le_of_lt (measure_mono hsub) hc.measure_lt_top).ne)).mp
    ((exp_le_exp.mpr hL).trans hj)
  rw [← integral_sub_right_eq_self (fun x => F (pack r (r • x))) c]
  have ht : Integrable (fun x => F (pack r (r • (x - c)))) := by
    simpa only [sub_eq_add_neg] using hi.comp_add_right (-c)
  exact hu.trans ((setIntegral_mono_on hgi ht.integrableOn hmb he).trans
    (setIntegral_le_integral ht (Filter.Eventually.of_forall fun _ => hp _)))

theorem cone_estimate (B : Set (Fin n → ℝ)) (hmb : MeasurableSet B) {K : Set (Fin n → ℝ)} (hc : IsCompact K) (hsub : B ⊆ K) (hb : volume B ≠ 0)
    (c : Fin n → ℝ) (hmean : (⨍ x in B, x ∂volume) = c)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (ha : A.det ≠ 0)
    (d : Fin (n+1) → ℝ) (hd : ∀ i, 0 < d i)
    (hl : ∀ r : ℝ, 0 < r → -r ≤ ∑ i, -(d i)⁻¹ * ((A⁻¹).mulVec (pack r 0)) i)
    (hs : ∀ r : ℝ, 0 < r → ∀ x ∈ B, ∀ i, 0 ≤ ((A⁻¹).mulVec (pack r (r • (x-c)))) i) :
    volume.real B * n.factorial ≤ |A.det| * ∏ i, d i := by
  let F := fun z => kernel d ((A⁻¹).mulVec z)
  have hint : (∫ z, F z) = |A.det| * ∏ i, d i := by
    rw [integral_mulVec A ha F, ← kernel_integral d hd]
    unfold F
    simp_rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha), one_mulVec]
  have hi : Integrable F := by
    by_contra hn
    rw [integral_undef hn] at hint
    exact (mul_pos (abs_pos.mpr ha) (Finset.prod_pos fun i _ => hd i)).ne hint
  have hp (z) : 0 ≤ F z :=
    Finset.prod_nonneg fun i _ => indicator_nonneg (fun _ _ => (exp_pos _).le) _
  let l : (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ :=
    (∑ i, (-(d i)⁻¹) • LinearMap.proj i).comp (toLin' A⁻¹)
  let L := l.toContinuousLinearMap
  have he (z) : L z = ∑ i, -(d i)⁻¹ * ((A⁻¹).mulVec z) i := by
    change l z = _
    simp [l, LinearMap.sum_apply]
  rw [← hint]
  apply cone_lower F hi hp B
  intro r hr hfi
  refine slice_bound B hmb hc hsub hb c hmean L F hp r hfi (by rw [he]; exact hl r hr) ?_
  intro x hx
  rw [he, Real.exp_sum]
  exact le_of_eq (Finset.prod_congr rfl fun i _ =>
    (indicator_of_mem (show ((A⁻¹).mulVec (pack r (r • (x-c)))) i ∈ Ici (0 : ℝ)
      from hs r hr x hx i) (fun t => exp (-(d i)⁻¹ * t))).symm)

end
end CubeEfficiency.Cone
