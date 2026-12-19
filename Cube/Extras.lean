import Cube.Scalar
import Cube.Exact
import Cube.Gap
import Cube.ConeCell
open MeasureTheory Set Real
open scoped Classical
namespace CubeEfficiency
noncomputable section
variable {n : ℕ}
theorem layer_identity (S : Set (Fin n → ℝ)) (hc : IsCompact S)
    (L : (Fin n → ℝ) → ℝ) (hl : Continuous L)
    {a b : ℝ} (_hab : a ≤ b) (hr : ∀ x ∈ S, L x ∈ Icc a b)
    : (∫ x in S, exp (L x)) = exp a * volume.real S +
      ∫ r in Ioc a b, exp r * volume.real (S ∩ {z | r ≤ L z}) := by
  let μ := (volume : Measure (Fin n → ℝ)).restrict S
  let ν := (volume : Measure ℝ).restrict (Ioc a b)
  haveI : IsFiniteMeasure μ := ⟨by simp [μ, hc.measure_lt_top]⟩
  haveI : IsFiniteMeasure ν := ⟨by simp [ν, measure_Ioc_lt_top]⟩
  let f := fun x r => if r ≤ L x then exp r else 0
  have hi : Integrable (Function.uncurry f) (μ.prod ν) := by
    have he : Integrable exp ν := continuous_exp.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have ht := (integrable_const (μ := μ) (1 : ℝ)).mul_prod he
    have hset : MeasurableSet {p : (Fin n → ℝ) × ℝ | p.2 ≤ L p.1} :=
      measurableSet_le measurable_snd (hl.measurable.comp measurable_fst)
    simpa [indicator, Function.uncurry, f] using ht.indicator hset
  have eq (x) (hx : x ∈ S) : (∫ r, f x r ∂ν) = exp (L x) - exp a := by
    have e : f x = (Iic (L x)).indicator exp := by ext; simp [indicator, f]
    rw [e, integral_indicator measurableSet_Iic]
    unfold ν
    rw [Measure.restrict_restrict measurableSet_Iic,
      show Iic (L x) ∩ Ioc a b = Ioc a (L x) by
        ext r
        exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.trans (hr x hx).2⟩⟩,
      ← intervalIntegral.integral_of_le (hr x hx).1, integral_exp]
  have eb (r : ℝ) : (∫ x, f x r ∂μ) = exp r * volume.real (S ∩ {z | r ≤ L z}) := by
    have e : (fun x => f x r) = {x | r ≤ L x}.indicator (fun _ => exp r) := by
      ext; simp [indicator, f]
    have hm := measurableSet_le (measurable_const (a := r)) hl.measurable
    rw [e, integral_indicator hm, setIntegral_const, smul_eq_mul]
    unfold μ
    rw [measureReal_restrict_apply hm, inter_comm, mul_comm]
  have h := integral_integral_swap hi
  simp_rw [eb] at h
  have hj : Integrable (fun x => exp (L x)) μ :=
    (continuous_exp.comp hl).continuousOn.integrableOn_compact hc
  rw [integral_congr_ae (show (fun x => ∫ r, f x r ∂ν) =ᵐ[μ] fun x => exp (L x) - exp a from
    (ae_restrict_mem hc.measurableSet).mono eq), integral_sub hj (integrable_const _)] at h
  unfold μ ν at h
  rw [setIntegral_const,smul_eq_mul] at h
  linarith

theorem expected_integral (n : ℕ) :
    (∫ h : Corner n → ℝ, (Nat.card (fullCells h) : ℝ) * ∏ x, CubeHeight.density (h x)) =
      1 / ((n : ℝ)+1) * ∫ a : Fin n → ℝ, meanAbs (logistic a) := by
  rw [expected_cells, slopeCount, ← integral_finset_sum _ (fun v _ => term_integrable v),
    div_eq_inv_mul, one_div]
  rfl

theorem corner_used {C : Set (Set (Corner n))} (ht : isTri C) (v : Corner n) :
    ∃ S ∈ C, v ∈ S := by
  have hp : point v ∈ Icc (0 : Fin n → ℝ) 1 := by
    constructor <;> intro i <;> simp [point] <;> split <;> simp
  obtain ⟨S,hs,hx⟩ := ht.2.2 _ hp
  refine ⟨S,hs,?_⟩
  by_contra hn
  let d := fun (x : Fin n → ℝ) (i : Fin n) => if v i then 1 - x i else x i
  let T := {x : Fin n → ℝ | 1 ≤ ∑ i, d x i}
  have hT : Convex ℝ T := by
    intro x h1 y h2 a b ha hb hab
    change 1 ≤ ∑ i, d x i at h1
    change 1 ≤ ∑ i, d y i at h2
    change 1 ≤ ∑ i, d (a • x + b • y) i
    have he (i) : d (a • x + b • y) i = a * d x i + b * d y i := by
      simp only [d, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split <;> linarith
    simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith
  have hsub : point '' S ⊆ T := by
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (show v ≠ w from fun e => hn (e.symm ▸ hw))
    have he : d (point w) i = 1 := by
      cases h : v i <;> cases g : w i <;> simp_all [d,point]
    exact he.ge.trans (Finset.single_le_sum (f := d (point w))
      (fun j _ => by cases h : v j <;> cases g : w j <;> simp [d,point,h,g]) (Finset.mem_univ i))
  have h : 1 ≤ ∑ i, d (point v) i := convexHull_min hsub hT hx
  have hz (i) : d (point v) i = 0 := by cases e : v i <;> simp [point,d,e]
  norm_num [hz] at h

theorem classical_volume (v : Fin (n+1) → Fin n → ℝ)
    (hv : ∀ i, v i ∈ Icc (0 : Fin n → ℝ) 1) :
    volume.real (Sampling.cell v) ≤ √(((n : ℝ)+1)^(n+1)) / (2^n * n.factorial) := by
  have hc : IsCompact (Sampling.cell v) := (finite_range v).isCompact_convexHull
  by_cases h : volume (Sampling.cell v) = 0
  · rw [Measure.real,h,ENNReal.toReal_zero]; positivity
  refine (Cone.centroid_measurable v hv _ (Subset.rfl) hc.measurableSet h).trans ?_
  have he (x : ℝ) : √(x*(1-x)) ≤ 1/2 :=
    sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sq_nonneg (x-1/2)]⟩
  refine (mul_le_mul_of_nonneg_left (Finset.prod_le_prod
    (fun _ _ => sqrt_nonneg _) (fun _ _ => he _)) (by positivity)).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow, one_pow]
  ring
theorem cover_formula {k : ℕ} (hk : 0 < k) :
    Rate.lower n k ≤ (Rate.coverMin n : ℝ) := by
  obtain ⟨v,_,hv,hc,_⟩ := Rate.cover_attained n
  simpa [Rate.lower,Rate.mass] using Cone.finite_cover hk v hv hc

theorem expected_integrable (n : ℕ) :
    Integrable (fun h : Corner n → ℝ => (Nat.card (fullCells h) : ℝ) *
      ∏ x, CubeHeight.density (h x)) := by
  by_contra hn
  have h := Profile.minimum_le_expectation n
  rw [← expected_cells, integral_undef hn] at h
  have hs := Rate.sandwich n
  exact not_le_of_gt (Nat.cast_pos.mpr (hs.1.trans_le (hs.2.1.trans hs.2.2)) : (0 : ℝ) < minimum n) h

theorem triangulation_ae (n : ℕ) :
    ∀ᵐ h ∂(volume.withDensity (fun h : Corner n → ℝ =>
      ENNReal.ofReal (∏ x, CubeHeight.density (h x)))), isTri (fullCells h) :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_isTri n)
end
end CubeEfficiency
