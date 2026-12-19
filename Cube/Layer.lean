import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Integral.Pi
import Cube.Family
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals
open MeasureTheory Set Real
open scoped Classical
namespace CubeEfficiency.Sampling
noncomputable section
variable {n : ℕ}
theorem layer_bound (S : Set (Fin n → ℝ)) (hc : IsCompact S)
    (L : (Fin n → ℝ) → ℝ) (hl : Continuous L)
    {a b M : ℝ} (hab : a ≤ b) (hr : ∀ x ∈ S, L x ∈ Icc a b)
    (tail : ∀ r : ℝ, volume.real (S ∩ {x | r ≤ L x}) * exp r ≤ M) :
    (∫ x in S, exp (L x)) ≤ M * (1 + b - a) := by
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
  have eb (r : ℝ) : (∫ x, f x r ∂μ) ≤ M := by
    have e : (fun x => f x r) = {x | r ≤ L x}.indicator (fun _ => exp r) := by
      ext; simp [indicator, f]
    have hm := measurableSet_le (measurable_const (a := r)) hl.measurable
    rw [e, integral_indicator hm, setIntegral_const, smul_eq_mul]
    unfold μ
    rw [measureReal_restrict_apply hm, inter_comm]
    exact tail r
  have h := integral_mono hi.integral_prod_right (integrable_const (μ := ν) M) eb
  change (∫ r, ∫ x, f x r ∂μ ∂ν) ≤ _ at h
  rw [← integral_integral_swap hi] at h
  have ea := tail a
  rw [inter_eq_self_of_subset_left (show S ⊆ {x | a ≤ L x} from fun x hx => (hr x hx).1)] at ea
  have hj : Integrable (fun x => exp (L x)) μ :=
    (continuous_exp.comp hl).continuousOn.integrableOn_compact hc
  rw [integral_congr_ae (show (fun x => ∫ r, f x r ∂ν) =ᵐ[μ] fun x => exp (L x) - exp a from
    (ae_restrict_mem hc.measurableSet).mono eq), integral_sub hj (integrable_const _)] at h
  unfold μ ν at h
  rw [setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr hab)] at h
  linarith

theorem plane_continuous (y : Fin n → ℝ) : Continuous (plane y) := by
  unfold plane tangent halfTerm
  apply continuous_finset_sum
  intro j _
  fun_prop

theorem plane_mass {k : ℕ} (x : Fin n → Fin (n+1) → ℝ)
    (hx : ∀ j v, x j v ∈ Icc (0 : ℝ) 1) {y} (hy : y ∈ family k x)
    (S : Set (Fin n → ℝ)) (hc : IsCompact S) (hn : S.Nonempty)
    (hs : S ⊆ Icc 0 1) {M : ℝ} (hm : 0 ≤ M)
    (tail : ∀ r : ℝ, volume.real (S ∩ {z | r ≤ plane y z}) * exp r ≤ M) :
    (∫ z in S, exp (plane y z)) ≤ M * (1 + n * ((k : ℝ) + 2) / 2) := by
  obtain ⟨u, hu, hmin⟩ := hc.exists_isMinOn hn (plane_continuous y).continuousOn
  obtain ⟨v, hv, hmax⟩ := hc.exists_isMaxOn hn (plane_continuous y).continuousOn
  refine (layer_bound S hc _ (plane_continuous y) (hmin hv)
    (fun z hz => ⟨hmin hz, hmax hz⟩) tail).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith [plane_diff x hx hy (hs hv) (hs hu)]) hm

def density (k : ℕ) (z : Fin n → ℝ) := ∏ j, weight k (z j)

theorem density_continuous {k : ℕ} (hk : 0 < k) :
    ContinuousOn (density (n := n) k) (Icc 0 1) := by
  apply continuousOn_finset_prod
  intro j _
  unfold weight
  refine continuousOn_const.div (by fun_prop) ?_
  intro z hz
  have h1 : 0 ≤ z j := hz.1 j
  have h2 : 0 ≤ 1 - z j := sub_nonneg.mpr (hz.2 j)
  positivity

theorem density_mass {k : ℕ} (hk : 0 < k) (x : Fin n → Fin (n+1) → ℝ)
    (hx : ∀ j v, x j v ∈ Icc (0 : ℝ) 1)
    (S : Set (Fin n → ℝ)) (hc : IsCompact S) (hn : S.Nonempty)
    (hs : S ⊆ Icc 0 1)
    (hb : ∀ z ∈ S, ∃ p : Fin (n+1) → ℝ, (∀ v, 0 ≤ p v) ∧
      ∑ v, p v = 1 ∧ ∀ j, z j = ∑ v, p v * x j v)
    {M : ℝ} (hm : 0 ≤ M)
    (tail : ∀ y ∈ family k x, ∀ r : ℝ, volume.real (S ∩ {z | r ≤ plane y z}) * exp r ≤ M) :
    (∫ z in S, density k z) ≤ ((n+k).choose k : ℝ) * (M * (1 + n * ((k : ℝ) + 2) / 2)) := by
  have hi (y : Fin n → ℝ) (_ : y ∈ family k x) :
      IntegrableOn (fun z => exp (plane y z)) S :=
    (continuous_exp.comp (plane_continuous y)).continuousOn.integrableOn_compact hc
  refine (setIntegral_mono_on ((density_continuous hk).mono hs |>.integrableOn_compact hc)
    (integrable_finset_sum _ hi) hc.measurableSet ?_).trans ?_
  · intro z hz
    obtain ⟨p,hp,h1,he⟩ := hb z hz
    exact density_domination hk p x hp h1 hx z he
  rw [integral_finset_sum _ hi]
  refine (Finset.sum_le_sum fun y hy => plane_mass x hx hy S hc hn hs hm (tail y hy)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (family_card x)) (by positivity)

theorem cube_mass (n k : ℕ) :
    (∫ z in Icc (0 : Fin n → ℝ) 1, density k z) =
      (∫ s in Icc (0 : ℝ) 1, weight k s) ^ n := by
  rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
  have he : (Icc (0 : Fin n → ℝ) 1).indicator (density k) =
      fun z => ∏ j, (Icc (0 : ℝ) 1).indicator (weight k) (z j) := by
    ext z
    by_cases h : z ∈ Icc (0 : Fin n → ℝ) 1
    · rw [indicator_of_mem h]
      exact Finset.prod_congr rfl fun j _ =>
        (indicator_of_mem (show z j ∈ Icc (0 : ℝ) 1 from ⟨h.1 j,h.2 j⟩) _).symm
    · rw [indicator_of_not_mem h]
      have hn : ¬ ∀ j, z j ∈ Icc (0 : ℝ) 1 :=
        fun hh => h ⟨fun j => (hh j).1,fun j => (hh j).2⟩
      push_neg at hn
      obtain ⟨j,hj⟩ := hn
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (indicator_of_not_mem hj _)).symm
  rw [he, integral_fintype_prod_eq_pow, Fintype.card_fin]

theorem cover_mass {k : ℕ} (hk : 0 < k) {ι : Type} [Fintype ι]
    (S : ι → Set (Fin n → ℝ)) (hc : ∀ i, IsCompact (S i))
    (hs : ∀ i, S i ⊆ Icc 0 1) (hcover : ∀ z ∈ Icc (0 : Fin n → ℝ) 1, ∃ i, z ∈ S i)
    {B : ℝ} (hB : ∀ i, (∫ z in S i, density k z) ≤ B) :
    (∫ s in Icc (0 : ℝ) 1, weight k s) ^ n ≤ (Fintype.card ι : ℝ) * B := by
  let Q := Icc (0 : Fin n → ℝ) 1
  let f := fun i => (S i).indicator (density k)
  have hd : IntegrableOn (density k) Q :=
    (density_continuous hk).integrableOn_compact isCompact_Icc
  have hi (i) (_ : i ∈ Finset.univ) : IntegrableOn (f i) Q :=
    Integrable.indicator hd (hc i).measurableSet
  rw [← cube_mass]
  refine (setIntegral_mono_on hd (integrable_finset_sum _ hi) measurableSet_Icc ?_).trans ?_
  · intro z hz
    obtain ⟨i,hi'⟩ := hcover z hz
    have hp : 0 ≤ density k z := Finset.prod_nonneg fun j _ =>
      div_nonneg zero_le_one (sqrt_nonneg _)
    have hf : f i z = density k z := indicator_of_mem hi' _
    exact hf.ge.trans (Finset.single_le_sum (f := fun j => f j z)
      (fun j _ => by by_cases h : z ∈ S j <;> simp [f,h,hp]) (Finset.mem_univ i))
  rw [integral_finset_sum _ hi, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i _
  unfold f
  rw [integral_indicator (hc i).measurableSet, Measure.restrict_restrict (hc i).measurableSet,
    inter_eq_self_of_subset_left (hs i)]
  exact hB i

def cell (v : Fin (n+1) → Fin n → ℝ) := convexHull ℝ (range v)

theorem cell_weights (v : Fin (n+1) → Fin n → ℝ) :
    ∀ z ∈ cell v, ∃ p : Fin (n+1) → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      ∀ j, z j = ∑ i, p i * v i j := by
  let A := {z : Fin n → ℝ | ∃ p : Fin (n+1) → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      ∀ j, z j = ∑ i, p i * v i j}
  have ha : Convex ℝ A := by
    rintro z ⟨p,hp,sp,ep⟩ w ⟨q,hq,sq,eq⟩ a b ha hb hab
    refine ⟨fun i => a * p i + b * q i, fun i =>
      add_nonneg (mul_nonneg ha (hp i)) (mul_nonneg hb (hq i)), ?_, ?_⟩
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sp, sq, mul_one, mul_one, hab]
    intro j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ep, eq, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  have hv : range v ⊆ A := by
    rintro _ ⟨i,rfl⟩
    exact ⟨fun l => if l = i then 1 else 0, fun l => by by_cases h : l = i <;> simp [h],
      by simp, fun j => by simp⟩
  exact fun _ hz => convexHull_min hv ha hz

theorem cover_estimate {k : ℕ} (hk : 0 < k) {ι : Type} [Fintype ι]
    (v : ι → Fin (n+1) → Fin n → ℝ)
    (hv : ∀ i j, v i j ∈ Icc (0 : Fin n → ℝ) 1)
    (hc : ∀ z ∈ Icc (0 : Fin n → ℝ) 1, ∃ i, z ∈ cell (v i))
    {M : ℝ} (hm : 0 ≤ M)
    (tail : ∀ i, ∀ y ∈ family k (fun j l => v i l j), ∀ r : ℝ,
      volume.real (cell (v i) ∩ {z | r ≤ plane y z}) * exp r ≤ M) :
    (∫ s in Icc (0 : ℝ) 1, weight k s) ^ n ≤ (Fintype.card ι : ℝ) *
      (((n+k).choose k : ℝ) * (M * (1 + n * ((k : ℝ) + 2) / 2))) := by
  have hcomp (i) : IsCompact (cell (v i)) := (finite_range (v i)).isCompact_convexHull
  have hsub (i) : cell (v i) ⊆ Icc 0 1 :=
    convexHull_min (range_subset_iff.mpr (hv i)) (convex_Icc _ _)
  refine cover_mass hk (fun i => cell (v i)) hcomp hsub hc ?_
  intro i
  exact density_mass hk (fun j l => v i l j)
    (fun j l => ⟨(hv i l).1 j, (hv i l).2 j⟩) _ (hcomp i)
    ⟨v i 0, subset_convexHull ℝ _ (mem_range_self _)⟩ (hsub i)
    (cell_weights _) hm (tail i)

end
end CubeEfficiency.Sampling
