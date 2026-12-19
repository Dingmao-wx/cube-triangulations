import Cube.CoverRate
import Cube.Order
open Real Filter Topology Set
open scoped Classical
namespace CubeEfficiency.Rate
noncomputable section
def covers (n : ℕ) (dissect : Bool) : Set ℕ :=
  {m | ∃ v : Fin m → Fin (n+1) → Fin n → ℝ,
    (∀ i, AffineIndependent ℝ (v i)) ∧
    (∀ i j, v i j ∈ Icc (0 : Fin n → ℝ) 1) ∧
    (∀ z ∈ Icc (0 : Fin n → ℝ) 1, ∃ i, z ∈ Sampling.cell (v i)) ∧
    (dissect = true → ∀ i j, i ≠ j →
      Disjoint (interior (Sampling.cell (v i))) (interior (Sampling.cell (v j))))}

def coverMin (n : ℕ) := sInf (covers n false)
def dissectionMin (n : ℕ) := sInf (covers n true)

theorem corners_dissection (n : ℕ) : minimum n ∈ covers n true := by
  obtain ⟨C,ht,hC⟩ := minimum_attained n
  let e : Fin (minimum n) ≃ C := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hC])
  let f (i : Fin (minimum n)) : Fin (n+1) ≃ (e i).val :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, (ht.1 _ (e i).property).2])
  let v := fun i j => point ((f i) j).val
  have he (i) : Sampling.cell (v i) = hull (e i).val := by
    unfold Sampling.cell hull
    congr 1
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨_,((f i) j).property,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨(f i).symm ⟨a,ha⟩,by simp [v]⟩
  refine ⟨v, fun i => (ht.1 _ (e i).property).1.comp_embedding (f i).toEmbedding, ?_, ?_, ?_⟩
  · intro i j
    apply hull_subset_cube (e i).val
    rw [← he]
    exact subset_convexHull ℝ _ (mem_range_self j)
  · intro z hz
    obtain ⟨S,hS,hz'⟩ := ht.2.2 z hz
    exact ⟨e.symm ⟨S,hS⟩, by simpa [he] using hz'⟩
  · intro _ i j hij
    rw [he,he]
    exact interiors_disjoint ht (e i).property (e j).property
      (fun h => hij (e.injective (Subtype.ext h)))

theorem dissection_attained (n : ℕ) : dissectionMin n ∈ covers n true :=
  Nat.sInf_mem ⟨_,corners_dissection n⟩

theorem dissection_cover (n : ℕ) : dissectionMin n ∈ covers n false := by
  obtain ⟨v,ha,hb,hc,_⟩ := dissection_attained n
  exact ⟨v,ha,hb,hc,by simp⟩

theorem cover_attained (n : ℕ) : coverMin n ∈ covers n false :=
  Nat.sInf_mem ⟨_,dissection_cover n⟩

theorem sandwich (n : ℕ) :
    0 < coverMin n ∧ coverMin n ≤ dissectionMin n ∧ dissectionMin n ≤ minimum n := by
  refine ⟨?_, Nat.sInf_le (dissection_cover n), Nat.sInf_le (corners_dissection n)⟩
  obtain ⟨v,_,_,hc,_⟩ := cover_attained n
  obtain ⟨i,_⟩ := hc 0 ⟨le_rfl,fun _ => zero_le_one⟩
  exact Nat.zero_lt_of_lt i.isLt

theorem minimum_rate : ∀ᶠ n : ℕ in atTop,
    (n : ℝ)/2 * log n + n * log (π / exp 1) - 13 * loss n ≤ log (coverMin n) := by
  filter_upwards [cover_rate] with n h
  obtain ⟨v,_,hv,hc,_⟩ := cover_attained n
  simpa using h v hv hc

theorem factorial_upper : ∀ᶠ n : ℕ in atTop,
    (n.factorial : ℝ) / (n + 1) ≤ ((n : ℝ) / exp 1)^n := by
  have h := Stirling.tendsto_stirlingSeq_sqrt_pi.eventually
    (gt_mem_nhds (show √π < 2 * √π by linarith [sqrt_pos.mpr pi_pos]))
  filter_upwards [h, tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (8*π)),
    eventually_gt_atTop 0] with n hh hn hn'
  change 8 * π ≤ (n : ℝ) at hn
  have hp : 0 < (n : ℝ) := by positivity
  unfold Stirling.stirlingSeq at hh
  have hb : 2 * √π * √(2 * (n : ℝ)) ≤ n := by
    apply le_of_sq_le_sq _ hp.le
    rw [mul_pow, mul_pow, sq_sqrt pi_pos.le, sq_sqrt (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hn hp.le]
  rw [div_le_iff₀ (by positivity)]
  refine ((div_lt_iff₀ (by positivity)).mp hh).le.trans ?_
  rw [← mul_assoc, mul_comm _ (((n : ℝ) / exp 1)^n)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

def normalized (A : ℕ → ℕ) (n : ℕ) := (A n : ℝ) ^ (1 / (n : ℝ)) / √(n : ℝ)

theorem upper_root (A : ℕ → ℕ) (hA : ∀ n, A n ≤ minimum n) :
    ∀ᶠ n in atTop, normalized A n ≤ π / √(exp 1) := by
  filter_upwards [factorial_upper, eventually_gt_atTop 0] with n hf hn
  have h : (A n : ℝ) ≤ (π * √((n : ℝ) / exp 1)) ^ n := by
    refine (Nat.cast_le.mpr (hA n)).trans ((minimum_le n).trans ?_)
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg pi_pos.le n)
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [pow_right_comm, sq_sqrt (by positivity)]
    exact hf
  have hr := Real.rpow_le_rpow (Nat.cast_nonneg _) h
    (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
  rw [one_div, pow_rpow_inv_natCast (by positivity) hn.ne', sqrt_div (by positivity)] at hr
  unfold normalized
  rw [one_div, div_le_iff₀ (by positivity)]
  exact hr.trans_eq (by ring)


theorem lower_root (A : ℕ → ℕ) (hA : ∀ n, coverMin n ≤ A n) :
    ∀ᶠ n in atTop, exp (log (π / exp 1) - 13 / scale n) ≤ normalized A n := by
  filter_upwards [minimum_rate, scale_top.eventually (eventually_gt_atTop 0),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop 1)] with n h ht hn
  change 1 < (n : ℝ) at hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hp : 0 < (coverMin n : ℝ) := Nat.cast_pos.mpr (sandwich n).1
  have ha : (coverMin n : ℝ) ≤ A n := Nat.cast_le.mpr (hA n)
  have hb := h.trans (log_le_log hp ha)
  have he := (scale_eq hn0 (log_pos hn)).2
  have hx : 13 / scale n * n = 13 * loss n := by
    rw [div_mul_eq_mul_div, div_eq_iff ht.ne']; nlinarith
  unfold normalized
  have hap := hp.trans_le ha
  rw [← Real.log_le_log_iff (exp_pos _) (by positivity), log_exp,
    log_div (by positivity) (sqrt_pos.mpr hn0).ne', log_rpow hap, log_sqrt hn0.le, one_div,
    inv_mul_eq_div, le_sub_iff_add_le, le_div_iff₀ hn0]
  linarith

def rootBounds (A : ℕ → ℕ) :=
    π / exp 1 ≤ liminf (normalized A) atTop ∧
    liminf (normalized A) atTop ≤ limsup (normalized A) atTop ∧
    limsup (normalized A) atTop ≤ π / √(exp 1)

theorem root_bounds (A : ℕ → ℕ) (hl : ∀ n, coverMin n ≤ A n)
    (hu : ∀ n, A n ≤ minimum n) : rootBounds A := by
  have hb := isBoundedUnder_of_eventually_le (upper_root A hu)
  have hp : ∀ᶠ n in atTop, 0 ≤ normalized A n :=
    Eventually.of_forall fun n => by unfold normalized; positivity
  have hd := isBoundedUnder_of_eventually_ge hp
  refine ⟨?_, liminf_le_limsup hb hd, limsup_le_of_le hd.isCoboundedUnder_le (upper_root A hu)⟩
  have ht : Tendsto (fun n => exp (log (π / exp 1) - 13 / scale n)) atTop (𝓝 (π / exp 1)) := by
    simpa [exp_log (by positivity : 0 < π / exp 1)] using
      ((tendsto_const_nhds (x := log (π / exp 1))).sub
        (tendsto_const_nhds.div_atTop (a := (13 : ℝ)) scale_top)).rexp
  apply le_of_forall_lt
  intro a ha
  obtain ⟨b,hab,hbπ⟩ := exists_between ha
  apply lt_of_lt_of_le hab
  apply le_liminf_of_le hb.isCoboundedUnder_ge
  filter_upwards [ht.eventually (lt_mem_nhds hbπ), lower_root A hl] with n h1 h2
  exact (le_of_lt h1).trans h2

theorem three_bounds : rootBounds coverMin ∧ rootBounds dissectionMin ∧ rootBounds minimum := by
  have h (n) := (sandwich n).2
  have hct (n) := (h n).1.trans (h n).2
  exact ⟨root_bounds _ (fun _ => le_rfl) hct,
    root_bounds _ (fun n => (h n).1) (fun n => (h n).2),root_bounds _ hct (fun _ => le_rfl)⟩

theorem log_order (A : ℕ → ℕ) (hl : ∀ n, coverMin n ≤ A n)
    (hu : ∀ n, A n ≤ minimum n) :
    (fun n : ℕ => log (A n) - (n : ℝ)/2 * log n) =O[atTop] (fun n : ℕ => (n : ℝ)) := by
  let a := log (π / exp 1)
  let b := log (π / √(exp 1))
  apply Asymptotics.IsBigO.of_bound (|a| + |b| + 13)
  filter_upwards [upper_root A hu, minimum_rate, scale_top.eventually (eventually_ge_atTop 1),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop 1)] with n h hmin ht hn
  change 1 < (n : ℝ) at hn
  have hp : 0 < (n : ℝ) := by linarith
  have h0 : 0 < (coverMin n : ℝ) := Nat.cast_pos.mpr (sandwich n).1
  have ha : (coverMin n : ℝ) ≤ A n := Nat.cast_le.mpr (hl n)
  have hA := h0.trans_le ha
  have hm := hmin.trans (log_le_log h0 ha)
  have he := (scale_eq hp (log_pos hn)).2
  have he' : loss n ≤ n := by
    have hpos : 0 ≤ loss n := by unfold loss; have := log_pos hn; positivity
    exact (le_mul_of_one_le_left hpos ht).trans_eq he
  unfold normalized at h
  have hb := log_le_log (by positivity) h
  rw [log_div (by positivity) (sqrt_pos.mpr hp).ne', log_rpow hA, log_sqrt hp.le,
    one_div, inv_mul_eq_div, sub_le_iff_le_add, div_le_iff₀ hp] at hb
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp, abs_le]
  dsimp [a,b] at *
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right (neg_le_abs a) hp.le,
    mul_le_mul_of_nonneg_right (le_abs_self b) hp.le,
    mul_nonneg (abs_nonneg a) hp.le, mul_nonneg (abs_nonneg b) hp.le]

theorem three_log_orders : ∀ A ∈ ({coverMin, dissectionMin, minimum} : Set (ℕ → ℕ)),
    (fun n : ℕ => log (A n) - (n : ℝ)/2 * log n) =O[atTop] (fun n : ℕ => (n : ℝ)) := by
  intro A h
  have ht (n) := (sandwich n).2.1.trans (sandwich n).2.2
  simp only [mem_insert_iff, mem_singleton_iff] at h
  rcases h with rfl | rfl | rfl
  · exact log_order _ (fun _ => le_rfl) ht
  · exact log_order _ (fun n => (sandwich n).2.1) (fun n => (sandwich n).2.2)
  · exact log_order _ ht (fun _ => le_rfl)

def scaled (n : ℕ) := √(n : ℝ) * ((minimum n : ℝ) / n.factorial) ^ (1 / (n : ℝ))

theorem scaled_lower : ∀ᶠ n in atTop, exp (log π - 15 / scale n) ≤ scaled n := by
  filter_upwards [minimum_rate, factorial_upper, scale_top.eventually (eventually_ge_atTop 1),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop 2)] with n h hf ht hn
  change 2 ≤ (n : ℝ) at hn
  have hp : 0 < (n : ℝ) := by linarith
  have h0 : 0 < (coverMin n : ℝ) := Nat.cast_pos.mpr (sandwich n).1
  have ha : (coverMin n : ℝ) ≤ minimum n :=
    Nat.cast_le.mpr ((sandwich n).2.1.trans (sandwich n).2.2)
  have hm := h.trans (log_le_log h0 ha)
  rw [log_div pi_pos.ne' (exp_pos _).ne', log_exp] at hm
  have hA := h0.trans_le ha
  have hlog := log_pos (show 1 < (n : ℝ) by linarith)
  obtain ⟨hs,he⟩ := scale_eq hp hlog
  have hll : log n ≤ loss n := by
    nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (scale n)^2 by nlinarith) hlog.le]
  have hpoly := log_le_log (by positivity : 0 < (n : ℝ)+1)
    (show (n : ℝ)+1 ≤ (n : ℝ)^2 by nlinarith)
  rw [log_pow] at hpoly
  push_cast at hpoly
  have hfl := log_le_log (by positivity) hf
  rw [log_div (by positivity) (by positivity), log_pow, log_div hp.ne' (exp_pos _).ne', log_exp] at hfl
  have hx : 15 / scale n * n = 15 * loss n := by
    rw [div_mul_eq_mul_div, div_eq_iff (by linarith : scale n ≠ 0)]; nlinarith
  unfold scaled
  rw [← Real.log_le_log_iff (exp_pos _) (by positivity), log_exp,
    log_mul (by positivity) (by positivity), log_sqrt hp.le, log_rpow (by positivity),
    log_div hA.ne' (by positivity), one_div, inv_mul_eq_div, ← sub_le_iff_le_add',
    le_div_iff₀ hp]
  linarith only [hm,hll,hpoly,hfl,hx]

theorem sharp_efficiency : π ≤ liminf scaled atTop ∧
    liminf scaled atTop ≤ limsup scaled atTop ∧ limsup scaled atTop ≤ π * √(exp 1) := by
  have hb := isBoundedUnder_of_eventually_le (u := scaled)
    (efficiency_order.mono fun _ h => h.2)
  have hd := isBoundedUnder_of_eventually_ge (u := scaled)
    (efficiency_order.mono fun _ h => h.1)
  refine ⟨?_,liminf_le_limsup hb hd,efficiency_rate⟩
  have ht : Tendsto (fun n => exp (log π - 15 / scale n)) atTop (𝓝 π) := by
    simpa [exp_log pi_pos] using ((tendsto_const_nhds (x := log π)).sub
      (tendsto_const_nhds.div_atTop (a := (15 : ℝ)) scale_top)).rexp
  apply le_of_forall_lt
  intro a ha
  obtain ⟨b,hab,hbπ⟩ := exists_between ha
  apply lt_of_lt_of_le hab
  apply le_liminf_of_le hb.isCoboundedUnder_ge
  filter_upwards [ht.eventually (lt_mem_nhds hbπ), scaled_lower] with n h1 h2
  exact (le_of_lt h1).trans h2

end
end CubeEfficiency.Rate
