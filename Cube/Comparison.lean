import Cube.Midpoint
import Cube.Minima
open Real Filter Topology MeasureTheory Set Finset
open scoped Classical
namespace CubeEfficiency.Rate
open Profile
noncomputable section
lemma R_lower {n : ℕ} (hn : 0 < n) : mass n ≤ R n := by
  have hp : 0 < (n : ℝ) := by positivity
  have hi (i : ℕ) (h : i < n) :
      IntervalIntegrable (Sampling.weight n) volume (grid n i) (grid n (i+1)) := by
    obtain ⟨ha,hab,hb⟩ := grid_bounds h
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (weight_cont hn).mono (Icc_subset_Icc ha hb)
  have h := intervalIntegral.sum_integral_adjacent_intervals hi
  rw [show grid n 0 = 0 by simp [grid], show grid n n = 1 by simp [grid,hn.ne']] at h
  unfold mass R
  rw [← Sampling.scalar_mass hn, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, ← h]
  apply sum_le_sum
  intro i hii
  have hh := Finset.mem_range.mp hii
  obtain ⟨ha,hab,hb⟩ := grid_bounds hh
  have hpos : (i : ℝ) < n := by exact_mod_cast hh
  let b := (i+1 : ℝ) * (n-i)
  have hb0 : 0 < b := mul_pos (by positivity) (sub_pos.mpr hpos)
  refine (intervalIntegral.integral_mono_on hab (hi i hh)
    (intervalIntegrable_const (c := (n : ℝ) / √b)) ?_).trans ?_
  · intro x hx
    have h1 : ((i : ℝ)+1)/n ≤ x+1/n := by
      rw [add_div]; exact add_le_add hx.1 le_rfl
    have h2 : ((n : ℝ)-i)/n ≤ 1-x+1/n := by
      have hx' := hx.2
      unfold grid at hx'
      push_cast at hx'
      rw [add_div] at hx'
      rw [sub_div, div_self hp.ne']
      linarith
    have hm := mul_le_mul h1 h2 (div_nonneg (sub_nonneg.mpr hpos.le) hp.le) (le_trans (by positivity) h1)
    rw [div_mul_div_comm, ← sq] at hm
    have hs := sqrt_le_sqrt hm
    rw [sqrt_div hb0.le, sqrt_sq hp.le] at hs
    unfold Sampling.weight
    refine (one_div_le_one_div_of_le (by positivity) hs).trans_eq ?_
    rw [one_div, inv_div]
  rw [intervalIntegral.integral_const, smul_eq_mul]
  have he : grid n (i+1) - grid n i = 1/(n : ℝ) := by
    unfold grid; push_cast; field_simp
  rw [he, ← mul_div_assoc, one_div, inv_mul_cancel₀ hp.ne']
  unfold summand
  push_cast
  rw [show (n : ℝ)+1-(i+1) = n-i by ring]
  exact le_mul_of_one_le_left (by positivity) (le_sqrt_of_sq_le (by
    rw [one_pow, le_div_iff₀ hp]; linarith))

theorem R_tendsto : Tendsto R atTop (𝓝 π) := by
  have ht : Tendsto mass atTop (𝓝 π) := by
    have h : Tendsto (fun n : ℕ => (n : ℝ)+2) atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2)) tendsto_natCast_atTop_atTop
    have ht : Tendsto (fun n : ℕ => √((n : ℝ)+2)) atTop atTop := by
      apply tendsto_atTop.2
      intro b
      filter_upwards [h.eventually (eventually_ge_atTop (b^2))] with n hn
      exact le_sqrt_of_sq_le hn
    have hu := tendsto_const_nhds.div_atTop (a := (1 : ℝ)) ht
    unfold mass
    simpa [Function.comp_def] using (tendsto_const_nhds (x := π)).sub
      ((tendsto_const_nhds (x := (4 : ℝ))).mul (continuous_arcsin.continuousAt.tendsto.comp hu))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
    ((eventually_gt_atTop 0).mono fun _ hn => R_lower hn)
    ((eventually_gt_atTop 0).mono fun _ hn => (R_strict hn).le)

end
end CubeEfficiency.Rate
