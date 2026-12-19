import Cube.CubeMoment
import Cube.Logistic
import Cube.Efficiency

open MeasureTheory Real Finset Filter Topology
namespace CubeEfficiency
noncomputable section
variable {n : ℕ}

def logistic (a : Fin n → ℝ) (j : Fin n) : ℝ := exp (a j) / (1 + exp (a j))

lemma logit_nonneg (a : Fin n → ℝ) (j : Fin n) : 0 ≤ logistic a j := by
  unfold logistic
  positivity

lemma logit_le (a : Fin n → ℝ) (j : Fin n) : logistic a j ≤ 1 := by
  unfold logistic
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

def integrand (v : Tuple n) (a : Fin n → ℝ) :=
  mass (q (logistic a)) v * |(augmented v).det|

lemma term_nonneg (v : Tuple n) (a : Fin n → ℝ) : 0 ≤ integrand v a :=
  mul_nonneg (Finset.prod_nonneg fun i _ =>
    q_nonneg _ (logit_nonneg a) (logit_le a) (v i)) (abs_nonneg _)

lemma term_continuous (v : Tuple n) : Continuous (integrand v) := by
  unfold integrand mass q logistic
  refine Continuous.mul (continuous_finset_prod _ fun i _ =>
    continuous_finset_prod _ fun j _ => ?_) continuous_const
  have hc : Continuous (fun a : Fin n → ℝ => exp (a j) / (1 + exp (a j))) :=
    (continuous_apply j).rexp.div (continuous_const.add (continuous_apply j).rexp)
      (fun a => by positivity)
  split
  · exact hc
  · exact continuous_const.sub hc

def majorant (a : Fin n → ℝ) :=
  Real.sqrt (↑(n+1).factorial : ℝ) * ∏ j, CubeLogistic.kernel (a j)

theorem majorant_integrable (n : ℕ) : Integrable (majorant (n := n)) :=
  (CubeLogistic.integrable_prod_kernel (Fin n)).const_mul _

lemma sum_le_majorant (a : Fin n → ℝ) : ∑ v, integrand v a ≤ majorant a :=
  cube_first_moment (logistic a) (logit_nonneg a) (logit_le a)

theorem term_integrable (v : Tuple n) : Integrable (integrand v) := by
  apply (majorant_integrable n).mono' (term_continuous v).aestronglyMeasurable
  filter_upwards with a
  rw [Real.norm_eq_abs, abs_of_nonneg (term_nonneg v a)]
  exact (Finset.single_le_sum (f := fun w => integrand w a)
    (fun w _ => term_nonneg w a) (mem_univ v)).trans (sum_le_majorant a)

/-- Ordered-tuple value of the random lower-hull integral. -/
def slopeCount (n : ℕ) : ℝ :=
  (∑ v : Tuple n, ∫ a, integrand v a) / (n + 1 : ℝ)

theorem slopeCount_le (n : ℕ) :
    slopeCount n ≤ π ^ n * √((n.factorial : ℝ) / (n + 1)) := by
  have hm : (∑ v : Tuple n, ∫ a, integrand v a) ≤
      Real.sqrt (↑(n+1).factorial : ℝ) * π ^ n := by
    rw [← integral_finset_sum _ (fun v _ => term_integrable v)]
    have ht := integral_mono (integrable_finset_sum _ (fun v _ => term_integrable v))
      (majorant_integrable n) (fun a => sum_le_majorant a)
    simpa only [majorant, integral_const_mul, CubeLogistic.integral_prod_kernel,
      Fintype.card_fin] using ht
  have he : Real.sqrt (↑(n+1).factorial : ℝ) =
      √((n.factorial : ℝ) / (n + 1)) * (n + 1) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hf : ((n:ℝ)+1)*n.factorial =
        ((n.factorial:ℝ)/(n+1)) * (n+1:ℝ)^2 := by field_simp; ring
    rw [hf, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  unfold slopeCount
  apply (div_le_iff₀ (by positivity)).mpr
  refine hm.trans_eq ?_
  rw [he]
  ring

/-- The only geometric-probabilistic input here is the comparison
    with the ordered-tuple integral. -/
theorem efficiency_from_slope {T : ℕ → ℝ} (h0 : ∀ n ≥ 1, 0 ≤ T n)
    (h : ∀ n ≥ 1, T n ≤ slopeCount n) :
    Tendsto (fun n : ℕ => (T n / n.factorial) ^ (1 / (n : ℝ))) atTop (𝓝 0) :=
  tendsto_efficiency_zero h0 (fun n hn => (h n hn).trans (slopeCount_le n))

end
end CubeEfficiency
