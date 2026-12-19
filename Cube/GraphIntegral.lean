import Cube.Slope
import Cube.Intercept
open Real MeasureTheory Finset
namespace CubeEfficiency
noncomputable section
variable {n : ℕ}

def score (a : Fin n → ℝ) (x : Corner n) :=
  ∑ j, a j * (if x j then 1 else 0)
def partitionZ (a : Fin n → ℝ) := ∑ x : Corner n, exp (score a x)

lemma partitionZ_eq (a : Fin n → ℝ) :
    partitionZ a = ∏ j, (1 + exp (a j)) := by
  unfold partitionZ score Corner
  simp_rw [Real.exp_sum]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool)
    (fun j b => exp (a j * (if b then 1 else 0)))]
  simp [add_comm]

lemma boltzmann (a : Fin n → ℝ) (x : Corner n) :
    q (logistic a) x = exp (score a x) / partitionZ a := by
  unfold score q logistic
  rw [Real.exp_sum, partitionZ_eq, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl ?_
  intro i _
  cases hx : x i
  · simp
    field_simp
  · simp

def graphWeight (v : Tuple n) (a : Fin n → ℝ) (s : ℝ) :=
  (∏ i, exp (s + score a (v i))) * exp (-(∑ x : Corner n, exp (s + score a x)))

theorem integrate_graph (v : Tuple n) (a : Fin n → ℝ) :
    (∫ s : ℝ, graphWeight v a s) = (n.factorial : ℝ) * mass (q (logistic a)) v := by
  have hz : 0 < partitionZ a := by
    rw [partitionZ_eq]
    exact Finset.prod_pos fun _ _ => by positivity
  have he (s : ℝ) : graphWeight v a s =
      (∏ i, exp (score a (v i))) * (exp (((n:ℝ) + 1) * s) * exp (-exp s * partitionZ a)) := by
    unfold graphWeight partitionZ
    simp_rw [exp_add s, prod_mul_distrib, ← Finset.mul_sum]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
      ← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one, neg_mul]
    ring
  simp_rw [he]
  rw [integral_const_mul, CubeIntercept.integral_intercept n hz]
  unfold mass
  simp_rw [boltzmann, Finset.prod_div_distrib, prod_const, card_univ, Fintype.card_option,
    Fintype.card_fin]
  ring

def graphIntegral (v : Tuple n) :=
  |(augmented v).det| * ∫ a : Fin n → ℝ, ∫ s : ℝ, graphWeight v a s

theorem graphIntegral_eq (v : Tuple n) :
    graphIntegral v = (n.factorial : ℝ) * ∫ a, integrand v a := by
  unfold graphIntegral integrand
  simp_rw [integrate_graph]
  rw [integral_const_mul, integral_mul_const]
  ring

theorem ordered_count_eq (n : ℕ) :
    (∑ v : Tuple n, graphIntegral v) / (↑(n+1).factorial : ℝ) = slopeCount n := by
  unfold slopeCount
  simp_rw [graphIntegral_eq]
  rw [← Finset.mul_sum, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp
  ring
end
end CubeEfficiency
