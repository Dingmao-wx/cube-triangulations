import Cube.Profile
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Data.Finset.Powerset
open MeasureTheory Real Finset Set
open scoped Classical
namespace CubeEfficiency.Profile
noncomputable section
lemma beta_nat (a b : ℕ) :
    (∫ x : ℝ in Ioo 0 1, x ^ a * (1-x)^b) =
      (a.factorial : ℝ) * b.factorial / (a+b+1).factorial := by
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (s := (a : ℂ)+1) (t := (b : ℂ)+1) (by simp; positivity) (by simp; positivity)
  rw [show (a : ℂ)+1+(b+1) = ((↑(a+b+1 : ℕ) : ℂ)+1) by push_cast; ring,
    Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
    Complex.Gamma_nat_eq_factorial, Complex.betaIntegral] at h
  simp only [add_sub_cancel_right, Complex.cpow_natCast] at h
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  apply Complex.ofReal_inj.mp
  rw [← intervalIntegral.integral_ofReal]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_div, Complex.ofReal_natCast]
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), mul_comm]
  exact h.symm

def sigmoid (t : ℝ) := exp t / (1 + exp t)

lemma deriv_sigmoid (t : ℝ) :
    HasDerivAt sigmoid (sigmoid t * (1-sigmoid t)) t := by
  have h := (Real.hasDerivAt_exp t).div ((Real.hasDerivAt_exp t).const_add 1)
    (by dsimp; positivity)
  convert h using 1
  unfold sigmoid
  field_simp
  ring

lemma sigmoid_log {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    sigmoid (log (x / (1-x))) = x := by
  have hp := hx.1
  have hh := sub_pos.mpr hx.2
  unfold sigmoid
  rw [exp_log (div_pos hp hh)]
  field_simp

lemma sigmoid_mem (t : ℝ) : sigmoid t ∈ Ioo (0 : ℝ) 1 := by
  unfold sigmoid
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

lemma beta_line (a b : ℕ) :
    (∫ t : ℝ, sigmoid t ^ (a+1) * (1-sigmoid t)^(b+1)) =
      (a.factorial : ℝ) * b.factorial / (a+b+1).factorial := by
  have hr : sigmoid '' Set.univ = Ioo (0 : ℝ) 1 := by
    ext t
    exact ⟨by rintro ⟨x,_,rfl⟩; exact sigmoid_mem x,
      fun ht => ⟨_,Set.mem_univ _,sigmoid_log ht⟩⟩
  have hi : Set.InjOn sigmoid Set.univ := by
    intro x _ y _ h
    unfold sigmoid at h
    rw [div_eq_div_iff (by positivity) (by positivity)] at h
    exact exp_injective (by linarith)
  have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (f' := fun t => sigmoid t * (1-sigmoid t))
    (fun t _ => (deriv_sigmoid t).hasDerivWithinAt) hi (fun x => x^a * (1-x)^b)
  rw [hr, setIntegral_univ] at h
  rw [← beta_nat, h]
  apply integral_congr_ae
  filter_upwards with t
  rw [abs_of_pos (mul_pos (sigmoid_mem t).1 (sub_pos.mpr (sigmoid_mem t).2)),
    smul_eq_mul, pow_succ, pow_succ]
  ring


variable {n : ℕ}
def ones (w : Col n) := Finset.univ.filter (fun i => w i = true)
lemma size_eq (w : Col n) : size w = (ones w).card := by
  simp [size, ones]

lemma size_le (w : Col n) : size w ≤ n+1 := by
  rw [size_eq]
  simpa using card_le_univ (ones w)

lemma law_size (p : ℝ) (w : Col n) :
    law p w = p ^ size w * (1-p)^(n+1-size w) := by
  unfold law prob
  rw [prod_ite, prod_const, prod_const, size_eq]
  have he : (Finset.univ.filter (fun i => ¬ w i = true)) = (ones w)ᶜ := by
    ext; simp [ones]
  rw [he, card_compl, Fintype.card_option, Fintype.card_fin]
  rfl

lemma size_card (n k : ℕ) :
    (Finset.univ.filter (fun w : Col n => size w = k)).card = (n+1).choose k := by
  have h : (Finset.univ.filter (fun w : Col n => size w = k)).card =
      (powersetCard k (Finset.univ : Finset (Option (Fin n)))).card := by
    apply card_bij (fun w _ => ones w)
    · intro w hw
      exact mem_powersetCard.mpr ⟨subset_univ _, (size_eq w).symm.trans (mem_filter.mp hw).2⟩
    · intro w _ z _ he
      funext i
      have hh : i ∈ ones w ↔ i ∈ ones z := by rw [he]
      simpa [ones] using hh
    · intro s hs
      let w : Col n := fun i => decide (i ∈ s)
      have hw : ones w = s := by ext; simp [ones,w]
      exact ⟨w,mem_filter.mpr ⟨Finset.mem_univ _,by rw [size_eq, hw]; exact
        (mem_powersetCard.mp hs).2⟩,hw⟩
  simpa [card_powersetCard] using h

def term (n k : ℕ) (t : ℝ) :=
  ((n+1).choose k : ℝ) * (sigmoid t ^ k * (1-sigmoid t)^(n+1-k) * √(variance n k))

lemma kernel_sum (n : ℕ) (t : ℝ) :
    columnKernel n (sigmoid t) = ∑ i ∈ Finset.range n, term n (i+1) t := by
  have he : columnKernel n (sigmoid t) = ∑ i ∈ Finset.range (n+2), term n i t := by
    unfold columnKernel
    rw [← sum_fiberwise_of_maps_to (g := size)
      (t := Finset.range (n+2)) (fun w _ => mem_range.mpr (Nat.lt_succ_of_le (size_le w)))]
    apply sum_congr rfl
    intro i _
    unfold term
    rw [← size_card, ← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro w hw
    rw [law_size, (mem_filter.mp hw).2]
  rw [he, sum_range_succ, sum_range_succ']
  simp [term,variance]

lemma beta_weight {a b : ℕ} :
    (((a+b+2).choose (a+1) : ℕ) : ℝ) *
      ((a.factorial : ℝ) * b.factorial / (a+b+1).factorial) =
      ((a : ℝ)+b+2) / ((a+1)*(b+1)) := by
  have h := Nat.choose_mul_factorial_mul_factorial (show a+1 ≤ a+b+2 by omega)
  rw [show a+b+2-(a+1) = b+1 by omega, Nat.factorial_succ a, Nat.factorial_succ b,
    Nat.factorial_succ (a+b+1)] at h
  have hh := congrArg (Nat.cast : ℕ → ℝ) h
  push_cast at hh
  field_simp
  linarith

def summand (n k : ℕ) : ℝ :=
    √(((n : ℝ)+1)/n) * (1 / √((k : ℝ) * (n+1-k)))

lemma term_eval (i : ℕ) (hi : i < n) :
    (∫ t, term n (i+1) t) = summand n (i+1) := by
  let b := n-1-i
  have hn : n = i+b+1 := by unfold b; omega
  rw [hn]
  unfold term
  rw [integral_const_mul, integral_mul_const, show i+b+1+1-(i+1) = b+1 by omega,
    beta_line, ← mul_assoc, beta_weight]
  unfold variance summand
  push_cast
  rw [show (i : ℝ)+b+1+1-(i+1) = b+1 by ring, show (i : ℝ)+b+1+1 = i+b+2 by ring]
  rw [sqrt_div (by positivity), sqrt_mul (by positivity : 0 ≤ (i : ℝ)+b+2),
    sqrt_div (by positivity)]
  field_simp
  have he (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
      c * (√a * √b) * (d * (√a * √b)) = √c * (a * b * (√c * d)) := by
    calc
      _ = c * (√a ^ 2 * √b ^ 2) * d := by ring
      _ = √c ^ 2 * (a * b) * d := by rw [sq_sqrt ha, sq_sqrt hb, sq_sqrt hc]
      _ = _ := by ring
  exact he _ _ _ _ (by positivity) (by positivity) (by positivity)

def R (n : ℕ) := ∑ i ∈ Finset.range n, summand n (i+1)

lemma term_integrable (i : ℕ) (hi : i < n) : Integrable (term n (i+1)) := by
  by_contra hn
  have h := term_eval i hi
  rw [integral_undef hn] at h
  have h0 : 0 < n := by omega
  have h1 : 0 < (n : ℝ) + 1 - (↑(i+1 : ℕ) : ℝ) := by
    push_cast
    have : (i : ℝ) < n := by exact_mod_cast hi
    linarith
  exact (show 0 < summand n (i+1) by unfold summand; positivity).ne h

def K (n : ℕ) (t : ℝ) := columnKernel n (sigmoid t)

theorem K_integrable (n : ℕ) : Integrable (K n) := by
  unfold K
  simp_rw [kernel_sum]
  exact integrable_finset_sum _ (fun i hi => term_integrable i (mem_range.mp hi))

theorem K_integral (n : ℕ) : (∫ t, K n t) = R n := by
  unfold K R
  simp_rw [kernel_sum]
  rw [integral_finset_sum _ (fun i hi => term_integrable i (mem_range.mp hi))]
  exact sum_congr rfl fun i hi => term_eval i (mem_range.mp hi)

theorem refined_upper (hn : 0 < n) :
    slopeCount n ≤ √((n.factorial : ℝ) / (n+1)) * R n ^ n := by
  have hi : Integrable (fun a : Fin n → ℝ => ∏ j, K n (a j)) :=
    Integrable.fintype_prod (f := fun _ : Fin n => K n) (fun _ => K_integrable n)
  have hm : (∑ v : Tuple n, ∫ a, integrand v a) ≤
      Real.sqrt (↑(n+1).factorial : ℝ) * R n ^ n := by
    rw [← integral_finset_sum _ (fun v _ => CubeEfficiency.term_integrable v)]
    have ht := integral_mono (integrable_finset_sum _ (fun v _ => CubeEfficiency.term_integrable v))
      (hi.const_mul √(↑(n+1).factorial : ℝ)) (fun a => profile_bound hn a)
    rw [integral_const_mul, integral_fintype_prod_eq_pow, K_integral, Fintype.card_fin] at ht
    exact ht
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

end
end CubeEfficiency.Profile
