import Cube.GraphIntegral
open Real Finset
open scoped Classical
namespace CubeEfficiency.Profile
noncomputable section
variable {n : ℕ}
/-- Distinct exponential characters are separated by translations. -/
theorem independent {I : Type} (s : Finset I) (f : I → (Fin n → ℝ) → ℝ)
    (hadd : ∀ i x y, f i (x+y) = f i x + f i y)
    (hsep : ∀ i j, i ≠ j → ∃ y, f i y ≠ f j y)
    (c : I → ℝ) (h : ∀ x, ∑ i ∈ s, c i * exp (f i x) = 0) :
    ∀ i ∈ s, c i = 0 := by
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | @insert i s hi ih =>
    have hz (j) (hj : j ∈ s) : c j = 0 := by
      have hne : j ≠ i := by rintro rfl; contradiction
      obtain ⟨y,hy⟩ := hsep j i hne
      let d := fun k => c k * (exp (f k y) - exp (f i y))
      have hd (x) : ∑ k ∈ s, d k * exp (f k x) = 0 := by
        have he : ∀ k, d k * exp (f k x) =
            c k * exp (f k (x+y)) - exp (f i y) * (c k * exp (f k x)) := by
          intro k
          rw [hadd, exp_add]
          unfold d
          ring
        have heq : ∑ k ∈ insert i s, d k * exp (f k x) = 0 := by
          simp_rw [he]
          rw [sum_sub_distrib, ← mul_sum, h, h, mul_zero, sub_zero]
        simpa [sum_insert hi, d] using heq
      exact (mul_eq_zero.mp (ih d hd j hj)).resolve_right
        (sub_ne_zero.mpr (fun h => hy (exp_injective h)))
    intro j hj
    rcases mem_insert.mp hj with hji|hjs
    · subst j
      have hh := h 0
      rw [sum_insert hi, sum_eq_zero (fun k hk => by rw [hz k hk, zero_mul]), add_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_right (exp_pos _).ne'
    exact hz j hjs

def count (v : Tuple n) (j : Fin n) : ℕ :=
  ∑ i, if v i j then 1 else 0

def linear (k : Fin n → ℕ) (a : Fin n → ℝ) := ∑ j, a j * k j

theorem weight_eq (v : Tuple n) (a : Fin n → ℝ) :
    mass (q (logistic a)) v = exp (linear (count v) a) / partitionZ a ^ (n+1) := by
  unfold mass
  simp_rw [boltzmann, prod_div_distrib, ← Real.exp_sum, prod_const, card_univ,
    Fintype.card_option, Fintype.card_fin]
  unfold score linear count
  rw [sum_comm]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_sum]


def fiber (k : Fin n → ℕ) := univ.filter (fun v : Tuple n => count v = k)

theorem condition (c : Tuple n → ℝ)
    (h : ∀ a, ∑ v, mass (q (logistic a)) v * c v = 0)
    (k : Fin n → ℕ) : ∑ v ∈ fiber k, c v = 0 := by
  let s := insert k (univ.image (count (n := n)))
  apply independent s linear _ _ (fun l => ∑ v ∈ fiber l, c v) _ k (mem_insert_self _ _)
  · intro i x y
    simp [linear, add_mul, sum_add_distrib]
  · intro i j hij
    obtain ⟨l,hl⟩ := Function.ne_iff.mp hij
    refine ⟨Pi.single l 1, ?_⟩
    simp [linear, Pi.single_apply,hl]
  intro a
  have hm : ∀ v ∈ (univ : Finset (Tuple n)), count v ∈ s :=
    fun v hv => mem_insert_of_mem (mem_image_of_mem _ hv)
  have hp : 0 < partitionZ a := by
    rw [partitionZ_eq]
    exact prod_pos fun _ _ => by positivity
  have hh := congrArg (fun b => b * partitionZ a ^ (n+1)) (h a)
  dsimp only at hh
  rw [zero_mul, sum_mul, ← sum_fiberwise_of_maps_to hm] at hh
  refine Eq.trans ?_ hh
  apply sum_congr rfl
  intro l _
  rw [sum_mul]
  apply sum_congr rfl
  intro v hv
  rw [weight_eq, (mem_filter.mp hv).2]
  field_simp
  ring

abbrev Col (n : ℕ) := Option (Fin n) → Bool

def bit (b : Bool) : ℝ := if b then 1 else 0
def prob (p : ℝ) (b : Bool) := if b then p else 1-p
def law (p : ℝ) (w : Col n) := ∏ i, prob p (w i)
def size (w : Col n) : ℕ := ∑ i, if w i then 1 else 0

theorem pair (p : ℝ) (i j : Option (Fin n)) :
    ∑ w : Col n, law p w * (bit (w i) * (1 - bit (w j))) =
      if i = j then 0 else p * (1-p) := by
  by_cases he : i = j
  · subst j
    rw [if_pos rfl]
    apply sum_eq_zero
    intro w _
    cases h : w i <;> simp [bit]
  rw [if_neg he]
  let f := fun (l : Option (Fin n)) (b : Bool) =>
    prob p b * (if l = i then bit b else 1) * (if l = j then 1-bit b else 1)
  have hf (w : Col n) : law p w * (bit (w i) * (1 - bit (w j))) =
      ∏ l, f l (w l) := by
    unfold f
    rw [prod_mul_distrib, prod_mul_distrib]
    simp [law, mul_assoc]
  simp_rw [hf]
  rw [← Fintype.prod_sum (κ := fun _ : Option (Fin n) => Bool) f]
  have h (l) : ∑ b, f l b =
      (if l = i then p else 1) * (if l = j then 1-p else 1) := by
    by_cases h1 : l = i
    · subst l
      simp [f, prob, bit, he]
    by_cases h2 : l = j <;> simp [f, prob, bit, h1, h2, Ne.symm he]
  simp_rw [h]
  rw [prod_mul_distrib]
  simp

def variance (n : ℕ) (k : ℕ) : ℝ :=
  k * ((n : ℝ) + 1 - k) / (((n : ℝ) + 1) * n)

theorem variance_mean (hn : 0 < n) (p : ℝ) :
    ∑ w : Col n, law p w * variance n (size w) = p * (1-p) := by
  have he (w : Col n) : (size w : ℝ) = ∑ i, bit (w i) := by
    simp only [size, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, bit]
  have hc (w : Col n) : (n : ℝ) + 1 - size w = ∑ j, (1 - bit (w j)) := by
    rw [sum_sub_distrib, ← he, sum_const, card_univ, Fintype.card_option, Fintype.card_fin]
    simp
  have hh (i : Option (Fin n)) :
      ∑ j : Option (Fin n), (if i = j then (0 : ℝ) else p * (1-p)) = n * (p * (1-p)) := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    simp only [if_pos rfl, zero_add]
    rw [sum_congr (s₂ := univ.erase i) (g := fun _ => p * (1-p)) rfl
      (fun j hj => if_neg (Ne.symm (mem_erase.mp hj).1))]
    simp
  unfold variance
  simp_rw [hc, he, ← mul_div_assoc]
  rw [← sum_div]
  simp_rw [sum_mul, mul_sum, ← mul_assoc]
  simp_rw [mul_assoc (law p _) (bit _) _]
  rw [sum_comm]
  simp_rw [show ∀ i, (∑ w : Col n, ∑ j, law p w * (bit (w i) * (1-bit (w j)))) =
    n * (p * (1-p)) from fun i => by rw [sum_comm]; simp_rw [pair]; exact hh i]
  rw [sum_const, card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

def transposeTuple (n : ℕ) : Tuple n ≃ (Fin n → Col n) where
  toFun v j i := v i j
  invFun w i j := w j i
  left_inv _ := rfl
  right_inv _ := rfl

theorem product_mean (p : Fin n → ℝ) (f : Fin n → ℕ → ℝ) :
    ∑ v : Tuple n, mass (q p) v * ∏ j, f j (count v j) =
      ∏ j, ∑ w : Col n, law (p j) w * f j (size w) := by
  rw [Fintype.prod_sum (κ := fun _ : Fin n => Col n)
    (fun j w => law (p j) w * f j (size w)), ← Equiv.sum_comp (transposeTuple n)]
  apply sum_congr rfl
  intro v _
  rw [prod_mul_distrib]
  unfold mass q
  rw [prod_comm]
  rfl

theorem conditional_second (hn : 0 < n) (k : Fin n → ℕ) :
    ∑ v ∈ fiber k, (augmented v).det ^ 2 =
      (fiber k).card * ((↑(n+1).factorial : ℝ) * ∏ j, variance n (k j)) := by
  let c := fun v : Tuple n => (augmented v).det ^ 2 -
    (↑(n+1).factorial : ℝ) * ∏ j, variance n (count v j)
  have h (a : Fin n → ℝ) : ∑ v, mass (q (logistic a)) v * c v = 0 := by
    unfold c
    simp_rw [mul_sub, mul_left_comm (mass _ _) (↑(n+1).factorial : ℝ)]
    rw [sum_sub_distrib, cube_second_moment, ← mul_sum,
      product_mean (logistic a) (fun _ => variance n)]
    simp_rw [variance_mean hn]
    exact sub_self _
  have he := condition c h k
  unfold c at he
  rw [sum_sub_distrib, sub_eq_zero] at he
  refine he.trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro v hv
  rw [(mem_filter.mp hv).2]

theorem conditional_first (hn : 0 < n) (k : Fin n → ℕ) :
    ∑ v ∈ fiber k, |(augmented v).det| ≤
      (fiber k).card * √((↑(n+1).factorial : ℝ) * ∏ j, variance n (k j)) := by
  by_cases hs : fiber k = ∅
  · simp [hs]
  have hp : 0 < ((fiber k).card : ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hs)
  have h := sum_mul_sq_le_sq_mul_sq (fiber k) (fun _ => (1 : ℝ))
    (fun v => |(augmented v).det|)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs, conditional_second hn] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt (nonneg_of_mul_nonneg_right
    (show 0 ≤ ((fiber k).card : ℝ) * _ by rw [← conditional_second hn]; exact sum_nonneg fun _ _ => sq_nonneg _) hp)]
  exact h.trans_eq (by ring)

def columnKernel (n : ℕ) (p : ℝ) := ∑ w : Col n, law p w * √(variance n (size w))

theorem variance_nonneg (v : Tuple n) (j : Fin n) : 0 ≤ variance n (count v j) := by
  have h : count v j ≤ n+1 := by
    unfold count
    refine (sum_le_sum (g := fun _ => (1 : ℕ)) fun i _ => ?_).trans ?_
    · split <;> simp
    simp
  have hc : (count v j : ℝ) ≤ (n : ℝ)+1 := by exact_mod_cast h
  unfold variance
  exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hc)) (by positivity)

theorem profile_bound (hn : 0 < n) (a : Fin n → ℝ) :
    meanAbs (logistic a) ≤ √(↑(n+1).factorial : ℝ) *
      ∏ j, columnKernel n (logistic a j) := by
  unfold columnKernel meanAbs
  rw [← product_mean (logistic a) (fun _ k => √(variance n k)), mul_sum]
  let s := univ.image (count (n := n))
  have hm : ∀ v ∈ (univ : Finset (Tuple n)), count v ∈ s := fun v hv => mem_image_of_mem _ hv
  rw [← sum_fiberwise_of_maps_to hm, ← sum_fiberwise_of_maps_to hm
    (fun v => √(↑(n+1).factorial : ℝ) *
      (mass (q (logistic a)) v * ∏ j, √(variance n (count v j))))]
  apply sum_le_sum
  intro k hk
  obtain ⟨u,_,rfl⟩ := mem_image.mp hk
  let b := mass (q (logistic a)) u
  have hp : 0 ≤ b := prod_nonneg fun i _ =>
    q_nonneg _ (logit_nonneg a) (logit_le a) (u i)
  have hw (v : Tuple n) (hv : count v = count u) : mass (q (logistic a)) v = b := by
    unfold b
    rw [weight_eq, weight_eq, hv]
  have h := mul_le_mul_of_nonneg_left (conditional_first hn (count u)) hp
  have hprod : √(∏ j, variance n (count u j)) = ∏ j, √(variance n (count u j)) := by
    apply (sqrt_eq_iff_eq_sq (prod_nonneg fun j _ => variance_nonneg u j)
      (prod_nonneg fun _ _ => sqrt_nonneg _)).mpr
    rw [← prod_pow]
    exact prod_congr rfl fun j _ => (sq_sqrt (variance_nonneg u j)).symm
  rw [mul_sum, sqrt_mul (by positivity), hprod,
    ← nsmul_eq_mul, ← sum_const, mul_sum] at h
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
  · exact sum_congr rfl fun v hv => by rw [hw v (mem_filter.mp hv).2]
  apply sum_congr rfl
  intro v hv
  rw [hw v (mem_filter.mp hv).2, (mem_filter.mp hv).2]
  ring

end
end CubeEfficiency.Profile
