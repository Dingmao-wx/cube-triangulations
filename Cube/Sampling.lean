import Cube.Reciprocal

open Finset
open scoped Classical
namespace CubeEfficiency.Sampling
noncomputable section

variable {V : Type} [Fintype V] {I : Type} [Fintype I]

def mass (p : V → ℝ) (w : I → V) := ∏ i, p (w i)

theorem normalized [DecidableEq I] (p : V → ℝ) (hs : ∑ v, p v = 1) :
    ∑ w : I → V, mass p w = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (κ := fun _ : I => V) (fun _ v => p v)]
  simp [hs]

def splitDraw (I V : Type) : (Option I → V) ≃ ((I → V) × V) where
  toFun w := (fun i => w (some i), w none)
  invFun z i := Option.elim i z.2 z.1
  left_inv w := by funext i; cases i <;> rfl
  right_inv z := by rfl

def permute (V : Type) (e : Equiv.Perm I) : (I → V) ≃ (I → V) where
  toFun w := w ∘ e
  invFun w := w ∘ e.symm
  left_inv w := by funext i; simp
  right_inv w := by funext i; simp

theorem reciprocal [DecidableEq I] (p x : V → ℝ) (hp : ∀ v, 0 ≤ p v) (hs : ∑ v, p v = 1)
    (hx : ∀ v, x v ∈ Set.Icc (0 : ℝ) 1) :
    (∑ w : I → V, mass p w * ((∑ v, p v * x v) / (1 + ∑ i, x (w i)))) ≤
      1 / ((Fintype.card I : ℝ) + 1) := by
  let e := fun i : Option I => permute V (Equiv.swap none i)
  have he (i : Option I) (w : Option I → V) : mass p (e i w) = mass p w :=
    Equiv.prod_comp (Equiv.swap none i) (fun j => p (w j))
  have h := exchangeable_reciprocal (mass p) (fun w => prod_nonneg fun i _ => hp (w i))
    (normalized p hs) (fun w i => x (w i)) (fun w i => hx (w i)) none e he
    (fun _ _ _ => rfl)
  rw [Fintype.card_option, Nat.cast_add, Nat.cast_one, mul_comm] at h
  refine le_trans (le_of_eq ?_) ((le_div_iff₀ (by positivity)).mpr h)
  rw [← Equiv.sum_comp (splitDraw I V).symm, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro w _
  rw [sum_div, mul_sum]
  apply sum_congr rfl
  intro v _
  let z := (splitDraw I V).symm (w,v)
  have hm : mass p z = p v * mass p w := Fintype.prod_option _
  have ht : ∑ j ∈ univ.erase (none : Option I), x (z j) = ∑ i, x (w i) := by
    apply add_left_cancel (a := x (z none))
    rw [add_sum_erase _ (fun j => x (z j)) (mem_univ none), Fintype.sum_option]
    rfl
  change _ = mass p z * (x v / (1 + ∑ j ∈ univ.erase (none : Option I), x (z j)))
  rw [hm, ht]
  ring


def smooth (x : V → ℝ) (w : I → V) :=
  (1 + ∑ i, x (w i)) / ((Fintype.card I : ℝ) + 2)

omit [Fintype V] in
theorem reflect (x : V → ℝ) (w : I → V) :
    smooth (fun v => 1 - x v) w = 1 - smooth x w := by
  simp [smooth, sum_sub_distrib]
  field_simp
  ring

theorem smooth_reciprocal [DecidableEq I] (p x : V → ℝ)
    (hp : ∀ v, 0 ≤ p v) (hs : ∑ v, p v = 1)
    (hx : ∀ v, x v ∈ Set.Icc (0 : ℝ) 1) :
    (∑ w : I → V, mass p w * ((∑ v, p v * x v) / smooth x w)) ≤
      ((Fintype.card I : ℝ) + 2) / ((Fintype.card I : ℝ) + 1) := by
  have h := mul_le_mul_of_nonneg_left (reciprocal (I := I) p x hp hs hx)
    (show 0 ≤ (Fintype.card I : ℝ) + 2 by positivity)
  rw [mul_one_div, mul_sum] at h
  refine le_trans (le_of_eq ?_) h
  apply sum_congr rfl
  intro w _
  rw [smooth, div_div_eq_mul_div]
  ring

theorem smooth_reflected [DecidableEq I] (p x : V → ℝ)
    (hp : ∀ v, 0 ≤ p v) (hs : ∑ v, p v = 1)
    (hx : ∀ v, x v ∈ Set.Icc (0 : ℝ) 1) :
    (∑ w : I → V, mass p w * ((1 - ∑ v, p v * x v) / (1 - smooth x w))) ≤
      ((Fintype.card I : ℝ) + 2) / ((Fintype.card I : ℝ) + 1) := by
  have h := smooth_reciprocal (I := I) p (fun v => 1 - x v) hp hs
    (fun v => ⟨sub_nonneg.mpr (hx v).2, sub_le_self _ (hx v).1⟩)
  simp_rw [reflect, mul_sub, mul_one, sum_sub_distrib, hs] at h
  exact h


theorem marginal [DecidableEq I] (p x : V → ℝ) (hs : ∑ v, p v = 1) (a : I) :
    ∑ w : I → V, mass p w * x (w a) = ∑ v, p v * x v := by
  let f := fun (i : I) (v : V) => p v * (if i = a then x v else 1)
  have he (w : I → V) : mass p w * x (w a) = ∏ i, f i (w i) := by
    unfold f
    rw [prod_mul_distrib]
    simp [mass]
  simp_rw [he]
  rw [← Fintype.prod_sum (κ := fun _ : I => V) f, prod_eq_single a]
  · simp [f]
  · intro i _ hi
    simp [f, hi, hs]
  · simp

theorem smooth_mean [DecidableEq I] (p x : V → ℝ) (hs : ∑ v, p v = 1) :
    ∑ w : I → V, mass p w * smooth x w =
      (1 + (Fintype.card I : ℝ) * ∑ v, p v * x v) / ((Fintype.card I : ℝ) + 2) := by
  simp_rw [smooth, ← mul_div_assoc, mul_add, mul_one, mul_sum]
  rw [← sum_div, sum_add_distrib, normalized p hs, sum_comm]
  simp [marginal p x hs, ← mul_sum]


omit [Fintype V] in
theorem smooth_pos (x : V → ℝ) (hx : ∀ v, x v ∈ Set.Icc (0 : ℝ) 1) (w : I → V) :
    0 < smooth x w :=
  div_pos (add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => (hx _).1)) (by positivity)

theorem log_mean (p y : V → ℝ) (hp : ∀ v, 0 ≤ p v) (hs : ∑ v, p v = 1)
    (hy : ∀ v, 0 < y v) (hm : 0 < ∑ v, p v * y v) :
    ∑ v, p v * Real.log (y v) ≤ Real.log (∑ v, p v * y v) := by
  let m := ∑ v, p v * y v
  have h (v : V) : Real.log (y v) ≤ y v / m - 1 + Real.log m := by
    have hh := Real.log_le_sub_one_of_pos (div_pos (hy v) hm)
    rw [Real.log_div (hy v).ne' hm.ne'] at hh
    exact sub_le_iff_le_add.mp hh
  refine le_trans (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (hp v)) ?_
  simp_rw [mul_add, mul_sub, mul_one, ← mul_div_assoc]
  rw [sum_add_distrib, sum_sub_distrib, ← sum_div, ← sum_mul, hs,
    div_self hm.ne', sub_self, zero_add, one_mul]


def halfTerm (s y : ℝ) := -Real.log y + 1 - s / y

theorem half_estimate [DecidableEq I] (hk : 0 < Fintype.card I)
    (p x : V → ℝ) (hp : ∀ v, 0 ≤ p v) (hs : ∑ v, p v = 1)
    (hx : ∀ v, x v ∈ Set.Icc (0 : ℝ) 1) :
    -Real.log ((∑ v, p v * x v) + 1 / (Fintype.card I : ℝ)) ≤
      ∑ w : I → V, mass p w * halfTerm (∑ v, p v * x v) (smooth x w) := by
  let k := (Fintype.card I : ℝ)
  let s := ∑ v, p v * x v
  have hkp : 0 < k := by unfold k; exact_mod_cast hk
  have hsp : 0 ≤ s := sum_nonneg fun v _ => mul_nonneg (hp v) (hx v).1
  have hmean := smooth_mean (I := I) p x hs
  have hpos : 0 < (1 + k * s) / (k + 2) := by positivity
  have hlog := log_mean (mass p) (smooth x : (I → V) → ℝ)
    (fun w => prod_nonneg fun i _ => hp _) (normalized p hs)
    (smooth_pos x hx) (hmean.symm ▸ hpos)
  rw [hmean] at hlog
  have hr := smooth_reciprocal (I := I) p x hp hs hx
  have he : Real.log ((1 + k * s) / (k + 2)) =
      Real.log (s + 1 / k) + Real.log (k / (k + 2)) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  rw [he] at hlog
  have ht := Real.log_le_sub_one_of_pos (show 0 < k / (k + 2) by positivity)
  have hu : k / (k + 2) - 1 + (k + 2) / (k + 1) ≤ 1 := by
    field_simp
    apply (div_le_one (by positivity)).mpr
    nlinarith
  simp only [halfTerm, mul_sub, mul_add, mul_neg, mul_one, sum_sub_distrib,
    sum_add_distrib, sum_neg_distrib, normalized p hs]
  change -Real.log (s + 1 / k) ≤ _
  linarith only [hlog, hr, ht, hu]


def tangent (s y : ℝ) := (halfTerm s y + halfTerm (1-s) (1-y)) / 2

def logWeight (k s : ℝ) := (-Real.log (s + 1/k) + -Real.log (1-s + 1/k)) / 2

theorem coord_estimate [DecidableEq I] (hk : 0 < Fintype.card I)
    (p x : V → ℝ) (hp : ∀ v, 0 ≤ p v) (hs : ∑ v, p v = 1)
    (hx : ∀ v, x v ∈ Set.Icc (0 : ℝ) 1) :
    logWeight (Fintype.card I) (∑ v, p v * x v) ≤
      ∑ w : I → V, mass p w * tangent (∑ v, p v * x v) (smooth x w) := by
  have h := half_estimate hk p (fun v => 1 - x v) hp hs
    (fun v => ⟨sub_nonneg.mpr (hx v).2, sub_le_self _ (hx v).1⟩)
  simp_rw [reflect, mul_sub, mul_one, sum_sub_distrib, hs] at h
  simp only [tangent, logWeight, ← mul_div_assoc, mul_add, ← sum_div, sum_add_distrib]
  exact div_le_div_of_nonneg_right (add_le_add (half_estimate hk p x hp hs hx) h) (by norm_num)

theorem envelope {J : Type} [Fintype J] [DecidableEq I] (hk : 0 < Fintype.card I)
    (p : V → ℝ) (x : J → V → ℝ) (hp : ∀ v, 0 ≤ p v) (hs : ∑ v, p v = 1)
    (hx : ∀ j v, x j v ∈ Set.Icc (0 : ℝ) 1) :
    ∃ w : I → V, (∑ j, logWeight (Fintype.card I) (∑ v, p v * x j v)) ≤
      ∑ j, tangent (∑ v, p v * x j v) (smooth (x j) w) := by
  let F := fun w : I → V => ∑ j, tangent (∑ v, p v * x j v) (smooth (x j) w)
  have hm := normalized (I := I) p hs
  have hn : (univ : Finset (I → V)).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hm
    exact zero_ne_one hm
  obtain ⟨w, _, hw⟩ := exists_max_image univ F hn
  refine ⟨w, (sum_le_sum fun j _ => coord_estimate hk p (x j) hp hs (hx j)).trans ?_⟩
  rw [sum_comm]
  simp_rw [← mul_sum]
  calc
    _ ≤ ∑ u : I → V, mass p u * F w := sum_le_sum fun u hu =>
      mul_le_mul_of_nonneg_left (hw u hu) (prod_nonneg fun i _ => hp _)
    _ = F w := by rw [← sum_mul, hm, one_mul]


theorem logWeight_eq {k s : ℝ} (hk : 0 < k) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    logWeight k s = Real.log (1 / Real.sqrt ((s + 1/k) * (1-s + 1/k))) := by
  have ha := hs.1
  have hb := sub_nonneg.mpr hs.2
  rw [one_div (Real.sqrt _), Real.log_inv, Real.log_sqrt (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  unfold logWeight
  ring

theorem tangent_eq (s y : ℝ) (hy : 0 < y) (hy' : y < 1) :
    tangent s y = -Real.log (y * (1-y)) / 2 + 1 - (s/y + (1-s)/(1-y))/2 := by
  rw [Real.log_mul hy.ne' (sub_pos.mpr hy').ne']
  unfold tangent halfTerm
  ring

omit [Fintype V] in
theorem smooth_bounds (x : V → ℝ) (hx : ∀ v, x v ∈ Set.Icc (0 : ℝ) 1) (w : I → V) :
    smooth x w ∈ Set.Icc (1 / ((Fintype.card I : ℝ) + 2))
      (1 - 1 / ((Fintype.card I : ℝ) + 2)) := by
  have low (z : V → ℝ) (hz : ∀ v, 0 ≤ z v) :
      1 / ((Fintype.card I : ℝ) + 2) ≤ smooth z w :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_right
      (sum_nonneg fun i _ => hz _)) (by positivity)
  refine ⟨low x (fun v => (hx v).1), ?_⟩
  have h := low (fun v => 1 - x v) (fun v => sub_nonneg.mpr (hx v).2)
  rw [reflect] at h
  linarith

end
end CubeEfficiency.Sampling

