import Cube.Sampling
import Mathlib.Data.Sym.Card

open Finset
open scoped Classical
namespace CubeEfficiency.Sampling
noncomputable section
variable {n k : ℕ}

def family (k : ℕ) (x : Fin n → Fin (n+1) → ℝ) : Finset (Fin n → ℝ) :=
  univ.image fun w : Fin k → Fin (n+1) => fun j => smooth (x j) w

theorem family_card (x : Fin n → Fin (n+1) → ℝ) :
    (family k x).card ≤ (n+k).choose k := by
  let F := fun z : Sym (Fin (n+1)) k => fun j =>
    (1 + (z.val.map (x j)).sum) / ((k : ℝ) + 2)
  have h : family k x ⊆ univ.image F := by
    intro y hy
    obtain ⟨w, _, rfl⟩ := mem_image.mp hy
    let z : Sym (Fin (n+1)) k :=
      ⟨(univ : Finset (Fin k)).val.map w, by simp⟩
    refine mem_image.mpr ⟨z, mem_univ _, ?_⟩
    funext j
    simp only [F, z, Multiset.map_map, smooth, Fintype.card_fin]
    rfl
  refine (card_le_card h).trans (card_image_le.trans ?_)
  rw [card_univ, Sym.card_sym_eq_choose, Fintype.card_fin,
    show n + 1 + k - 1 = n + k by omega]

theorem family_envelope (hk : 0 < k) (p : Fin (n+1) → ℝ)
    (x : Fin n → Fin (n+1) → ℝ) (hp : ∀ v, 0 ≤ p v) (hs : ∑ v, p v = 1)
    (hx : ∀ j v, x j v ∈ Set.Icc (0 : ℝ) 1) :
    ∃ y ∈ family k x, (∑ j, logWeight k (∑ v, p v * x j v)) ≤
      ∑ j, tangent (∑ v, p v * x j v) (y j) := by
  obtain ⟨w, hw⟩ := envelope (I := Fin k) (by simpa) p x hp hs hx
  refine ⟨_, mem_image.mpr ⟨w, mem_univ _, rfl⟩, ?_⟩
  simpa using hw

theorem family_bounds (x : Fin n → Fin (n+1) → ℝ)
    (hx : ∀ j v, x j v ∈ Set.Icc (0 : ℝ) 1) {y} (hy : y ∈ family k x) (j : Fin n) :
    y j ∈ Set.Icc (1 / ((k : ℝ) + 2)) (1 - 1 / ((k : ℝ) + 2)) := by
  obtain ⟨w, _, rfl⟩ := mem_image.mp hy
  simpa using smooth_bounds (x j) (hx j) w

theorem tangent_diff {s t y b : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hb : 0 < b)
    (hy : y ∈ Set.Icc (1/b) (1-1/b)) :
    tangent s y - tangent t y ≤ b / 2 := by
  have low : 0 < y := lt_of_lt_of_le (by positivity) hy.1
  have up : 0 < 1-y := lt_of_lt_of_le (show 0 < 1/b by positivity) (by linarith [hy.2])
  have hu : 1 / y ≤ b := (div_le_iff₀ low).mpr (by
    rw [mul_comm]; exact (div_le_iff₀ hb).mp hy.1)
  have hv : 1 / (1-y) ≤ b := (div_le_iff₀ up).mpr (by
    rw [mul_comm]; exact (div_le_iff₀ hb).mp (by linarith [hy.2]))
  have a := mul_le_mul_of_nonneg_left hu ht.1
  have c := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr ht.2)
  have d := div_nonneg hs.1 low.le
  have e := div_nonneg (sub_nonneg.mpr hs.2) up.le
  unfold tangent halfTerm
  simp only [div_eq_mul_inv] at *
  linarith

def plane (y s : Fin n → ℝ) := ∑ j, tangent (s j) (y j)

theorem plane_diff (x : Fin n → Fin (n+1) → ℝ)
    (hx : ∀ j v, x j v ∈ Set.Icc (0 : ℝ) 1) {y} (hy : y ∈ family k x)
    {s t : Fin n → ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) :
    plane y s - plane y t ≤ n * ((k : ℝ) + 2) / 2 := by
  unfold plane
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ _ : Fin n, ((k : ℝ) + 2) / 2 := sum_le_sum fun j _ =>
      tangent_diff ⟨hs.1 j,hs.2 j⟩ ⟨ht.1 j,ht.2 j⟩ (by positivity) (family_bounds x hx hy j)
    _ = _ := by simp [mul_div_assoc]

def weight (k : ℕ) (s : ℝ) := 1 / Real.sqrt ((s + 1/(k : ℝ)) * (1-s + 1/(k : ℝ)))

theorem density_domination (hk : 0 < k) (p : Fin (n+1) → ℝ)
    (x : Fin n → Fin (n+1) → ℝ) (hp : ∀ v, 0 ≤ p v) (hs : ∑ v, p v = 1)
    (hx : ∀ j v, x j v ∈ Set.Icc (0 : ℝ) 1)
    (s : Fin n → ℝ) (he : ∀ j, s j = ∑ v, p v * x j v) :
    ∏ j, weight k (s j) ≤ ∑ y ∈ family k x, Real.exp (plane y s) := by
  have hc (j : Fin n) : s j ∈ Set.Icc (0 : ℝ) 1 := by
    rw [he]
    exact ⟨sum_nonneg fun i _ => mul_nonneg (hp i) (hx j i).1,
      (sum_le_sum fun i _ => mul_le_of_le_one_right (hp i) (hx j i).2).trans_eq hs⟩
  obtain ⟨y,hy,hi⟩ := family_envelope hk p x hp hs hx
  simp_rw [← he] at hi
  have hkp : 0 < (k : ℝ) := by exact_mod_cast hk
  have hw (j : Fin n) : Real.exp (logWeight k (s j)) = weight k (s j) := by
    rw [logWeight_eq hkp (hc j), Real.exp_log]
    · rfl
    · have ha := (hc j).1
      have hb := sub_nonneg.mpr (hc j).2
      positivity
  refine le_trans ?_ (single_le_sum (f := fun z => Real.exp (plane z s))
    (fun z _ => (Real.exp_pos _).le) hy)
  simp_rw [← hw, ← Real.exp_sum]
  exact Real.exp_le_exp.mpr hi

end
end CubeEfficiency.Sampling

