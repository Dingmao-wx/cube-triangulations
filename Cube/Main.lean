import Cube.Probability
import Cube.Basis
import Cube.Count
import Cube.Average
import Cube.Tri
import Cube.Disjoint

open MeasureTheory Filter Topology Real
open scoped Classical
namespace CubeEfficiency
noncomputable section

/-- A regular triangulation with at most the explicit bound. -/
theorem exists_efficient_lift (n : ℕ) :
    ∃ h : Corner n → ℝ, isTri (fullCells h) ∧
      (Nat.card (fullCells h) : ℝ) ≤ π ^ n * √((n.factorial : ℝ) / (n + 1)) := by
  have hi : (∑ v : Tuple n, ∫ h in lowerEvent v, ∏ u, CubeHeight.density (h u)) ≤
      ∑ v : Tuple n, graphIntegral v :=
    le_of_eq (Finset.sum_congr rfl fun v _ => event_probability v)
  obtain ⟨h, ht, hb⟩ := choose_height _ hi measurable_lowerEvent (ae_isTri n)
  refine ⟨h, ht, ?_⟩
  have hc : (Nat.card (fullCells h) : ℝ) * (↑(n+1).factorial : ℝ) ≤
      (Nat.card {v : Tuple n // h ∈ lowerEvent v} : ℝ) := by
    exact_mod_cast ordered_card_le h ht (lower_of_enum h ht)
  refine le_trans ?_ (slopeCount_le n)
  rw [← ordered_count_eq n]
  exact (le_div_iff₀ (by positivity)).mpr (hc.trans hb)

def counts (n : ℕ) : Set ℕ :=
  {k | ∃ C : Set (Set (Corner n)), isTri C ∧ Nat.card C = k}

def minimum (n : ℕ) : ℕ := sInf (counts n)

theorem minimum_attained (n : ℕ) :
    ∃ C : Set (Set (Corner n)), isTri C ∧ Nat.card C = minimum n := by
  obtain ⟨h, ht, _⟩ := exists_efficient_lift n
  have hn : (counts n).Nonempty := ⟨_, fullCells h, ht, rfl⟩
  exact Nat.sInf_mem hn

theorem minimum_le (n : ℕ) :
    (minimum n : ℝ) ≤ π ^ n * √((n.factorial : ℝ) / (n + 1)) := by
  obtain ⟨h, ht, hle⟩ := exists_efficient_lift n
  refine le_trans ?_ hle
  exact Nat.cast_le.mpr (Nat.sInf_le (s := counts n) ⟨fullCells h, ht, rfl⟩)

theorem efficiency_limit :
    Tendsto (fun n : ℕ => ((minimum n : ℝ) / n.factorial) ^ (1 / (n : ℝ)))
      atTop (𝓝 0) :=
  tendsto_efficiency_zero (T := fun n => (minimum n : ℝ))
    (fun n _ => Nat.cast_nonneg (minimum n)) (fun n _ => minimum_le n)

theorem efficiency_rate :
    limsup (fun n : ℕ => √(n : ℝ) * ((minimum n : ℝ) / n.factorial) ^ (1 / (n : ℝ)))
      atTop ≤ π * √(exp 1) :=
  limsup_scaled_efficiency_le (T := fun n => (minimum n : ℝ))
    (fun n _ => Nat.cast_nonneg (minimum n)) (fun n _ => minimum_le n)

end
end CubeEfficiency
