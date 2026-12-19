import Cube.GraphIntegral
import Cube.Change
import Mathlib.Analysis.Convex.Topology
open Set
open scoped Classical
namespace CubeEfficiency
noncomputable section
variable {n : ℕ}

def point (x : Corner n) : Fin n → ℝ := fun j => if x j then 1 else 0
def hull (S : Set (Corner n)) := convexHull ℝ (point '' S)
def isTri (C : Set (Set (Corner n))) : Prop :=
  (∀ S ∈ C, AffineIndependent ℝ (fun i : S => point (n := n) i.val) ∧ Nat.card S = n + 1) ∧
  (∀ S ∈ C, ∀ T ∈ C, hull S ∩ hull T = hull (S ∩ T)) ∧
  (∀ x ∈ Set.Icc (0 : Fin n → ℝ) 1, ∃ S ∈ C, x ∈ hull S)
def contacts (h : Corner n → ℝ) (f : (Fin n → ℝ) →ᵃ[ℝ] ℝ) :=
  {x : Corner n | f (point x) = h x}
def fullCells (h : Corner n → ℝ) : Set (Set (Corner n)) :=
  {S | ∃ f : (Fin n → ℝ) →ᵃ[ℝ] ℝ, (∀ x, f (point x) ≤ h x) ∧
     S = contacts h f ∧ (interior (hull S)).Nonempty}

def predicted (v : Tuple n) (y : Option (Fin n) → ℝ)
    (x : {x : Corner n // x ∉ range v}) :=
    fit v y none + score (fun j => fit v y (some j)) x.val
def lowerEvent (v : Tuple n) : Set (Corner n → ℝ) :=
  {h | (augmented v).det ≠ 0 ∧ ∀ x, predicted v (h ∘ v) x < h x.val}

end
end CubeEfficiency
