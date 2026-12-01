import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Segment

/-!
# A362938: dissecting an even-sided regular polygon into a monotile

Source: https://oeis.org/A362938
Credit: @speech115

Sloane and Theobald, https://arxiv.org/abs/2309.14866, Remark 1.6,
give the upper bound and conjecture equality. The input has unit circumradius.
Cuts can be curved. A piece is a closed region with connected nonempty interior
whose boundary is made of finitely many simple arcs. The assembled tile is a
simple polygon. All plane isometries, including reflections, are allowed.
-/

namespace OMA.S_oeis_a362938

def regularPolygon (n : ℕ) : Set ℂ := convexHull ℝ {z : ℂ | z ^ n = 1}

/-- Each piece is the closure of its interior; arcs may form a closed cut. -/
def IsPiece (P : Set ℂ) : Prop :=
  IsCompact P ∧ IsConnected (interior P) ∧ closure (interior P) = P ∧
  ∃ (m : ℕ) (arc : Fin m → Set.Icc (0 : ℝ) 1 → ℂ),
    (∀ i, Continuous (arc i) ∧ Function.Injective (arc i)) ∧
    frontier P = ⋃ i, Set.range (arc i)

/-- A filled polygon with a simple closed boundary made of straight segments. -/
def IsPolygon (T : Set ℂ) : Prop :=
  IsCompact T ∧ IsConnected (interior T) ∧ closure (interior T) = T ∧
  (∃ γ : Metric.sphere (0 : ℂ) 1 → ℂ, Continuous γ ∧ Function.Injective γ ∧
    Set.range γ = frontier T) ∧
  ∃ (m : ℕ) (a b : Fin m → ℂ), frontier T = ⋃ i, segment ℝ (a i) (b i)

def TilesPlane (T : Set ℂ) : Prop :=
  ∃ copies : Set (Set ℂ), ⋃₀ copies = Set.univ ∧
    (∀ U ∈ copies, ∃ g : ℂ ≃ᵢ ℂ, g '' T = U) ∧
    copies.Pairwise (fun U V => Disjoint (interior U) (interior V))

def Partitions {k : ℕ} (P : Fin k → Set ℂ) (S : Set ℂ) : Prop :=
  (⋃ i, P i) = S ∧ Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j)))

def Feasible (n k : ℕ) : Prop :=
  ∃ (T : Set ℂ) (P : Fin k → Set ℂ) (g : Fin k → ℂ ≃ᵢ ℂ),
    IsPolygon T ∧ TilesPlane T ∧ (∀ i, IsPiece (P i)) ∧
    Partitions P (regularPolygon n) ∧ Partitions (fun i => g i '' P i) T

/-- The predicted count is attained, and any dissection into a monotile
uses at least that many pieces. Natural division by two takes the floor. -/
theorem main : ∀ t : ℕ, 2 ≤ t → IsLeast {k : ℕ | Feasible (2*t) k} (t/2) := by
  sorry

end OMA.S_oeis_a362938
