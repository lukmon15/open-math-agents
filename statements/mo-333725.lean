import Mathlib

/-!
# Dense Polish subspaces of indecomposable continua meet some composant twice

Source: https://mathoverflow.net/questions/333725
Credit: Sudharsan Rajendiran

A continuum is a compact connected metrizable space; it is indecomposable if it is not the
union of two proper subcontinua, and the composant of a point `p` is the union of all proper
subcontinua containing `p`. Solecki proved that no indecomposable continuum has a Borel
composant transversal. The asker (MathOverflow question 333725) asks, as the Main Question:
if `X` is a dense Polish subspace of an indecomposable continuum `Y`, must some composant of `Y`
contain at least two points of `X`? The asker writes that they suspect the answer is yes; we
state that direction.

Conventions:
* `Y` is a nonempty compact connected metrizable space with at least two points (a one-point
  space is trivially indecomposable with empty composants, so nondegeneracy is assumed, as is
  standard for indecomposable continua).
* A subcontinuum is a compact connected (in particular nonempty) subset; proper means not all
  of `Y`.
* `X` is Polish as a subspace: `PolishSpace X` for the subspace topology.
-/

namespace OMA.S_mo_333725

/-- A subcontinuum: a compact connected (hence nonempty) subset. -/
def IsSubcontinuum {Y : Type} [TopologicalSpace Y] (K : Set Y) : Prop :=
  IsCompact K ∧ IsConnected K

/-- `Y` is indecomposable: it is not the union of two proper subcontinua. -/
def Indecomposable (Y : Type) [TopologicalSpace Y] : Prop :=
  ∀ A B : Set Y, IsSubcontinuum A → IsSubcontinuum B → A ∪ B = Set.univ →
    A = Set.univ ∨ B = Set.univ

/-- The composant of `p`: the union of all proper subcontinua containing `p`. -/
def composant {Y : Type} [TopologicalSpace Y] (p : Y) : Set Y :=
  ⋃₀ {K : Set Y | IsSubcontinuum K ∧ K ≠ Set.univ ∧ p ∈ K}

theorem main :
    ∀ (Y : Type) [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace Y] [CompactSpace Y]
      [ConnectedSpace Y] [Nontrivial Y], Indecomposable Y →
      ∀ X : Set Y, Dense X → PolishSpace X →
        ∃ p : Y, ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ x ∈ composant p ∧ y ∈ composant p := by
  sorry

end OMA.S_mo_333725
