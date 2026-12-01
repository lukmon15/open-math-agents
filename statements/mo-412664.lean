import Mathlib

/-!
# The size of maximal antichain for a given partial order

Source: https://mathoverflow.net/questions/412664
Credit: @zarnab222-dev

On Z_2^n the source orders vectors by their supports {i_1 < ... < i_s} and {j_1 < ... < j_t}:
x precedes y if s <= t and i_{s-k} <= j_{t-k} for all 0 <= k <= s-1. Writing S_n for the largest
size of an antichain (a set of pairwise incomparable vectors), it states: S_n <= binom(n, floor(n/2))
since the partial order in Sperner's theorem is weaker. That bound is stated here for every n.
A vector is identified with its support, a subset of Fin n; `x.orderEmbOfFin rfl` lists the
support increasingly (index 0 is i_1), so i_{s-k} is the entry with index s-1-k. The order is
applied to all vectors, the zero vector included (it then precedes every vector, vacuously); an
antichain is a family whose distinct members are pairwise not related in either direction.
-/

namespace OMA.S_mo_412664

/-- The order of the source on supports: s <= t and i_{s-k} <= j_{t-k} for 0 <= k < s. -/
def prec {n : ℕ} (x y : Finset (Fin n)) : Prop :=
  x.card ≤ y.card ∧ ∀ k : ℕ, ∀ (hx : k < x.card) (hy : k < y.card),
    x.orderEmbOfFin rfl ⟨x.card - 1 - k, by omega⟩ ≤ y.orderEmbOfFin rfl ⟨y.card - 1 - k, by omega⟩

theorem main : ∀ n : ℕ, ∀ A : Finset (Finset (Fin n)),
    IsAntichain prec (A : Set (Finset (Fin n))) → A.card ≤ n.choose (n / 2) := by
  sorry

end OMA.S_mo_412664
