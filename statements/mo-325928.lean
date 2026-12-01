import Mathlib

open Filter

namespace OMA.S_mo_325928

/-- Homogeneity ignores the diagonal, since the coloring is of two-element
subsets rather than ordered pairs with repetition. -/
def HasHomogeneousMember (U : Ultrafilter ℕ) (c : ℕ → ℕ → Bool) : Prop :=
  ∃ S : Set ℕ, S ∈ U.toFilter ∧ ∃ b : Bool,
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y = b

/-- MathOverflow 325928, Problem 1. Is every free ultrafilter on the natural
numbers that is Ramsey for distance colorings also Ramsey for arbitrary
two-colorings of unordered pairs? -/
theorem main :
    ∀ U : Ultrafilter ℕ, U.toFilter ≤ cofinite →
      (∀ χ : ℕ → Bool, HasHomogeneousMember U (fun x y => χ (Nat.dist x y))) →
      ∀ c : ℕ → ℕ → Bool, (∀ x y, c x y = c y x) → HasHomogeneousMember U c := by
  sorry

end OMA.S_mo_325928
