import Mathlib

/-!
# OEIS A002126

Source: https://oeis.org/A002126
Credit: @JensFred

For each n ≥ 0, count ordered pairs (p,q) of primes or zero with p + q = n.
The generating function is a square, matching the ordered-pair convention.
-/

namespace OMA.S_oeis_a002126

def IsA002126 (a : ℕ → ℕ) : Prop :=
  ∀ n : ℕ,
    a n =
      ((Finset.range (n + 1)).filter fun p =>
        (Nat.Prime p ∨ p = 0) ∧ (Nat.Prime (n - p) ∨ n - p = 0)).card

theorem main : ∃! a : ℕ → ℕ, IsA002126 a := by
  sorry

end OMA.S_oeis_a002126
