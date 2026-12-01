import Mathlib

/-!
# A187779 and first occurrences of prime gaps

Source: https://oeis.org/A187779
Credit: @retiredrats

The OEIS comment asks whether every gap of size 1 or of positive even size
occurs between consecutive primes. Its parameter starts at one half, giving
size 1, and then runs through the positive integers. `Nat.nth` indexes the
primes starting at zero, so the pair with index zero is (2, 3).
-/

namespace OMA.S_oeis_a187779

/-- Each of the specified gap sizes occurs at least once. -/
theorem main : ∀ d : ℕ, (d = 1 ∨ (0 < d ∧ Even d)) →
    ∃ n : ℕ, Nat.nth Nat.Prime (n + 1) = Nat.nth Nat.Prime n + d := by
  sorry

end OMA.S_oeis_a187779
