import Mathlib

/-!
# Sums of two Ramanujan primes

OEIS A204814 counts unordered representations of twice the index as a sum of
two Ramanujan primes. T. D. Noe asks whether any zeros occur beyond the first
10,000 terms, with indices starting at 1. We state the answer that there are
no further zeros. Equal summands are allowed, as in the example 29 + 29.

Sources: https://oeis.org/A204814 and https://arxiv.org/abs/0907.5232
Credit: @CBaquero
-/

namespace OMA.S_oeis_a204814

/-- A Ramanujan prime is the first threshold from which every interval
`(x/2, x]` contains at least `k` primes, for some positive rank `k`.
Integer endpoints suffice since the two prime counts are constant between
consecutive integers. -/
def IsRamanujanPrime (p : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ IsLeast
    {t : ℕ | ∀ x : ℕ, t ≤ x → k ≤ Nat.primeCounting x - Nat.primeCounting (x / 2)} p

/-- Every term after the first 10,000 has at least one unordered representation. -/
theorem main : ∀ n : ℕ, 10000 < n →
    ∃ p q : ℕ, p ≤ q ∧ IsRamanujanPrime p ∧ IsRamanujanPrime q ∧ p + q = 2 * n := by
  sorry

end OMA.S_oeis_a204814
