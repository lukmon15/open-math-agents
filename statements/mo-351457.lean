import Mathlib

/-!
# Primes p with gcd(p, S(p)) > 1, where S is the sum of remainders

Source: https://mathoverflow.net/questions/351457
Credit: @zarnab222-dev

This states the initial segment p <= 2161 of an assertion of the source. With the sum of
remainders S(n) = sum_{k=1}^{n} (n mod k), the source states: The sequence of primes p that
satisfy the condition gcd(p, S(p)) > 1 starts as 2, 11, 17, 2161. Stated here: for every
natural number p <= 2161, p is a prime with gcd(p, S(p)) > 1 exactly when p is one of
2, 11, 17, 2161. Here n mod k is the natural-number remainder and gcd is Nat.gcd.
-/

namespace OMA.S_mo_351457

/-- The sum of remainders S(n) = sum over 1 <= k <= n of n mod k. -/
def S (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, n % k

theorem main : ∀ p ≤ 2161,
    (p.Prime ∧ 1 < Nat.gcd p (S p)) ↔ p ∈ ({2, 11, 17, 2161} : Finset ℕ) := by
  sorry

end OMA.S_mo_351457
