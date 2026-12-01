import Mathlib

/-!
# The Moebius transform of the harmonic numbers as a gcd sum

Source: https://mathoverflow.net/questions/452076

The question defines `a(n) = sum_{d | n} d mu(d)` (the Dirichlet inverse of the Euler totient
function) and the matrix `T(n,k) = a(gcd(n,k))`, and states (its equation (4)):

  The Moebius transform of the Harmonic numbers is then:
  `sum_{d | n} mu(d) H_{n/d} = sum_{k=1}^{n} T(n,k)/k`.

It then asks about the asymptotic behaviour of partial sums of a signed variant (its
equation (9)), which is a numerical conjecture and is not formalized here.

`main` formalizes equation (4): for every integer `n >= 1`,
`sum_{d | n} mu(d) H_{n/d} = sum_{k=1}^{n} a(gcd(n,k))/k`, with `H_m = sum_{i=1}^{m} 1/i`.
A disproof would exhibit some `n >= 1` for which the two sides differ.

Formalization notes:
* `a n` is `sum_{d in n.divisors} d * mu(d)` in `ℤ`, with `mu` the Moebius function
  `ArithmeticFunction.moebius`; this is the question's definition (1).
* `H m` is the harmonic number `sum_{i = 1}^{m} 1/i` in `ℚ` (so `H 0 = 0`, never used here
  since `n / d >= 1` for `d | n`, `n >= 1`).
* `n / d` is natural-number division, exact because `d | n`.
* `n` ranges over positive integers, as the divisor sums in the question require.
-/

namespace OMA.S_mo_452076

open ArithmeticFunction

/-- `a(n) = sum_{d | n} d mu(d)`. -/
def a (n : ℕ) : ℤ := ∑ d ∈ n.divisors, (d : ℤ) * moebius d

/-- The harmonic number `H_m = sum_{i=1}^{m} 1/i`. -/
def H (m : ℕ) : ℚ := ∑ i ∈ Finset.Icc 1 m, (1 : ℚ) / i

theorem main : ∀ n : ℕ, 1 ≤ n →
    ∑ d ∈ n.divisors, (moebius d : ℚ) * H (n / d) =
      ∑ k ∈ Finset.Icc 1 n, (a (Nat.gcd n k) : ℚ) / k := by
  sorry

end OMA.S_mo_452076
