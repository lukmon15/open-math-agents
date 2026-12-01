import Mathlib

/-!
# A Mersenne number with prime exponent p has at most p / log p prime factors

Source: https://mathoverflow.net/questions/484064
Credit: @zarnab222-dev

The question asks for upper bounds on the number of divisors of Mersenne numbers
M_n = 2^n - 1 and states: In the case of n prime, it is easy to show that there must be at
most n/log(n) prime factors (not necessarily distinct) of M_n, by an argument using the
geometric mean and the lower bound 2n on a prime divisor. This file states that bound: for
every prime p, the number of prime factors of 2^p - 1 counted with multiplicity
(Mathlib's `ArithmeticFunction.cardFactors`) is at most p / log p, with the natural logarithm.
-/

namespace OMA.S_mo_484064

theorem main : ∀ p : ℕ, p.Prime →
    ((ArithmeticFunction.cardFactors (2 ^ p - 1) : ℕ) : ℝ) ≤ (p : ℝ) / Real.log p := by
  sorry

end OMA.S_mo_484064
