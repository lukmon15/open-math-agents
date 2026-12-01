import Mathlib

/-!
# Primes with a given multiplicative order of 2

Source: https://mathoverflow.net/questions/316151

Question (MathOverflow 316151). Let `q` be a prime and `k = ord_q 2`, the multiplicative order of
`2` modulo `q`. Is there a known upper bound (a function of `k`) for the number of primes `p`
with `k = ord_p 2`?

`main` states the bound: for every `k ≥ 1`, the set of primes `p` whose multiplicative order of
`2` modulo `p` equals `k` has at most `k` elements (in particular it is finite).
-/

namespace OMA.S_mo_316151

/-- For `k ≥ 1`, at most `k` primes `p` satisfy `ord_p 2 = k`. -/
theorem main : ∀ k : ℕ, 0 < k →
    {p : ℕ | p.Prime ∧ orderOf (2 : ZMod p) = k}.ncard ≤ k := by
  sorry

end OMA.S_mo_316151
