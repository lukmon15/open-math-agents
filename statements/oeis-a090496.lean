import Mathlib

/-!
# A090496: Bernoulli-numerator quotients; indices yielding a prime form an arithmetic progression

Sequence A090496: for n ≥ 1, let r(n) = num(B(2n)/(2n)) / num(B(2n)/(2n·(2n-1))),
the ratio of the numerators of the two Bernoulli quotients, taken at those n
where the ratio exceeds 1. First values: 37, 103, 37, 59, 131, 37, 67, 37, 283, ...

Equivalently (OEIS comment), r(n) = gcd(|num(B(2n)/(2n))|, 2n-1): writing
B(2n)/(2n) = a/b in lowest terms, the second numerator is a/gcd(a, 2n-1), so the
ratio is gcd(a, 2n-1). This is the definition used below, with `q n` for r(n)
(at all n, not just those with r(n) > 1).

Conjecture (Roland Bacher, Feb 2004): all indices n yielding a given prime p
form an arithmetic progression of step ((p-1)/2)·p. E.g. the indices with
q n = 37 are 574, 1240, 1906, ... (step 666 = 18·37), and those with q n = 59
are 1269, 2980, ... (step 1711 = 28·59).

Note on the reading: the indices yielding p do NOT exhaust the progression —
e.g. n = 136438 = 574 + 666·204 lies in the 37-progression but yields the
composite quotient 37·59 (T. D. Noe, Feb 2004: "composite quotients imply there
are missing terms in the arithmetic progression"). So the statement is the
subset form: every index yielding p lies in one progression of the stated step.

Verified numerically: r(n) = gcd(|num(B(2n)/(2n))|, 2n-1) for all n ≤ 1300;
quotients > 1 occur at (n, r) = (574, 37), (1185, 103), (1240, 37), (1269, 59),
matching the OEIS first terms 37, 103, 37, 59; the 37-indices differ by 666.

Source: https://oeis.org/A090496
Formalization: @ComblocMarket
-/

namespace OMA.S_oeis_a090496

/-- |numerator of B(2n)/(2n)|, i.e. OEIS A001067(n). -/
def N1 (n : ℕ) : ℕ := ((bernoulli (2 * n) / (2 * n : ℚ)).num).natAbs

/-- The quotient r(n) = gcd(|num(B(2n)/(2n))|, 2n-1). -/
def q (n : ℕ) : ℕ := Nat.gcd (N1 n) (2 * n - 1)

/-- `a n` is the n-th quotient exceeding 1, in OEIS 1-indexing. -/
noncomputable def a (n : ℕ) : ℕ := q (Nat.nth (fun m => 1 < q m) (n - 1))

/-- Bacher's conjecture: the indices yielding a prime p lie in a single arithmetic
progression of step ((p-1)/2)·p. -/
theorem main : ∀ p : ℕ, p.Prime → ∃ n₀ : ℕ, ∀ n : ℕ, q n = p →
    ∃ k : ℕ, n = n₀ + p * ((p - 1) / 2) * k := by
  sorry

end OMA.S_oeis_a090496
