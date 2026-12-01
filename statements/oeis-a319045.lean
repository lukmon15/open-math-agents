import Mathlib

/-!
# A319045: long runs of consecutive odd numbers with exactly 12 divisors

Source: https://oeis.org/A319045
Credit: @trnorga

`a(n)` (A319045, offset 1) is the length of the longest run of consecutive odd numbers having
exactly `n` divisors; its first terms are `a(1) = 1, a(2) = 3, a(3) = 1, a(4) = 8, a(5) = 1,
a(6) = 8, a(7) = 1, a(8) = 17, a(9) = 1`. Since a number with an odd number of divisors is a
square and no two odd squares are consecutive odd numbers, `a(n) = 1` for every odd `n`.

The entry records the following for `n = 12` (David Wasserman, May 04 2019):

  `14 <= a(12) <= 59. Dickson's conjecture implies a(12) >= 39. Schinzel's Hypothesis H implies
   a(12) >= 41.`

So `14 <= a(12) <= 59` is proved, and the open question is where in `[14, 59]` the value `a(12)`
lies. The sharpest concrete assertion the entry records is `a(12) >= 39`, a consequence of
Dickson's prime-tuples conjecture quoted there; since Dickson's conjecture is not proved, the
unconditional assertion `a(12) >= 39` is itself open, and `main` states exactly that: there are
39 consecutive odd numbers each having exactly 12 divisors. (Schinzel's Hypothesis H would give
41; only the single claim 39 is stated.) The remaining data in the entry are bounds rather than
conjectures, e.g. `7 <= a(10) <= 8`.

`oddRun n k` below says that some `k` consecutive odd numbers all have exactly `n` divisors, i.e.
that `a(n) >= k`. The definition was checked against the entry's own example for `a(8) = 17`: the
17 consecutive odd numbers starting at `237805775327` each have exactly 8 divisors, while the odd
numbers immediately before and after that block have 36 divisors, exactly as the entry's argument
requires. Brute force over odd numbers below `2 * 10^6` reproduces `a(1) = 1, a(2) = 3, a(3) = 1,
a(4) = 8, a(5) = 1, a(7) = 1, a(9) = 1` and gives the lower bounds `a(6) >= 4`, `a(8) >= 10`,
consistent with the entry's `a(6) = 8` and `a(8) = 17` (whose optimal runs are far larger than
that range).
-/

namespace OMA.S_oeis_a319045

/-- `oddRun n k`: there is a run of `k` consecutive odd numbers each of which has exactly `n`
positive divisors; this is the assertion `a(n) >= k` for A319045. -/
def oddRun (n k : ℕ) : Prop :=
  ∃ s : ℕ, Odd s ∧ ∀ i : ℕ, i < k → (s + 2 * i).divisors.card = n

/-- `a(12) >= 39`: there are 39 consecutive odd numbers each having exactly 12 divisors. The
entry records this as a consequence of Dickson's conjecture, with the proved bounds
`14 <= a(12) <= 59`; stated here unconditionally, as the open claim it currently is. -/
theorem main : oddRun 12 39 := by
  sorry

end OMA.S_oeis_a319045
