import Mathlib

/-!
# A337300: Partial sums of the geometric Connell sequence A049039.

Source: https://oeis.org/A337300
Credit: @KJWho

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a337300

/-- The closed form given on the source page for A337300.  Here `Nat.log 2 n`
    is `floor(log_2 n)`, denoted `k` in the source formula. -/
def a (n : ℕ) : ℕ :=
  let k := Nat.log 2 n
  n ^ 2 - k * (n + 1) + 2 * (2 ^ k - 1)

/-- A list of symbols from `Fin n` which uses every symbol exactly once. -/
def IsPermutation (p : List (Fin n)) : Prop :=
  p.Nodup ∧ p.length = n

/-- A list contains every permutation of `Fin n` as a subsequence. -/
def ContainsAllPermutations (s : List (Fin n)) : Prop :=
  ∀ p : List (Fin n), IsPermutation p → p.Sublist s

/-- A062714: the least length of a sequence containing every permutation
    of `1..n` as a subsequence. -/
noncomputable def shortestSuperPatternLength (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ s : List (Fin n), s.length = m ∧ ContainsAllPermutations s}

/-- The source states that `a(n)` is Newey's "more complicated" conjectured
    length of the shortest sequence containing all permutations of `1..n`,
    that it agrees with A062714 for `n ≤ 7`, and that it disagrees at `n = 8`. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → n ≤ 7 → a n = shortestSuperPatternLength n) ∧
      a 8 ≠ shortestSuperPatternLength 8 := by
  sorry

end OMA.S_oeis_a337300
