import Mathlib

/-!
# A389117: Decimal expansion of the sum of the distinct entries of 1/A055204(n)^(1/2).

Source: https://oeis.org/A389117
Credit: @rantech-za

The conjecture in the entry (see also Erdős problem #374): the number of elements of A388851
up to x is asymptotic to C * x^(1/2), where C = A389117 = 3.70975123... is the sum of
1/sqrt(s) over the distinct values s of A055204 (the squarefree part of n!).

* `squarefreeFactorialParts` is the set of distinct values of A055204(n), n >= 1: the
  squarefree s with n! = s * k^2 for some k (the squarefree part of n! is the unique such s).
* `C` is the sum of 1/sqrt(s) over that set.
* `IsA388851 c` says that a! * b! * c! is a perfect square for some 1 <= a < b < c
  (the name of A388851).
* `count x` is the number of terms of A388851 that are at most x.
-/

namespace OMA.S_oeis_a389117

open Classical

/-- The distinct values of A055204(n) = squarefree part of n!, for n >= 1. -/
def squarefreeFactorialParts : Set ℕ :=
  {s : ℕ | Squarefree s ∧ ∃ n : ℕ, 1 ≤ n ∧ ∃ k : ℕ, n.factorial = s * k ^ 2}

/-- A389117: the sum of the distinct entries of 1/A055204(n)^(1/2). -/
noncomputable def C : ℝ :=
  ∑' s : squarefreeFactorialParts, 1 / Real.sqrt (s : ℝ)

/-- Membership in A388851: a! * b! * c! is a perfect square for some 1 <= a < b < c. -/
def IsA388851 (c : ℕ) : Prop :=
  ∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ b < c ∧
    IsSquare (a.factorial * b.factorial * c.factorial)

/-- The number of elements of A388851 up to x. -/
noncomputable def count (x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter IsA388851).card

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun x : ℕ => (count x : ℝ))
      (fun x : ℕ => C * Real.sqrt (x : ℝ)) := by
  sorry

end OMA.S_oeis_a389117
