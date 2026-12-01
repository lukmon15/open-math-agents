import Mathlib

open scoped BigOperators

namespace OMA.S_oeis_a380038

/-- A010815 as given by the generalized pentagonal numbers. -/
noncomputable def pentagonalCoefficient (n : ℕ) : ℤ := by
  classical
  exact if h : ∃ m : ℤ, m * (3 * m + 1) / 2 = n then
    (-1 : ℤ) ^ (Classical.choose h).natAbs
  else 0

/-- The triangle for an arbitrary initializing column at positive indices. -/
def entry (col : ℕ → ℤ) (n k : ℕ) : ℤ :=
  if k = 0 then
    if n = 0 then 1 else col (n - 1)
  else if n < k then 0
  else entry col (n - k) k - entry col (n - k + 1) (k - 1)
termination_by n + k
decreasing_by all_goals omega

def rowNorm (col : ℕ → ℤ) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), (entry col n k).natAbs

/-- The given column eventually minimizes the sum of absolute values
among initializing columns. -/
theorem main : ∃ N : ℕ, ∀ n ≥ N, ∀ col : ℕ → ℤ,
    rowNorm pentagonalCoefficient n ≤ rowNorm col n := by
  sorry

end OMA.S_oeis_a380038
