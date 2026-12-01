import Mathlib

/-!
# A075788: conjectured zeros for differences of perfect powers

Source: https://oeis.org/A075788
Credit: @retiredrats

An entry is zero precisely when its index cannot be written as the difference
of two positive perfect powers. At the thirteen indices below, all the zeros
in the data displayed by OEIS are conjectural. The same differences are listed
in A074981. The minimization used to choose a base at nonzero entries does
not affect whether a representation exists.
-/

namespace OMA.S_oeis_a075788

/-- Positions of the zeros in the displayed terms, with the OEIS offset of one. -/
def zeroIndices : Finset ℕ :=
  {6, 14, 34, 42, 50, 58, 62, 66, 70, 78, 82, 86, 90}

/-- No pair of positive perfect powers differs by any of the listed indices. -/
theorem main : ∀ n ∈ zeroIndices, ¬ ∃ r s i j : ℕ,
    0 < r ∧ 0 < s ∧ 1 < i ∧ 1 < j ∧ r ^ i = s ^ j + n := by
  sorry

end OMA.S_oeis_a075788
