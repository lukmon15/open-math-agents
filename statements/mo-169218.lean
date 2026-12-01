import Mathlib

/-!
# On the comparison of Egyptian fractions of two kinds

Source: https://mathoverflow.net/questions/169218
Credit: @zarnab222-dev

The source considers S(n), the set of n-tuples of positive integers a_1 <= a_2 <= ... <= a_n with
1/a_1 + ... + 1/a_n = 1, lists S(3) = {(3,3,3), (2,3,6), (2,4,4)}, so |S(3)| = 3, and states that
similarly |S(4)| = 14. These two values are stated here. Tuples are modelled as nested pairs of
natural numbers with the first entry positive (positivity of the others follows from the order),
and the reciprocal sum is computed in the rationals. Cardinalities are Set.ncard.
-/

namespace OMA.S_mo_169218

/-- S(3): positive a <= b <= c with 1/a + 1/b + 1/c = 1. -/
def S3 : Set (ℕ × ℕ × ℕ) :=
  {t | 0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
    (1 : ℚ) / t.1 + 1 / t.2.1 + 1 / t.2.2 = 1}

/-- S(4): positive a <= b <= c <= d with 1/a + 1/b + 1/c + 1/d = 1. -/
def S4 : Set (ℕ × ℕ × ℕ × ℕ) :=
  {t | 0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ t.2.2.2 ∧
    (1 : ℚ) / t.1 + 1 / t.2.1 + 1 / t.2.2.1 + 1 / t.2.2.2 = 1}

theorem main : S3.ncard = 3 ∧ S4.ncard = 14 := by
  sorry

end OMA.S_mo_169218
