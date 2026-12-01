import Mathlib

/-!
# Rational n for which X^3 + Y^3 = n has finitely many, but at least one, rational solution

Source: https://mathoverflow.net/questions/401230
-- Credit: @max-otc

The question asks: "Find all n ∈ ℚ such that X^3 + Y^3 = n has at least one and only
finitely many rational solutions."

Note on the answer: the source asks to find this set and does not state it. The
characterisation below was supplied by the author of this statement file, based on the
classical theory of the curves x^3 + y^3 = n. It is not a claim quoted from the source,
and it is not proved here.

Supplied answer: the n with this property are exactly those of the form a^3 or 2 a^3
with a a nonzero rational. For n = a^3 the expected solutions are (a, 0) and (0, a).
For n = 2 a^3 the expected solution is (a, a). The value n = 0 is excluded because
(t, -t) is a solution for every rational t.

Conventions: a rational solution is an ordered pair (X, Y) in ℚ × ℚ. These are affine
solutions only, so no point at infinity is counted.
-/

namespace OMA.S_mo_401230

/-- The set of rational solutions (X, Y) of X^3 + Y^3 = n. -/
def solutions (n : ℚ) : Set (ℚ × ℚ) := {p | p.1 ^ 3 + p.2 ^ 3 = n}

theorem main : ∀ n : ℚ,
    ((solutions n).Nonempty ∧ (solutions n).Finite) ↔
      ∃ a : ℚ, a ≠ 0 ∧ (n = a ^ 3 ∨ n = 2 * a ^ 3) := by
  sorry

end OMA.S_mo_401230
