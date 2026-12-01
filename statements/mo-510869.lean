import Mathlib

/-!
# Three nonsquares with a square product in a rational cubic equation

Source: https://mathoverflow.net/questions/510869
Credit: @SwetoFill
-/

namespace OMA.S_mo_510869

/-- The third question in the source asks for a rational triple whose product is a square
even though all three coordinates are nonsquares. -/
theorem main : ∃ x y z : ℚ, x ≠ z ∧ x ≠ 1 ∧ x ^ 3 + y ^ 3 = z ^ 3 + 1 ∧
    IsSquare (x * y * z) ∧ ¬ IsSquare x ∧ ¬ IsSquare y ∧ ¬ IsSquare z := by
  sorry

end OMA.S_mo_510869
