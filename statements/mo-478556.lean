import Mathlib

/-!
# Infinitely many representations as a sum of four cubes

Source: https://mathoverflow.net/questions/478556
Credit: @SwetoFill
-/

namespace OMA.S_mo_478556

/-- If an integer has one representation by four integer cubes, then it has infinitely
many. Counting ordered quadruples gives the same infinitude criterion as counting up to
permutation, since there are at most 24 orderings of each representation. -/
theorem main : ∀ k : ℤ,
    (∃ x : Fin 4 → ℤ, (∑ i, x i ^ 3) = k) →
      {x : Fin 4 → ℤ | (∑ i, x i ^ 3) = k}.Infinite := by
  sorry

end OMA.S_mo_478556
