import Mathlib

/-!
# Norm-attaining operators with values in a 2-dimensional Hilbert space

Source: https://mathoverflow.net/questions/346877
(problem posed by Dirk Werner in the Lviv Scottish Book, Volume 2, page 137)

The question asks: is the set `NA(X, ℓ₂²)` of norm-attaining operators from a Banach
space `X` to the 2-dimensional Hilbert space `ℓ₂²` dense in the Banach space
`L(X, ℓ₂²)` of all bounded linear operators from `X` to `ℓ₂²`?

This statement records only this density question. The source's second question, on the
existence of surjective norm-attaining operators, is a separate question and is not
included. Scalars are taken to be real (the standard reading), and `ℓ₂²` is
`EuclideanSpace ℝ (Fin 2)`. An operator `T` attains its norm when `‖T x‖ = ‖T‖` for some
`x` in the closed unit ball. For nonzero `X` this is the same as attaining it on the
unit sphere.
-/

namespace OMA.S_mo_346877

/-- The set of norm-attaining bounded operators `X → ℓ₂²`. -/
def NormAttaining (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    Set (X →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
  {T | ∃ x : X, ‖x‖ ≤ 1 ∧ ‖T x‖ = ‖T‖}

theorem main : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    Dense (NormAttaining X) := by
  sorry

end OMA.S_mo_346877
