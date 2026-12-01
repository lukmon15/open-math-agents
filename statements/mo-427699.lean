import Mathlib

/-!
# MathOverflow 427699: Fréchet differentiable non-reflexive Banach spaces

Source: https://mathoverflow.net/questions/427699
Credit: @YevhenDiachenko0

The question: if the norm of a Banach space `X` is Fréchet differentiable, does it follow that `X` is
reflexive (and if not, can one construct a non-reflexive `X` with Fréchet differentiable norm)?
Conventions: `X` is a real Banach space; the norm is Fréchet differentiable means, as usual, that
`y ↦ ‖y‖` is Fréchet differentiable at every nonzero point (no norm is differentiable at `0`);
Mathlib's `DifferentiableAt` is Fréchet differentiability. Reflexive means that the canonical map
`NormedSpace.inclusionInDoubleDual` of `X` into its bidual is surjective. `main` states the
implication asked about; a refutation exhibits a non-reflexive space with Fréchet differentiable norm.
-/

namespace OMA.S_mo_427699

theorem main : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    (∀ x : X, x ≠ 0 → DifferentiableAt ℝ (fun y : X => ‖y‖) x) →
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) := by
  sorry

end OMA.S_mo_427699
