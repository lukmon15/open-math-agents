import Mathlib

/-!
# Coupled one-dimensional Allen-Cahn system

Source: https://mathoverflow.net/questions/435068
Credit: @Aryan-Poonacha

Can we find the sign of the spatial derivative of the linearized solution
at minus one? I take the positive interior branch specified in the question.
The derivatives at the endpoints are relative to the closed interval.
There are no additional asks. The source had no accepted answer on
2026-11-29. The answer and proof here are this submission's own.
-/

namespace OMA.S_mo_435068

theorem main : ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
    ∀ (u du v dv : ℝ → ℝ),
      u (-1) = 0 → u 1 = 0 → v (-1) = -1 → v 1 = 0 →
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < u x) →
      (∀ x ∈ Set.Icc (-1 : ℝ) 1,
        HasDerivWithinAt u (du x) (Set.Icc (-1 : ℝ) 1) x ∧
        HasDerivWithinAt du (u x * (u x^2-1)/ε^2) (Set.Icc (-1 : ℝ) 1) x ∧
        HasDerivWithinAt v (dv x) (Set.Icc (-1 : ℝ) 1) x ∧
        HasDerivWithinAt dv ((3*u x^2-1)*v x/ε^2) (Set.Icc (-1 : ℝ) 1) x) →
      dv (-1) < 0 := by
  sorry

end OMA.S_mo_435068
