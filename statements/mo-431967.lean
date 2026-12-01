import Mathlib

/-!
# A lower bound for a rapidly growing integral

For the special interval [0,1] in the question, a continuous nonnegative
function f satisfies the stated uniform lower bound for every x ≥ 0. In
particular, if its integral is positive, these integrals cannot tend to zero.
The theorem proves the lower bound and makes no claim about signed f.

Source: https://mathoverflow.net/questions/431967
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_431967

theorem main : ∀ f : ℝ → ℝ, Continuous f →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t) → ∀ x : ℝ, 0 ≤ x →
    Real.exp 1 * (∫ t : ℝ in 0..1, f t) ≤
      ∫ t : ℝ in 0..1, f t * Real.exp (Real.exp (x * t)) := by sorry

end OMA.S_mo_431967