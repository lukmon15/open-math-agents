import Mathlib

/-!
# Derivatives of endpoint values of Schrödinger solutions

Source: https://mathoverflow.net/questions/283077
Credit: @Aryan-Poonacha

Does anybody know if this conjecture is true and has a reference for a proof
of this fact? The conjecture concerns the spectral derivative of
$f(λ)=y₁(λ,1)+αy₂(λ,1)$ when $|f(λ)|<1$. I use a real potential and real
energies. The functions z₁ and z₂ are the spatial derivatives of y₁ and y₂.
The request for a published reference is omitted. The thread had no accepted
answer on 2026-11-29. The answer and proof here are this submission's own.
-/

namespace OMA.S_mo_283077

def SolvesAt (V : ℝ → ℝ) (E : ℝ) (y z : ℝ → ℝ) (x : ℝ) : Prop :=
  HasDerivAt y (z x) x ∧ HasDerivAt z ((V x - E)*y x) x

theorem main : ∀ (V : ℝ → ℝ), Continuous V → Function.Periodic V 1 →
    (∀ x ∈ Set.Ioo (0 : ℝ) (1/2), V (x+1/2) = V (1/2-x)) →
    ∀ (y₁ z₁ y₂ z₂ : ℝ → ℝ → ℝ),
    (∀ E x, SolvesAt V E (y₁ E) (z₁ E) x) →
    (∀ E x, SolvesAt V E (y₂ E) (z₂ E) x) →
    (∀ E, y₁ E 0 = 1 ∧ z₁ E 0 = 0 ∧ y₂ E 0 = 0 ∧ z₂ E 0 = 1) →
    ∀ α E : ℝ, |y₁ E 1 + α*y₂ E 1| < 1 →
      deriv (fun e => y₁ e 1 + α*y₂ e 1) E ≠ 0 := by
  sorry

end OMA.S_mo_283077
