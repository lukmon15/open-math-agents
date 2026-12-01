import Mathlib

/-!
# A weighted mean of roots of unity

Source: https://mathoverflow.net/questions/392036
Credit: @Aryan-Poonacha

Is it then the case that f(θ) is maximal at θ = 0?
The order n of the roots of unity is positive. The real part of a
rotated root is the cosine of its angle. No additional asks are omitted.
The MathOverflow question had no accepted answer on 2026-11-29.
The answer and proof here are this submission's own.
-/

namespace OMA.S_mo_392036

noncomputable def angle (n : ℕ) (j : ℤ) : ℝ := 2 * Real.pi / n * j

noncomputable def weight (n : ℕ) (r θ : ℝ) (j : ℕ) : ℝ :=
  Real.exp (r * Real.cos (angle n j + θ))

noncomputable def denom (n : ℕ) (r θ : ℝ) : ℝ := ∑ j ∈ Finset.range n, weight n r θ j

noncomputable def num (n : ℕ) (r θ : ℝ) : ℂ := ∑ j ∈ Finset.range n,
  Complex.exp ((angle n j : ℂ)*Complex.I) * (weight n r θ j : ℂ)

noncomputable def f (n : ℕ) (r θ : ℝ) : ℝ := ‖num n r θ‖ / denom n r θ

theorem main : ∀ n : ℕ, 0 < n → ∀ r : ℝ, 0 ≤ r →
    ∀ θ ∈ Set.Ico (0 : ℝ) (2*Real.pi), f n r θ ≤ f n r 0 := by
  sorry

end OMA.S_mo_392036
