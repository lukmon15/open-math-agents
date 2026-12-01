import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Ordering the Fourier transforms of power exponential densities

Source: Tanya Vladi, https://mathoverflow.net/questions/444467
Credit: @ijohanne

The densities are real and even, so their Fourier transforms are real.
Mathlib measures frequency in cycles per unit. As the comparison ranges over
every real frequency, it also gives the comparison in angular frequency.
-/

namespace OMA.S_mo_444467

open scoped FourierTransform

/-- The power exponential density with the two gamma factors in the source. -/
noncomputable def density (α x : ℝ) : ℝ :=
  let φ₁ := α / 2 * (Real.sqrt (Real.Gamma (3 / α)) / Real.Gamma (1 / α) ^ (3 / 2 : ℝ))
  let φ₂ := (Real.Gamma (1 / α) / Real.Gamma (3 / α)) ^ (α / 2)
  φ₁ * Real.exp (-(|x| ^ α) / φ₂)

/-- The real value of the Fourier transform of the even density at frequency `ω`. -/
noncomputable def transform (α ω : ℝ) : ℝ :=
  (𝓕 (fun x : ℝ => (density α x : ℂ)) ω).re

/-- At each frequency the transform decreases weakly as the shape ranges from zero to two. -/
theorem main :
    ∀ α₁ α₂ : ℝ, 0 < α₁ → α₁ ≤ α₂ → α₂ ≤ 2 →
      ∀ ω : ℝ, transform α₂ ω ≤ transform α₁ ω := by
  sorry

end OMA.S_mo_444467
