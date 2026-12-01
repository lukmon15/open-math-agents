import Mathlib.Analysis.Fourier.LpSpace

/-!
# Almost-everywhere Fourier inversion over expanding balls

Source: Brozovic, https://mathoverflow.net/questions/346745
Credit: @ijohanne

The index `m` runs over the sequence of truncations in the question. The
transform is the Plancherel transform of a complex-valued square-integrable
function. The positive exponential in the integral is the inverse Fourier
kernel for Mathlib's normalization.
-/

namespace OMA.S_mo_346745

open Filter MeasureTheory
open scoped FourierTransform RealInnerProductSpace Topology

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Integrate the Fourier transform against the inverse kernel over the ball of radius `m`. -/
noncomputable def partialInverse {n : ℕ} (f : Lp ℂ 2 (volume : Measure (Space n)))
    (m : ℕ) (y : Space n) : ℂ :=
  ∫ x in Metric.closedBall (0 : Space n) (m : ℝ),
    (𝓕 f) x * Complex.exp (↑(2 * Real.pi * inner ℝ x y) * Complex.I)

/-- The full sequence of spherical partial inverse integrals recovers `f` almost everywhere. -/
theorem main :
    ∀ (n : ℕ) (f : Lp ℂ 2 (volume : Measure (Space n))),
      ∀ᵐ y ∂volume, Tendsto (fun m => partialInverse f m y) atTop (𝓝 (f y)) := by
  sorry

end OMA.S_mo_346745
