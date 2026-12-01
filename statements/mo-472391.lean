import Mathlib

open MeasureTheory

namespace OMA.S_mo_472391

abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- MathOverflow 472391. On an open set the operator norm of the Fréchet
derivative equals the Euclidean norm of the gradient. Is its essential
supremum the same for k-dimensional and n-dimensional Hausdorff measure? -/
theorem main :
    ∀ (n : ℕ) (k : ℝ), 0 ≤ k → k < (n : ℝ) →
      ∀ (Ω : Set (Euclidean n)) (f : Euclidean n → ℝ),
        IsOpen Ω → ContinuousOn f Ω →
        (∀ᵐ x ∂((Measure.hausdorffMeasure k).restrict Ω), DifferentiableAt ℝ f x) →
        eLpNormEssSup (fderiv ℝ f) ((Measure.hausdorffMeasure k).restrict Ω) =
          eLpNormEssSup (fderiv ℝ f) ((Measure.hausdorffMeasure (n : ℝ)).restrict Ω) := by
  sorry

end OMA.S_mo_472391
