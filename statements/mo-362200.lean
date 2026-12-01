import Mathlib

/-!
# Norm identity for a Frechet differentiable weighted-Lipschitz function
Source: https://mathoverflow.net/questions/362200
Credit: @jaredwilder

READING CHOICES:
- E is a real Banach space, v:E->(0,infinity) is continuous and
  uniformly bounded away from zero, and 0<r<=1.
- rho is the infimum of the weighted curve length between endpoints.
  We parameterize curves by C^1 maps on R, restricting them to [0,1].
- The Lipschitz seminorm is the supremum of the difference quotient
  over distinct endpoints; f is assumed rho-Lipschitz so it is finite.
- The derivative norm is the operator norm of the Frechet derivative.
- mu is a Borel probability measure and the weighted distance-to-zero
  function has finite integral (and f is integrable).
- Formula (3) in the source has the absolute value of the integral
  on the left but not on the right. We preserve this asymmetry exactly.
-/

namespace OMA.S_mo_362200

open MeasureTheory

noncomputable def weightedDistance {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (v : E → ℝ) (r : ℝ) (x y : E) : ℝ :=
  sInf {l : ℝ | ∃ c : ℝ → E, ContDiff ℝ 1 c ∧ c 0 = x ∧ c 1 = y ∧
    l = ∫ t in (0:ℝ)..1, (v (c t)) ^ r * ‖deriv c t‖}

noncomputable def lipSeminorm {E : Type} (rho : E → E → ℝ)
    (f : E → ℝ) : ℝ :=
  sSup {s : ℝ | ∃ x y : E, x ≠ y ∧
    s = |f x - f y| / rho x y}

noncomputable def derivSeminorm {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (v : E → ℝ) (r : ℝ) (f : E → ℝ) : ℝ :=
  sSup {s : ℝ | ∃ x : E, s = ‖fderiv ℝ f x‖ / (v x) ^ r}

/-- The proposed equality between the weighted Lipschitz norm and
the derivative supremum plus the (unsigned) mean of f. -/
theorem main :
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
      (v : E → ℝ) (r : ℝ) (μ : Measure E) [IsProbabilityMeasure μ]
      (f : E → ℝ),
    Continuous v →
    (∃ a : ℝ, 0 < a ∧ ∀ x, a ≤ v x) →
    0 < r → r ≤ 1 →
    Integrable (fun x => weightedDistance v r x 0) μ →
    Integrable f μ →
    Differentiable ℝ f →
    (∃ C : ℝ, 0 ≤ C ∧
      ∀ x y : E, |f x - f y| ≤ C * weightedDistance v r x y) →
    |∫ x, f x ∂μ| + lipSeminorm (weightedDistance v r) f =
      derivSeminorm v r f + ∫ x, f x ∂μ := by
  sorry

end OMA.S_mo_362200
