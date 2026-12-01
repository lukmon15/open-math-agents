import Mathlib

/-!
# Total variation distance between a Poisson and a distribution with known mean/variance

Source: https://mathoverflow.net/questions/108895 (1 October 2012).
Credit: @antigravity

Let `μ` be the Poisson(1) distribution on `ℕ`, and let `ν` be any probability distribution on
`ℕ` whose mean and variance are both `λ > 0`. The question asks whether the total variation
distance `d_TV(μ, ν)` is minimized when `ν` is `Poisson(λ)`.
-/

namespace OMA.S_mo_108895

/-- The probability mass function of `Poisson(lam)` on `ℕ`. -/
noncomputable def poissonPMF (lam : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-lam) * lam ^ k / (k.factorial : ℝ)

/-- `ν : ℕ → ℝ` is a probability distribution on `ℕ` with finite mean and variance both
equal to `lam`. -/
def IsDistWithMoments (ν : ℕ → ℝ) (lam : ℝ) : Prop :=
  (∀ k, 0 ≤ ν k) ∧
  (∑' k : ℕ, ν k = 1) ∧
  Summable (fun k : ℕ => (k : ℝ) * ν k) ∧
  (∑' k : ℕ, (k : ℝ) * ν k = lam) ∧
  Summable (fun k : ℕ => ((k : ℝ) - lam) ^ 2 * ν k) ∧
  (∑' k : ℕ, ((k : ℝ) - lam) ^ 2 * ν k = lam)

/-- Total variation distance between two distributions on `ℕ`. -/
noncomputable def tvDist (μ ν : ℕ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑' k : ℕ, |μ k - ν k|

/-- OP's minimization conjecture: among all distributions `ν` on `ℕ` with mean and variance
equal to `lam > 0`, `Poisson(lam)` minimizes total variation distance to `Poisson(1)`. -/
theorem main : ∀ lam : ℝ, 0 < lam → ∀ ν : ℕ → ℝ, IsDistWithMoments ν lam →
    tvDist (poissonPMF 1) (poissonPMF lam) ≤ tvDist (poissonPMF 1) ν := by
  sorry

end OMA.S_mo_108895
