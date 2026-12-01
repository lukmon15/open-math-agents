/-
A convex analysis theorem improvement

Source: https://mathoverflow.net/questions/200668
Credit: @xor2k

The post: 'John's theorem states that to any full-dimensional symmetric convex set K ⊆ R^n and any
Ellipsoid E ⊆ R^n that is centered at origin, there exists an invertible linear map T so that
E ⊆ T(K) ⊆ sqrt(n) E. Is the sqrt(n) quantity sharp or could it be improved? Is there special
useful scenarios an improvement could be made?'

Reading choices.
* The claim stated is the first question, answered by 'sharp': in every dimension n there is a
  full-dimensional symmetric convex set K (here moreover compact, a convex body) such that for
  every ellipsoid E centred at the origin, every invertible linear T and every factor c ≥ 0 with
  E ⊆ T(K) ⊆ c E one has sqrt(n) ≤ c. So the constant sqrt(n) of John's theorem cannot be replaced
  by any smaller one that works for all K, not even for a single ellipsoid E.
* R^n is EuclideanSpace ℝ (Fin n). An ellipsoid centred at the origin is the image of the closed
  Euclidean unit ball under an invertible linear map S; c E is the pointwise dilation c • E.
* 'symmetric' means x ∈ K → -x ∈ K; 'full-dimensional' means nonempty interior.
* The factor c is taken nonnegative (for negative c the set c • E equals |c| • E by symmetry).
* The last sentence of the post ('special useful scenarios') is not a precise claim and is not
  stated.
* The dump of the page (April 2024) contains no answers; later answers were not available.
-/
import Mathlib

namespace OMA.S_mo_200668

open scoped Pointwise

/-- The constant `√n` in John's theorem for symmetric convex bodies is sharp. -/
theorem main :
    ∀ n : ℕ, ∃ K : Set (EuclideanSpace ℝ (Fin n)),
      Convex ℝ K ∧ (∀ x ∈ K, -x ∈ K) ∧ IsCompact K ∧ (interior K).Nonempty ∧
      ∀ (S T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (c : ℝ), 0 ≤ c →
        S '' Metric.closedBall 0 1 ⊆ T '' K →
        T '' K ⊆ c • (S '' Metric.closedBall 0 1) →
        Real.sqrt n ≤ c := by
  sorry

end OMA.S_mo_200668
