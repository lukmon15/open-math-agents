import Mathlib

/-!
The derivatives of (X+1)^m(X−1)^m are Jacobi polynomials with equal
parameters, up to a scalar and, for derivative orders below m, a power of
X²−1. In particular, for m = nd/2 and derivative order n(d−1) at d ≥ 2,
the roots are those of the degree-n Jacobi polynomial with both parameters
equal to n(d−1)−m. The definition uses the explicit binomial sum, scaled
by 2 to the power of its degree.

Source: https://mathoverflow.net/questions/489033
-/

namespace OMA.S_mo_489033

open Polynomial

noncomputable def seed (m : ℕ) : Polynomial ℝ :=
  (X - C 1) ^ m * (X - C (-1)) ^ m

noncomputable def jacobiScaled (n a : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    ((n + a).choose k * (n + a).choose (n - k)) •
      ((X - C 1) ^ k * (X - C (-1)) ^ (n - k))

theorem main :
    (∀ n a : ℕ, derivative^[n] (seed (n + a)) =
      n.factorial • (((X - C (1 : ℝ)) * (X - C (-1))) ^ a * jacobiScaled n a)) ∧
    (∀ n a : ℕ, derivative^[n + 2 * a] (seed (n + a)) =
      (n + 2 * a).factorial • jacobiScaled n a ∧
      ∀ x : ℝ, (derivative^[n + 2 * a] (seed (n + a))).IsRoot x ↔
        (jacobiScaled n a).IsRoot x) := by sorry

end OMA.S_mo_489033
