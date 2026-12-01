import Mathlib

/-!
# MO 178013: Approximating the action of the U(N) exponential map

Given a dimension `N ≥ 2`, an order `M ≥ 1`, an `N × N` skew-Hermitian complex matrix `H`
(`H.conjTranspose = -H`), and a unit vector `x₀ : EuclideanSpace ℂ (Fin N)` (`‖x₀‖ = 1`), does there exist a
smooth curve `γ : ℝ → EuclideanSpace ℂ (Fin N)` lying on the unit sphere (`∀ t, ‖γ t‖ = 1`)
whose derivatives at `0` satisfy `γ^{(k)}(0) = H^k x₀` for `k ≤ M` and `γ^{(k)}(0) = 0` for
`k > M`?
-/

namespace OMA.S_mo_178013

/-- A skew-Hermitian matrix `H` and unit vector `x₀` admit a smooth spherical curve matching
`H^k x₀` up to order `M` and having zero higher derivatives at `0`. -/
theorem main :
    ∀ (N M : ℕ), 2 ≤ N → 1 ≤ M →
      ∀ (H : Matrix (Fin N) (Fin N) ℂ), H.conjTranspose = -H →
      ∀ (x₀ : EuclideanSpace ℂ (Fin N)), ‖x₀‖ = 1 →
      ∃ γ : ℝ → EuclideanSpace ℂ (Fin N),
        ContDiff ℝ ⊤ γ ∧
        (∀ t : ℝ, ‖γ t‖ = 1) ∧
        (∀ k : ℕ, k ≤ M →
          iteratedDeriv k γ 0 = WithLp.toLp 2 ((H ^ k).mulVec x₀.ofLp)) ∧
        (∀ k : ℕ, M < k → iteratedDeriv k γ 0 = 0) := by
  sorry

end OMA.S_mo_178013
