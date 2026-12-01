import Mathlib

/-!
Source: https://mathoverflow.net/questions/491817

Omega is an open subset of R^N with the induced topology and Borel sigma-algebra, and C_c(Omega)
is the space of real compactly supported continuous functions on Omega. B is a real bilinear form
with B(u, v) >= 0 whenever u, v >= 0 pointwise, and B(u, v) = 0 whenever the (closed) supports of u
and v are disjoint; the question is whether B is then integration of u v against a Radon measure,
read as a regular Borel measure on Omega (regular measures are finite on compact sets).
-/

open MeasureTheory CompactlySupported

namespace OMA.S_mo_491817

theorem main : ∀ (N : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin N))), IsOpen Ω →
    ∀ B : C_c(Ω, ℝ) →ₗ[ℝ] C_c(Ω, ℝ) →ₗ[ℝ] ℝ,
      (∀ u v : C_c(Ω, ℝ), (∀ x, 0 ≤ u x) → (∀ x, 0 ≤ v x) → 0 ≤ B u v) →
      (∀ u v : C_c(Ω, ℝ), Disjoint (tsupport u) (tsupport v) → B u v = 0) →
      ∃ μ : Measure Ω, μ.Regular ∧ ∀ u v : C_c(Ω, ℝ), B u v = ∫ x, u x * v x ∂μ := by
  sorry

end OMA.S_mo_491817
