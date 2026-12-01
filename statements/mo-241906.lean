import Mathlib

/-!
Source: https://mathoverflow.net/questions/241906

For a standard Gaussian measure on R^n and p in [1, infinity], the question asks whether
lim_{eps -> 0+} gamma(A^eps_p minus A) / eps (closed eps-neighbourhood for the l_p distance) always
equals the integral of the Gaussian density over the boundary of A against the standard surface
measure. We state the main yes/no question: for every n >= 1, every p in [1, infinity] and every
sufficiently regular A, read as a closed convex set with nonempty interior (convexity is one of the
two regularity conditions named in the question), the limit exists and equals the surface integral.
The surface measure is the (n - 1)-dimensional Hausdorff measure with its usual normalisation. The
follow-up (for which p and which A the equivalence holds) is not part of this statement.
-/

open MeasureTheory Filter Topology ENNReal

namespace OMA.S_mo_241906

/-- The density `φ` of the standard Gaussian measure `N(0, I_n)` on `ℝⁿ`. -/
noncomputable def gaussDensity (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)

/-- The `ℓ_p` distance between two points of `ℝⁿ`, for `p ∈ [1, ∞]`. -/
noncomputable def lpDist (p : ℝ≥0∞) {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖(WithLp.toLp p (WithLp.ofLp (x - y)) : PiLp p (fun _ : Fin n => ℝ))‖

/-- The closed `ε`-neighbourhood `A^ε_p` of `A` for the `ℓ_p` distance. -/
def lpNbhd (p : ℝ≥0∞) {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∃ x ∈ A, lpDist p x y ≤ ε}

/-- The standard `(n - 1)`-dimensional surface measure on `ℝⁿ`: the Hausdorff measure `μH[n - 1]`
of Mathlib (defined with `diam ^ d` and no constant) times the usual normalising constant
`ω_d / 2 ^ d`, where `ω_d = π ^ (d / 2) / Γ (d / 2 + 1)`. -/
noncomputable def surfaceMeasure (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  ENNReal.ofReal (Real.pi ^ (((n : ℝ) - 1) / 2) / Real.Gamma (((n : ℝ) - 1) / 2 + 1)
      / 2 ^ ((n : ℝ) - 1)) • μH[(n : ℝ) - 1]

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ p : ℝ≥0∞, 1 ≤ p →
    ∀ A : Set (EuclideanSpace ℝ (Fin n)), Convex ℝ A → IsClosed A → (interior A).Nonempty →
      Tendsto (fun ε : ℝ =>
          ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) (lpNbhd p A ε \ A) /
            ENNReal.ofReal ε)
        (𝓝[>] 0)
        (𝓝 (∫⁻ x in frontier A, ENNReal.ofReal (gaussDensity n x) ∂surfaceMeasure n)) := by
  sorry

end OMA.S_mo_241906
