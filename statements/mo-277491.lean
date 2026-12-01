import Mathlib

/-!
# Riesz rearrangement inequality for weighted spaces

Source: https://mathoverflow.net/questions/277491 (cav, 28 July 2017)

Let `w : ℝ^n → ℝ` be a positive continuous weight, let `μ` be the weighted Lebesgue measure
`dμ = w(x) dx`, for any measurable set `A` let `A*` be the open ball centered at the origin of
`μ`-measure matching `μ(A)` (the infimal radius `r ≥ 0` with `μ(A) ≤ μ(ball 0 r)`), and define
the weighted symmetric-decreasing rearrangement by
`f*(x) = ∫₀^∞ 1_{{|f| > t}*}(x) dt`.
Does the weighted Riesz rearrangement inequality hold?

Conventions:
* `ℝ^n` is `EuclideanSpace ℝ (Fin n)` with `0 < n` and standard Lebesgue measure `volume`.
* Test functions `f, g, k : EuclideanSpace ℝ (Fin n) → ℝ` are nonnegative, Borel measurable,
  vanish at infinity, and have finite weighted superlevel measure `μ {y | t < |f y|} < ⊤` for all
  `t > 0`.
-/

namespace OMA.S_mo_277491

open MeasureTheory Filter Topology
open scoped ENNReal

/-- The weighted Lebesgue measure `dμ = w(x) dx` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def weightedMeasure {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  volume.withDensity (fun x => ENNReal.ofReal (w x))

/-- The weighted symmetric rearrangement `A*` of a set `A`: the open ball centered at `0` of
minimal radius `r ≥ 0` satisfying `μ A ≤ μ (Metric.ball 0 r)`. -/
noncomputable def setStar {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (A : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.ball 0 (sInf {r : ℝ | 0 ≤ r ∧ μ A ≤ μ (Metric.ball 0 r)})

/-- The weighted symmetric-decreasing rearrangement `f*` of `f`. -/
noncomputable def symmDec {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioi (0 : ℝ), Set.indicator (setStar μ {y | t < |f y|}) (fun _ => (1 : ℝ≥0∞)) x

theorem main :
    ∀ (n : ℕ), 0 < n →
      ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ), Continuous w → (∀ x, 0 < w x) →
        let μ := weightedMeasure w
        ∀ (f g k : EuclideanSpace ℝ (Fin n) → ℝ),
          Measurable f → Measurable g → Measurable k →
          (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) → (∀ x, 0 ≤ k x) →
          Tendsto f (cocompact _) (𝓝 0) →
          Tendsto g (cocompact _) (𝓝 0) →
          Tendsto k (cocompact _) (𝓝 0) →
          (∀ t : ℝ, 0 < t → μ {y | t < |f y|} < ⊤) →
          (∀ t : ℝ, 0 < t → μ {y | t < |g y|} < ⊤) →
          (∀ t : ℝ, 0 < t → μ {y | t < |k y|} < ⊤) →
          ∫⁻ x, ∫⁻ y, ENNReal.ofReal (f x * g y * k (x - y)) ∂μ ∂μ ≤
            ∫⁻ x, ∫⁻ y, symmDec μ f x * symmDec μ g y * symmDec μ k (x - y) ∂μ ∂μ := by
  sorry

end OMA.S_mo_277491
