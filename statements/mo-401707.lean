import Mathlib

/-!
# Continuity of surface integrals on level sets

Source: https://mathoverflow.net/questions/401707
Credit: @Aryan-Poonacha

How can we prove that for any $f\in L^1(\mathbb{R}^2)$ the following relation holds:

$$\lim\limits_{t\to 0} \int_{\{\phi=t\}} f(x)\ d\mathcal{H}^1=\int_{\{\phi=0\}} f(x)\ d\mathcal{H}^1 $$

?

Answer: no. The integrals refer to pointwise representatives of real L¹ functions, with Euclidean one-dimensional Hausdorff measure on each level. The question states that sufficiently small levels lie in W. No other ask is omitted.
I read the question and its displayed comments on 2026-11-29 UTC. There was no accepted answer. Pietro Majer (2021-08-14) noted that general L¹ functions lack a well-defined trace and gave the discontinuous indicator example in a coordinate chart. The negative answer and indicator idea come from that comment; only the Lean formalization is this submission's own.
-/

namespace OMA.S_mo_401707

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology

theorem main :
    ¬ (∀ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (W : Set (EuclideanSpace ℝ (Fin 2))),
        (φ ⁻¹' ({0} : Set ℝ)).Nonempty →
        IsCompact W →
        φ ⁻¹' ({0} : Set ℝ) ⊆ interior W →
        ContDiffOn ℝ 1 φ W →
        (∀ x ∈ W, fderiv ℝ φ x ≠ 0) →
        (∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, |t| < t₀ → φ ⁻¹' {t} ⊆ W) →
        ∀ f : EuclideanSpace ℝ (Fin 2) → ℝ, Integrable f →
          Tendsto (fun t : ℝ => ∫ x in φ ⁻¹' {t}, f x ∂(μH[1]))
            (𝓝[≠] (0 : ℝ)) (𝓝 (∫ x in φ ⁻¹' ({0} : Set ℝ), f x ∂(μH[1])))) := by
  sorry

end OMA.S_mo_401707
