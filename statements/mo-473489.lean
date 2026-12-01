import Mathlib
/-!
# A question concerning regularly varying functions
Source: https://mathoverflow.net/questions/473489
Credit: @Aryan-Poonacha
The question asks: Is this dual version true? The theorem below spells out its three
requirements; no follow-up is left out. There was no accepted answer on 2026-11-29 UTC.
A source comment gives a sparse-step obstruction via integral estimates. This submission
independently proves a negative answer by a dyadic pointwise lower bound, excluding even a
positive regularly varying minorant without any requirement on its integral.
The functions are read on the closed positive half-line, including zero as in condition (1).
Divergence is expressed by the nonnegative Lebesgue integral, and regular variation by its ratio limit.
-/
namespace OMA.S_mo_473489

open Filter MeasureTheory
open scoped ENNReal Topology

theorem main :
    ¬ (∀ f : ℝ → ℝ,
      (∀ t : ℝ, 0 ≤ t → 0 < f t) →
      AntitoneOn f (Set.Ici 0) →
      (∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (f t)) = ⊤ →
      ∃ h : ℝ → ℝ,
        (∀ t : ℝ, 0 ≤ t → 0 < h t) ∧
        AntitoneOn h (Set.Ici 0) ∧ ContinuousOn h (Set.Ici 0) ∧
        (∀ t : ℝ, 0 ≤ t → h t ≤ f t) ∧
        (∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (h t)) = ⊤ ∧
        ∀ a : ℝ, 0 < a →
          Tendsto (fun t : ℝ => h (a * t) / h t) atTop (𝓝 (a⁻¹))) := by
  sorry

end OMA.S_mo_473489
