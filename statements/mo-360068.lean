import Mathlib

namespace OMA.S_mo_360068

abbrev VanishingSequences := ZeroAtInftyContinuousMap ℕ ℝ

/-- Continuous real functions on an ordinal interval with the supremum norm.
The interval is compact, so its continuous functions are bounded. -/
abbrev OrdinalFunctions (α : Ordinal.{0}) := BoundedContinuousFunction (Set.Iic α) ℝ

/-- MathOverflow 360068, Question II. A Banach space isomorphic to c₀ can
be identified with c₀ equipped with an equivalent norm. Is there a
universal distortion bound for embedding all such spaces into continuous
functions on countable ordinal intervals? -/
theorem main :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
        Nonempty (X ≃L[ℝ] VanishingSequences) →
        ∃ α : Ordinal.{0}, Countable (Set.Iic α) ∧
          ∃ f : X →L[ℝ] OrdinalFunctions α, ∃ a : ℝ, 0 < a ∧
            ∀ x : X, a * ‖x‖ ≤ ‖f x‖ ∧ ‖f x‖ ≤ C * a * ‖x‖ := by
  sorry

end OMA.S_mo_360068
