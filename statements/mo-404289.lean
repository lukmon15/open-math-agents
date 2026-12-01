import Mathlib

/-!
# An unnatural martingale

Source: https://mathoverflow.net/questions/404289
Credit: @thomasfredrickson

The question asks for an example of a real-valued stochastic process X and a filtration (F_t)
such that X is a martingale with respect to (F_t) but not with respect to its own natural
filtration, in discrete or continuous time. The claim formalized here is that no such example
exists: for every probability space, every index set of times, every filtration and every
real-valued process X that is a martingale with respect to it, X is also a martingale with
respect to its natural filtration. (A comment on the question by m7e sketches the standard
tower-property argument.)

Formalization notes:
* The time set is an arbitrary preordered type ι; this covers discrete time (ℕ) and
  continuous time (ℝ≥0, ℝ) at once.
* `MeasureTheory.Martingale X ℱ μ` is Mathlib's notion: X is adapted to ℱ and
  E[X_t | ℱ_s] = X_s almost surely for s ≤ t. Integrability of every X_t follows from it
  (`MeasureTheory.Martingale.integrable`), so it agrees with the textbook definition.
* `MeasureTheory.Filtration.natural X hX` is the natural filtration σ(X_s : s ≤ t). Its
  construction needs each X_t to be measurable on Ω (hypothesis `hX`), which holds for any
  stochastic process (and in particular for any process adapted to a filtration of Ω).
-/

namespace OMA.S_mo_404289

universe u v

theorem main : ∀ (Ω : Type u) (ι : Type v) [m0 : MeasurableSpace Ω] [Preorder ι]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (ℱ : MeasureTheory.Filtration ι m0)
    (hX : ∀ t, MeasureTheory.StronglyMeasurable (X t)),
    MeasureTheory.Martingale X ℱ μ →
      MeasureTheory.Martingale X (MeasureTheory.Filtration.natural X hX) μ := by
  sorry

end OMA.S_mo_404289
