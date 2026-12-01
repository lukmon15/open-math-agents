import Mathlib

/-!
# Are locally finite Borel measures on metric spaces regular?

Source: https://mathoverflow.net/questions/337609
Credit: @thomasfredrickson

The question asks whether every locally finite Borel measure on a metric space is regular,
noting that the proofs the asker found cover only finite Borel measures (and that the source
it was read in reduces to the finite case "without loss of generality").

Formalization notes:
* "Regular" is taken in the sense in which every finite Borel measure on a metric space is
  regular: every Borel set A is approximated from outside by open sets,
  μ A = inf {μ U : U open, A ⊆ U} (`MeasureTheory.Measure.OuterRegular`), and from inside by
  closed sets, μ A = sup {μ F : F closed, F ⊆ A}
  (`MeasureTheory.Measure.InnerRegularWRT μ IsClosed MeasurableSet`).
* "Borel measure on a metric space": a measure on a metric space X whose σ-algebra is the Borel
  σ-algebra (`BorelSpace X`). "Locally finite": every point has a neighbourhood of finite
  measure (`MeasureTheory.IsLocallyFiniteMeasure`). The metric space is not assumed separable
  or complete.
-/

namespace OMA.S_mo_337609

theorem main : ∀ (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsLocallyFiniteMeasure μ],
    μ.OuterRegular ∧ μ.InnerRegularWRT IsClosed MeasurableSet := by
  sorry

end OMA.S_mo_337609
