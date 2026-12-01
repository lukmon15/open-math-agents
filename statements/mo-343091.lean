import Mathlib

open TopologicalSpace

namespace OMA.S_mo_343091

def UniversalForFiniteMetrics (U : Type) [MetricSpace U] : Prop :=
  ∀ (X : Type) [MetricSpace X] [Finite X], ∃ f : X → U, Isometry f

/-- MathOverflow 343091. Must a separable metric space universal for all
finite metric spaces have a zero-dimensional subspace that is still
universal for all finite metric spaces? -/
theorem main :
    ∀ (U : Type) [MetricSpace U] [SeparableSpace U], UniversalForFiniteMetrics U →
      ∃ D : Set U,
        IsTopologicalBasis {s : Set D | IsClopen s} ∧ UniversalForFiniteMetrics D := by
  sorry

end OMA.S_mo_343091
