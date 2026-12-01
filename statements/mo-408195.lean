import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Topological field isomorphic to ℂ

Source: https://mathoverflow.net/questions/408195

The question asks whether every connected Hausdorff algebraically closed
topological field is isomorphic to ℂ with its usual topology. As clarified
by the author, the isomorphism is a field isomorphism continuous in both
directions. The field has continuous ring operations and inversion is
continuous at every nonzero element.
-/

namespace OMA.S_mo_408195

universe u

theorem main :
    ∀ (K : Type u) [Field K] [TopologicalSpace K] [IsTopologicalRing K]
      [ContinuousInv₀ K] [ConnectedSpace K] [T2Space K] [IsAlgClosed K],
      ∃ e : K ≃+* ℂ, Continuous e ∧ Continuous e.symm := by
  sorry

end OMA.S_mo_408195
