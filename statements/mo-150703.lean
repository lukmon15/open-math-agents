import Mathlib

/-!
# Completion of an abelian topological group

Source: https://mathoverflow.net/questions/150703

For an abelian, first-countable topological group G with completion Ḡ, the question asks: is Ḡ Hausdorff
(automatically, or when G is)? And when is Ḡ isomorphic to its own completion? Formalized, with the
completion taken for the group's (right = left) uniform structure: Ḡ is always Hausdorff, and Ḡ is always
isomorphic to the completion of Ḡ, by an additive isomorphism that is a homeomorphism.
-/

namespace OMA.S_mo_150703
theorem main : ∀ (G : Type*) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [FirstCountableTopology G],
    letI := IsTopologicalAddGroup.rightUniformSpace G
    letI _ : IsUniformAddGroup G := isUniformAddGroup_of_addCommGroup
    T2Space (UniformSpace.Completion G) ∧
      ∃ e : UniformSpace.Completion G ≃+ UniformSpace.Completion (UniformSpace.Completion G),
        Continuous e ∧ Continuous e.symm := by
  sorry
end OMA.S_mo_150703
