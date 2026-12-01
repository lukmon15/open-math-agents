import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# Connectedness of K and non-trivial M-summands on C_0(K)

Source: https://mathoverflow.net/questions/315335

For a locally compact Hausdorff space `K`, let `C₀(K, ℝ)` be the real Banach space of continuous
functions `K → ℝ` vanishing at infinity equipped with the supremum norm. A closed subspace `E`
of a real normed space `X` is an *`M`-summand* if there exists a complementary subspace `F` such
that `X = E ⊕ F` and `‖u + v‖ = max ‖u‖ ‖v‖` for all `u ∈ E` and `v ∈ F`; it is *nontrivial* if
`{0} ⊂neq E ⊂neq X`.

The source asks whether, when `K` is connected, `C₀(K, ℝ)` can contain a nontrivial `M`-summand.
-/

namespace OMA.S_mo_315335

open ZeroAtInfty

/-- A closed subspace `E` of a real normed space `X` is an `M`-summand if it admits a complementary
subspace `F` (`X = E ⊕ F`) such that `‖u + v‖ = max ‖u‖ ‖v‖` for all `u ∈ E` and `v ∈ F`. -/
def IsMSummand {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (E : Submodule ℝ X) : Prop :=
  IsClosed (E : Set X) ∧
  ∃ F : Submodule ℝ X, IsCompl E F ∧
    ∀ u ∈ E, ∀ v ∈ F, ‖u + v‖ = max ‖u‖ ‖v‖

/-- Does there exist a connected locally compact Hausdorff space `K` such that `C₀(K, ℝ)` admits a
nontrivial `M`-summand? -/
theorem main :
    ∃ (K : Type) (_ : TopologicalSpace K),
      LocallyCompactSpace K ∧ T2Space K ∧ ConnectedSpace K ∧
      ∃ E : Submodule ℝ C₀(K, ℝ), IsMSummand E ∧ E ≠ ⊥ ∧ E ≠ ⊤ := by
  sorry

end OMA.S_mo_315335
