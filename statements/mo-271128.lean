import Mathlib

/-!
Is each completely minimal topological group minimal?
Source: https://mathoverflow.net/questions/271128
-/

namespace OMA.S_mo_271128

/-- The two-sided (Raikov) uniform structure on a topological group, given by the infimum
(i.e. coarsest common refinement) of its left and right uniform structures. -/
noncomputable def twoSidedUniformSpace {G : Type*} [Group G] (t : GroupTopology G) :
    UniformSpace G :=
  letI : TopologicalSpace G := t.toTopologicalSpace
  haveI : IsTopologicalGroup G := t.toIsTopologicalGroup
  IsTopologicalGroup.leftUniformSpace G ⊓ IsTopologicalGroup.rightUniformSpace G

/-- A topological group is Raikov-complete if it is complete with respect to its two-sided
uniformity. -/
def IsRaikovComplete {G : Type*} [Group G] (t : GroupTopology G) : Prop :=
  @CompleteSpace G (twoSidedUniformSpace t)

/-- A topological group is minimal if it admits no strictly weaker Hausdorff group topology. -/
def IsMinimal {G : Type*} [Group G] (t : GroupTopology G) : Prop :=
  ¬ ∃ t' : GroupTopology G, t < t' ∧ @T2Space G t'.toTopologicalSpace

/-- A topological group is completely minimal if it is Raikov-complete in every weaker Hausdorff
group topology. -/
def IsCompletelyMinimal {G : Type*} [Group G] (t : GroupTopology G) : Prop :=
  ∀ t' : GroupTopology G, t ≤ t' → @T2Space G t'.toTopologicalSpace → IsRaikovComplete t'

theorem main :
    ∀ (G : Type) [Group G] (t : GroupTopology G),
      @T2Space G t.toTopologicalSpace → IsCompletelyMinimal t → IsMinimal t := by
  sorry

end OMA.S_mo_271128
