import Mathlib.GroupTheory.Commensurable
import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Finite index extension and amenable commensurated subgroup

Source: https://mathoverflow.net/questions/453968

For discrete groups, amenability is expressed by Tarski's characterization. There is no
injection of two disjoint copies of the group into the group that acts on each copy by
finitely many piecewise left translations.

A subgroup is commensurated when every conjugate has intersection of finite index in
both subgroups. The antecedent uses conjugation inside the finite-index subgroup,
and the conclusion uses conjugation inside the original countable group.
-/

namespace OMA.S_mo_453968

open scoped Pointwise

/-- A group is amenable if it admits no paradoxical decomposition by left translations. -/
def Amenable (G : Type*) [Group G] : Prop :=
  ¬ ∃ f : Bool × G → G, Function.Injective f ∧
    (Set.range fun p : Bool × G => f p * p.2⁻¹).Finite

/-- Each conjugate is commensurable with the given subgroup. -/
def Commensurated {G : Type*} [Group G] (K : Subgroup G) : Prop :=
  ∀ g : G, (ConjAct.toConjAct g • K).Commensurable K

theorem main : ∀ (G : Type*) [Group G] [Countable G] (H : Subgroup G),
    H.FiniteIndex →
    (∃ A : Subgroup H, Infinite A ∧ Amenable A ∧ Commensurated A) →
    ∃ A : Subgroup G, Infinite A ∧ Amenable A ∧ Commensurated A := by
  sorry

end OMA.S_mo_453968
