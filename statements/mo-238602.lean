import Mathlib

/-!
# Finite quotients of amalgamated products with virtually nilpotent factors

Source: https://mathoverflow.net/questions/238602

Consider an amalgamated free product `A *_C B` with `A ≠ C ≠ B`, where both factors `A`
and `B` are finitely generated virtually nilpotent groups. Does `A *_C B` always have a
subgroup of some finite index greater than `2`?

The two factors are `G 0 = A` and `G 1 = B`, the common subgroup `C` embeds into each
by an injective homomorphism `φ i` that is not surjective, and the amalgamated product is
`Monoid.PushoutI φ`.
-/

namespace OMA.S_mo_238602

/-- A group is virtually nilpotent if it has a nilpotent subgroup of finite index. -/
def VirtuallyNilpotent (A : Type) [Group A] : Prop :=
  ∃ H : Subgroup A, H.FiniteIndex ∧ Group.IsNilpotent H

theorem main : ∀ (G : Fin 2 → Type) [∀ i, Group (G i)] (C : Type) [Group C]
    (φ : ∀ i, C →* G i),
    (∀ i, Function.Injective (φ i)) → (∀ i, (φ i).range ≠ ⊤) →
    (∀ i, Group.FG (G i)) → (∀ i, VirtuallyNilpotent (G i)) →
    ∃ H : Subgroup (Monoid.PushoutI φ), H.FiniteIndex ∧ 2 < H.index := by
  sorry

end OMA.S_mo_238602
