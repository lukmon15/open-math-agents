import Mathlib

/-!
# Real non-principal 2-blocks for finite groups of Lie type

Source: https://mathoverflow.net/questions/361349
Credit: @jaredwilder

READING CHOICES:
- A finite group of Lie type of defining characteristic 3 is
  SL₂(𝔽₃), the 24-element special linear group.
- Blocks in characteristic 2 correspond to primitive central
  idempotents in the group algebra over an algebraically closed
  field of characteristic 2.
- Showing there are no central idempotents other than zero and one,
  over any field of characteristic 2, establishes the stronger
  obstruction: SL₂(𝔽₃) has only its principal block.
- This is a counterexample to the proposed universal existence
  of a real nonprincipal 2-block; no discussion of reality is
  necessary once there are no nonprincipal blocks.
- Centrality is expressed as commuting with each basis group element,
  which is equivalent to commuting with all of the group algebra.
-/
namespace OMA.S_mo_361349

abbrev G := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)

abbrev Algebra2 (K : Type*) [Field K] :=
  MonoidAlgebra K G

def Central {K : Type*} [Field K] (e : Algebra2 K) : Prop :=
  ∀ g : G,
    MonoidAlgebra.single g (1 : K) * e =
      e * MonoidAlgebra.single g (1 : K)

theorem main :
    ∀ (K : Type*) [Field K] [CharP K 2],
      ∀ e : Algebra2 K, Central e →
        e * e = e → e = 0 ∨ e = 1 := by
  sorry

end OMA.S_mo_361349
