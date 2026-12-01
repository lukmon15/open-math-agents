import Mathlib

/-!
# Finite groups whose coprime graph has exactly three or exactly four leaves

Source: https://mathoverflow.net/questions/295162
Credit: @fabiengrilleau

The coprime graph of a finite group `G` (X. Ma, H. Wei and L. Yang, *The coprime graph of a
group*, Int. J. Group Theory 3 (2014)) has the elements of `G` as vertices; two distinct elements
are adjacent when their orders are coprime. A leaf is a vertex of degree one. The question asks
for the finite groups whose coprime graph has exactly three, or exactly four, leaves (Ma, Wei and
Yang treated zero, one and two leaves).

The answer stated here:
* the coprime graph has exactly three leaves if and only if `|G| = 4`, that is `G ≅ ℤ/4` or
  `G ≅ ℤ/2 × ℤ/2`;
* it has exactly four leaves if and only if `|G| = 5`, or `G` has a normal subgroup `U` of order 5
  whose centralizer has order 10.

Groups of the second kind have order 10, 20 or 40. Up to isomorphism they are `ℤ/10`, the dihedral
group of order 20, the dicyclic group `ℤ/5 ⋊ ℤ/4`, the group `ℤ/5 ⋊ ℤ/8` in which a generator of
`ℤ/8` acts by an automorphism of order 4, and `ℤ/2 × F₂₀` with `F₂₀ = ℤ/5 ⋊ ℤ/4` the Frobenius
group of order 20. The Lean statement uses the intrinsic description and does not list these
isomorphism classes.

There was no posted answer when the page and its one comment (asking for the definition of the
coprime graph) were read on 2026-11-29 UTC. The answer and proof are this submission's own.
-/

namespace OMA.S_mo_295162

/-- The coprime graph of a group: two distinct elements are adjacent when their orders are
coprime. -/
def coprimeGraph (G : Type*) [Group G] : SimpleGraph G where
  Adj x y := x ≠ y ∧ Nat.Coprime (orderOf x) (orderOf y)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The number of leaves (vertices of degree one) of the coprime graph of `G`. -/
noncomputable def numLeaves (G : Type*) [Group G] : ℕ :=
  {x : G | ((coprimeGraph G).neighborSet x).ncard = 1}.ncard

theorem main : ∀ (G : Type) [Group G] [Finite G],
    (numLeaves G = 3 ↔ Nat.card G = 4) ∧
    (numLeaves G = 4 ↔ Nat.card G = 5 ∨
      ∃ U : Subgroup G, U.Normal ∧ Nat.card U = 5 ∧
        Nat.card (Subgroup.centralizer (U : Set G)) = 10) := by
  sorry

end OMA.S_mo_295162
