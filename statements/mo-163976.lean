import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Maximal Cohen-Macaulay modules of type one

Source: https://mathoverflow.net/questions/163976

The question asks for a commutative Noetherian local ring that admits a finitely
generated maximal Cohen-Macaulay module of type one and that is itself
non-Cohen-Macaulay. For a finite module, depth is measured by the first nonzero
`Ext` from the residue field. Maximal Cohen-Macaulay means that this depth equals
the Krull dimension of the ring.

The residue-field action on these Ext groups factors the ring action through the
maximal ideal quotient. Thus the type is one exactly when Ext in the Krull
dimension is linearly isomorphic over the ring to the residue field.
-/

namespace OMA.S_mo_163976

open CategoryTheory CategoryTheory.Abelian IsLocalRing

/-- Depth `d` means that the first nonzero Ext from the residue field is in degree `d`. -/
def HasDepth {R : Type} [CommRing R] [IsLocalRing R] (M : ModuleCat R) (d : ℕ) : Prop :=
  (∀ i : ℕ, i < d → Subsingleton (Ext (ModuleCat.of R (ResidueField R)) M i)) ∧
    Nontrivial (Ext (ModuleCat.of R (ResidueField R)) M d)

/-- There is a non-Cohen-Macaulay Noetherian local ring with a maximal
Cohen-Macaulay module of type one. -/
theorem main :
    ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : IsNoetherianRing R) (d : ℕ),
      ringKrullDim R = d ∧
        ¬ HasDepth (ModuleCat.of R R) d ∧
        ∃ M : ModuleCat R,
          Module.Finite R M ∧ HasDepth M d ∧
            Nonempty (Ext (ModuleCat.of R (ResidueField R)) M d ≃ₗ[R] ResidueField R) := by
  sorry

end OMA.S_mo_163976
