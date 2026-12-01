import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace OMA.S_mo_336050

abbrev DerivedModules (R : Type) [CommRing R] [HasDerivedCategory (ModuleCat.{0} R)] :=
  DerivedCategory (ModuleCat.{0} R)

/-- A perfect object is represented by a bounded cochain complex of
finitely generated projective modules. -/
def IsPerfect {R : Type} [CommRing R] [HasDerivedCategory (ModuleCat.{0} R)]
    (X : DerivedModules R) : Prop :=
  ∃ (K : CochainComplex (ModuleCat.{0} R) ℤ) (lo hi : ℤ),
    (∀ i : ℤ, Module.Finite R (K.X i) ∧ Module.Projective R (K.X i)) ∧
    (∀ i : ℤ, i < lo ∨ hi < i → IsZero (K.X i)) ∧
    Nonempty (DerivedCategory.Q.obj K ≅ X)

/-- MathOverflow 336050. Is a distinguished triangle of perfect complexes
split if its middle object is isomorphic to the direct sum of its two
outer objects? In a distinguished triangle, splitting is equivalent to the
vanishing of the connecting morphism. -/
theorem main :
    ∀ (R : Type) [CommRing R] [HasDerivedCategory (ModuleCat.{0} R)]
      (T : Triangle (DerivedModules R)), T ∈ distTriang (DerivedModules R) →
      IsPerfect T.obj₁ → IsPerfect T.obj₂ → IsPerfect T.obj₃ →
      Nonempty (T.obj₂ ≅ T.obj₁ ⊞ T.obj₃) → T.mor₃ = 0 := by
  sorry

end OMA.S_mo_336050
