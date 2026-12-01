import Mathlib

/-!
# Fundamental theorem of Galois theory

Source: https://mathoverflow.net/questions/108465

The question asks for elementary proofs of the Galois correspondence between intermediate fields and
subgroups of the Galois group. Formalized: for a finite Galois extension L/K, the maps F ↦ Aut(L/F)
(`fixingSubgroup`) and H ↦ L^H (`fixedField`) are mutually inverse.
-/

namespace OMA.S_mo_108465

theorem main : ∀ (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L],
    (∀ F : IntermediateField K L, IntermediateField.fixedField F.fixingSubgroup = F) ∧
    (∀ H : Subgroup (L ≃ₐ[K] L), (IntermediateField.fixedField H).fixingSubgroup = H) := by
  sorry
end OMA.S_mo_108465
