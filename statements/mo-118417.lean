import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Isomorphic simple groups

Source: https://mathoverflow.net/questions/118417

The question asks for a subgroup of index eight in the special linear group of
four by four matrices over the two-element field. The index is the number of
left cosets of the subgroup.
-/

namespace OMA.S_mo_118417

/-- A subgroup of index eight exists in `SL₄(𝔽₂)`. -/
theorem main :
    ∃ H : Subgroup (Matrix.SpecialLinearGroup (Fin 4) (ZMod 2)), H.index = 8 := by sorry

end OMA.S_mo_118417
