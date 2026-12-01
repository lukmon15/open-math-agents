import Mathlib

/-!
# Plücker and Dilworth matroids have different rank in the interior range

Source: https://mathoverflow.net/questions/432533.

For any field and `2 ≤ d < n`, an independent Plücker family can have `n.choose d`
elements. In the `d`th Dilworth truncation, the dimension condition on sums of every
nonempty subfamily bounds the size of any independent family by `n-d+1`, strictly
smaller. Hence no isomorphism can preserve the two independence predicates.
-/
namespace OMA.S_mo_432533

abbrev Gr (F : Type) [Field F] (n d : ℕ) :=
  {U : Submodule F (Fin n → F) // Module.finrank F U = d}

def Plucker {F : Type} [Field F] {n d : ℕ} {I : Type} (U : I → Gr F n d) : Prop :=
  ∃ v : I → Fin d → (Fin n → F),
    (∀ i, LinearIndependent F (v i) ∧ Submodule.span F (Set.range (v i)) = (U i).val) ∧
    LinearIndependent F (fun i => exteriorPower.ιMulti F d (v i))

def Dilworth {F : Type} [Field F] {n d : ℕ} {I : Type} (U : I → Gr F n d) : Prop :=
  ∀ S : Finset I, S.Nonempty → S.card + d - 1 ≤
    Module.finrank F (⨆ i ∈ S, (U i).val : Submodule F (Fin n → F))

theorem main : ∀ (F : Type) [Field F] (n d : ℕ), 2 ≤ d → d < n →
    (∃ U : Fin (n.choose d) → Gr F n d, Function.Injective U ∧ Plucker U) ∧
    (∀ (N : ℕ) (U : Fin N → Gr F n d), Dilworth U → N ≤ n-d+1) ∧
    n-d+1 < n.choose d := by
  sorry

end OMA.S_mo_432533
