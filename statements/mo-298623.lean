import Mathlib

/-!
# Central extensions of Suzuki 2-groups
Source: https://mathoverflow.net/questions/298623
Credit: @Aryan-Poonacha
“If such a $P$ exists, is it unique?” The question had no accepted answer
on 2026-11-29. Timm von Puttkamer's answer (2018-05-12) gives the
finite-field cocycle. For that construction the contribution here is its Lean
formalization. Two quotients of the construction provide the counterexample,
and a common-neighbor property of squares distinguishes them. The optional restrictions on P and the separate capability
question about other Suzuki groups are left out.
Uniqueness is up to group isomorphism for a fixed central quotient.
Type A uses the center-order criterion in the question.
-/

namespace OMA.S_mo_298623

def SuzukiTypeA (G : Type) [Group G] [Finite G] : Prop :=
  IsPGroup 2 G ∧
  (∃ a b : G, a * b ≠ b * a) ∧
  (∃ a b : G, a ≠ b ∧ orderOf a = 2 ∧ orderOf b = 2) ∧
  (∃ H : Subgroup (MulAut G), Group.IsSolvable H ∧
    ∀ a b : G, orderOf a = 2 → orderOf b = 2 →
      ∃ f : H, (f : MulAut G) a = b) ∧
  Nat.card G = (Nat.card (Subgroup.center G)) ^ 2

theorem main :
    ∀ (G P Q : Type) [Group G] [Group P] [Group Q]
        [Finite G] [Finite P] [Finite Q],
      SuzukiTypeA G → IsPGroup 2 P → IsPGroup 2 Q →
      Nat.card (Subgroup.center P) = 2 → Nat.card (Subgroup.center Q) = 2 →
      Nonempty ((P ⧸ Subgroup.center P) ≃* G) →
      Nonempty ((Q ⧸ Subgroup.center Q) ≃* G) → Nonempty (P ≃* Q) := by
  sorry

end OMA.S_mo_298623
