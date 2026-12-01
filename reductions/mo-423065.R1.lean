import OMAStatements.S_mo_423065
import Mathlib

/-!
# Reduction of mo-423065 (two non-isomorphic finite groups, each with a unique conjugacy class)

If `|A|` and `|B|` are coprime, `G = A × B` works: a subgroup `K ≤ A × B` with `K ≅ A` has order
`|A|`, so the second coordinate of each of its elements has order dividing both `|A|` and `|B|`,
hence is `1`; so `K ≤ A × 1`, and equality follows by counting. The same holds for `B`. `H1` is
this coprime case (a Hall-subgroup argument).

`H2` is the remaining case `gcd(|A|, |B|) > 1`, where `A × B` can contain other copies of `A` (for
example `A = ℤ/2`, `B = ℤ/4`), and the source question is open.
-/

namespace OMA.R_mo_423065_R1

/-- The coprime-order case. -/
def H1 : Prop :=
  ∀ (A B : Type) [Group A] [Group B] [Finite A] [Finite B], IsEmpty (A ≃* B) →
    Nat.Coprime (Nat.card A) (Nat.card B) →
      ∃ (G : Type) (_ : Group G) (_ : Finite G),
        OMA.S_mo_423065.UniqueClass G A ∧ OMA.S_mo_423065.UniqueClass G B

/-- The open case: orders with a common prime factor. -/
def H2 : Prop :=
  ∀ (A B : Type) [Group A] [Group B] [Finite A] [Finite B], IsEmpty (A ≃* B) →
    ¬ Nat.Coprime (Nat.card A) (Nat.card B) →
      ∃ (G : Type) (_ : Group G) (_ : Finite G),
        OMA.S_mo_423065.UniqueClass G A ∧ OMA.S_mo_423065.UniqueClass G B

theorem main : H1 → H2 → type_of% @OMA.S_mo_423065.main := by
  intro h1 h2 A B _ _ _ _ hAB
  by_cases h : Nat.Coprime (Nat.card A) (Nat.card B)
  · exact h1 A B hAB h
  · exact h2 A B hAB h

end OMA.R_mo_423065_R1
