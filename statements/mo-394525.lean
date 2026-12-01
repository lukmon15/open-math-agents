import Mathlib

/-! The orbit relation obtained by taking two successive group quotients of a
set is itself the orbit relation of a permutation group on that set.

Source: https://mathoverflow.net/questions/394525
-/

namespace OMA.S_mo_394525

theorem main :
    ∀ (X G K : Type) [Group G] [Group K] [MulAction G X]
      [MulAction K (Quotient (MulAction.orbitRel G X))],
      ∃ H : Subgroup (Equiv.Perm X), ∀ x y : X,
        (∃ h : H, (h : Equiv.Perm X) • x = y) ↔
        Quotient.mk (MulAction.orbitRel K (Quotient (MulAction.orbitRel G X)))
            (Quotient.mk (MulAction.orbitRel G X) x) =
          Quotient.mk (MulAction.orbitRel K (Quotient (MulAction.orbitRel G X)))
            (Quotient.mk (MulAction.orbitRel G X) y) := by sorry

end OMA.S_mo_394525
