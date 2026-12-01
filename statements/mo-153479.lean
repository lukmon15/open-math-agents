import Mathlib

namespace OMA.S_mo_153479

/-- Right modules are left modules over the opposite ring. A ring is right
semihereditary if its finitely generated right ideals are projective. -/
def RightSemihereditary (R : Type) [Ring R] : Prop :=
  ∀ I : Submodule Rᵐᵒᵖ Rᵐᵒᵖ, I.FG → Module.Projective Rᵐᵒᵖ I

/-- MathOverflow 153479. In a projective right module over a right
semihereditary ring, is the sum of a finitely generated submodule and a
projective submodule always projective? -/
theorem main :
    ∀ (R : Type) [Ring R], RightSemihereditary R →
      ∀ (P : Type) [AddCommGroup P] [Module Rᵐᵒᵖ P] [Module.Projective Rᵐᵒᵖ P]
        (F S : Submodule Rᵐᵒᵖ P), F.FG → Module.Projective Rᵐᵒᵖ S →
        Module.Projective Rᵐᵒᵖ ↥(F ⊔ S) := by
  sorry

end OMA.S_mo_153479
