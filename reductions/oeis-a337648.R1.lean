import OMAStatements.S_oeis_a337648

namespace OMA.R_oeis_a337648_R1

open OMA.S_oeis_a337648

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ p : ℕ, p.Prime → 367 < p → InA337648 p)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ p : ℕ, p.Prime → p ≠ 2 → InA337648 p ∨ InA337649 p ∨ p = 7)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a337648.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a337648_R1
