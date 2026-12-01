import OMAStatements.S_oeis_a360519

namespace OMA.R_oeis_a360519_R1

open OMA.S_oeis_a360519

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ m, InC m ↔ ∃ n, 1 ≤ n ∧ a n = m)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ i j, 1 ≤ i → 1 ≤ j → a i = a j → i = j)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a360519.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a360519_R1
