import OMAStatements.S_oeis_a360822

namespace OMA.R_oeis_a360822_R1

open OMA.S_oeis_a360822

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (Set.ncard {n : ℕ | IsTerm n} = 72)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (IsGreatest {n : ℕ | IsTerm n} 940206833)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a360822.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a360822_R1
