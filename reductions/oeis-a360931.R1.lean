import OMAStatements.S_oeis_a360931

namespace OMA.R_oeis_a360931_R1

open OMA.S_oeis_a360931

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (Set.BijOn a {n | 1 ≤ n} {m | 2 ≤ m})

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ({n | 1 ≤ n ∧ a n = n} = ({10, 16, 42, 52, 66} : Set ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a360931.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a360931_R1
