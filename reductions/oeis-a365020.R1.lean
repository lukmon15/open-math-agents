import OMAStatements.S_oeis_a365020

namespace OMA.R_oeis_a365020_R1

open OMA.S_oeis_a365020

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ k : ℕ, 78 ≤ k → IsTerm k)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ n : ℕ, 36 ≤ n → a n = n + 42)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a365020.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a365020_R1
