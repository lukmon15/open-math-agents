import OMAStatements.S_oeis_a358691

namespace OMA.R_oeis_a358691_R1

open OMA.S_oeis_a358691

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n → n ≤ 4 → g n 0 = 3)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ n : ℕ, 5 ≤ n → g n 0 = 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a358691.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a358691_R1
