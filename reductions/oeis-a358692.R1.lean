import OMAStatements.S_oeis_a358692

namespace OMA.R_oeis_a358692_R1

open OMA.S_oeis_a358692

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (g 1 0 = 1)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (g 2 0 = 3)

/-- Component 3 of the original conjunction. -/
def H3 : Prop :=
  (∀ n : ℕ, 3 ≤ n → g n 0 = 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a358692.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a358692_R1
