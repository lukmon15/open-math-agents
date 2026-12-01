import OMAStatements.S_oeis_a337015

namespace OMA.R_oeis_a337015_R1

open OMA.S_oeis_a337015

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, n.Prime → ((n : ℝ) - 1) / 2 < Real.log ((A005432 n : ℝ) / (a n : ℝ)))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ n : ℕ, 1 < n → ¬ n.Prime → Real.log ((A005432 n : ℝ) / (a n : ℝ)) < ((n : ℝ) - 1) / 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a337015.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a337015_R1
