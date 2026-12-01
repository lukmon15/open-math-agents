import OMAStatements.S_oeis_a360659

namespace OMA.R_oeis_a360659_R1

open OMA.S_oeis_a360659

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, 22 ≤ n → ∃ j : ℕ, S (initSigns j) n = a n)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ n : ℕ, 20 < n → a n < S (fun _ => -1) n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a360659.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a360659_R1
