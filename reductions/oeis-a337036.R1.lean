import OMAStatements.S_oeis_a337036

namespace OMA.R_oeis_a337036_R1

open OMA.S_oeis_a337036

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ m : ℕ, IsTerm m → 144 ∣ m)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ m : ℕ, IsTerm m → (U m).card = m.divisors.card - 5 ∨ (U m).card = m.divisors.card - 6)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a337036.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a337036_R1
