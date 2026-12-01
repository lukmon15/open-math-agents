import OMAStatements.S_oeis_a361831

namespace OMA.R_oeis_a361831_R1

open OMA.S_oeis_a361831

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n m : ℕ, 25 < n → IsFirst n m → m % 10 = 9)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ n m : ℕ, 2 ≤ n → IsFirst n m → 0 ∉ Nat.digits 10 m)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a361831.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a361831_R1
