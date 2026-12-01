import OMAStatements.S_oeis_a364678

namespace OMA.R_oeis_a364678_R1

open OMA.S_oeis_a364678

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ m : ℕ, ∃ n : ℕ, 1 ≤ n ∧ a n = m)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ n : ℕ, 1 ≤ n → {k : ℕ | ((Finset.Ioo (n * k) (n * (k + 1))).filter Nat.Prime).card = a n}.Infinite)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a364678.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a364678_R1
