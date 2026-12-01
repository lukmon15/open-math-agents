import OMAStatements.S_oeis_a363593

namespace OMA.R_oeis_a363593_R1

open OMA.S_oeis_a363593

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ q : ℕ, q.Prime → 11 < q → ∃ k : ℕ, 1 ≤ k ∧ Odd (b k) ∧ Odd (b (k + 1)) ∧ b (k + 2) = 2 * q)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (Set.Infinite {k : ℕ | 1 ≤ k ∧ Odd (b k) ∧ Odd (b (k + 1))})

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a363593.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a363593_R1
