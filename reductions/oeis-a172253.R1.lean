import OMAStatements.S_oeis_a172253

namespace OMA.R_oeis_a172253_R1
open OMA.S_oeis_a172253

/-- A squarefree quarter of the difference gives exactly the required kernel. -/
def H1 : Prop := ∀ k : ℕ, 1 ≤ k → Squarefree ((9 ^ k - 1) / 4 : ℕ) → IsTerm k

/-- Infinitely many differences have squarefree quarter. -/
def H2 : Prop := Set.Infinite {k : ℕ | 1 ≤ k ∧ Squarefree ((9 ^ k - 1) / 4 : ℕ)}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a172253.main := by
  intro h1 h2
  exact h2.mono (fun k hk => h1 k hk.1 hk.2)

end OMA.R_oeis_a172253_R1
