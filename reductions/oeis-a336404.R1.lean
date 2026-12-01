import OMAStatements.S_oeis_a336404

namespace OMA.R_oeis_a336404_R1

open OMA.S_oeis_a336404

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ m : ℕ, ∃ k : ℕ, 2 ≤ k ∧ a k = m)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ x ε : ℝ, 0 < x → x < 1 → 0 < ε → ∃ k : ℕ, 2 ≤ k ∧ |x - (fr k : ℝ)| < ε)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a336404.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a336404_R1
