import OMAStatements.S_oeis_a357506

namespace OMA.R_oeis_a357506_R1

open OMA.S_oeis_a357506

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ p : ℕ, p.Prime → 3 ≤ p → a p ≡ 27 [MOD p ^ 5])

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ p r : ℕ, p.Prime → 5 ≤ p → 2 ≤ r → a (p ^ r) ≡ a (p ^ (r - 1)) [MOD p ^ (3 * r + 3)])

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a357506.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a357506_R1
