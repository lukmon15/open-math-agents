import OMAStatements.S_oeis_a365861

namespace OMA.R_oeis_a365861_R1

open OMA.S_oeis_a365861

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (Set.InjOn a (Set.Ici 1))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (a '' Set.Ici 1 = {k : ℕ | IsSemi k})

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a365861.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a365861_R1
