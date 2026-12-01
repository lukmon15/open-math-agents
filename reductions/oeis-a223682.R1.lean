import OMAStatements.S_oeis_a223682

namespace OMA.R_oeis_a223682_R1

open OMA.S_oeis_a223682
open PowerSeries Finset

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 9 = X * (16 + 112 * X + 304 * X ^ 2 - 594 * X ^ 3 + 775 * X ^ 4 - 442 * X ^ 5 + 216 * X ^ 6 - 36 * X ^ 7 + 9 * X ^ 8)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ n : ℕ, 9 < n → (a n : ℤ) = 9 * a (n - 1) - 36 * a (n - 2) + 84 * a (n - 3) - 126 * a (n - 4) + 126 * a (n - 5) - 84 * a (n - 6) + 36 * a (n - 7) - 9 * a (n - 8) + a (n - 9)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a223682.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a223682_R1
