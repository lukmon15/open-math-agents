import OMAStatements.S_oeis_a267230

namespace OMA.R_oeis_a267230_R1

open OMA.S_oeis_a267230
open PowerSeries

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * ((1 - X) * (1 - 2 * X) * (1 - 3 * X) * (1 - 4 * X) * (1 - 5 * X) * (1 - 6 * X) ^ 2) = X * (7 - 140 * X + 1099 * X ^ 2 - 4270 * X ^ 3 + 8428 * X ^ 4 - 7476 * X ^ 5 + 1512 * X ^ 6 + 720 * X ^ 7)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → (a n : ℚ) = (-45 * 2 ^ n - 40 * 3 ^ n - 45 * 4 ^ n - 72 * 5 ^ n + 557 * 6 ^ n + 5 * 2 ^ (1 + n) * 3 ^ n * n - 72) / 360

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a267230.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a267230_R1
