import OMAStatements.S_oeis_a075248

-- Reduction oeis-a075248.R1 of A075248: Sierpinski 5/n conjecture split at n = 300.
-- Credit: @gblacher2

namespace OMA.R_oeis_a075248_R1

/-- Finite range: 2 <= n <= 300 satisfies 5/n = 1/x + 1/y + 1/z. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 300 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      5 * x * y * z = n * (x * y + y * z + z * x)

/-- Open tail: n > 300 satisfies 5/n = 1/x + 1/y + 1/z. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      5 * x * y * z = n * (x * y + y * z + z * x)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a075248.main := by
  intro h1 h2 n hge
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h
  · exact h1 n hge h

end OMA.R_oeis_a075248_R1
