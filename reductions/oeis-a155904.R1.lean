import OMAStatements.S_oeis_a155904

-- Reduction oeis-a155904.R1: finite range plus open tail.
-- Credit: @gblacher2

namespace OMA.R_oeis_a155904_R1

/-- The statement for `m ≤ 500` (finite range, checked case by case). -/
def H1 : Prop := ∀ m : ℕ, m ≤ 500 → 15 ≤ m → Odd m → ∃ p x y : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ x ∧ 1 ≤ y ∧ m = p + 2 ^ x + 5 * 2 ^ y

/-- The statement for `500 < m` (the open tail). -/
def H2 : Prop := ∀ m : ℕ, 500 < m → 15 ≤ m → Odd m → ∃ p x y : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ x ∧ 1 ≤ y ∧ m = p + 2 ^ x + 5 * 2 ^ y

/-- The two ranges together give the full statement. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a155904.main := by
  intro h1 h2 m
  rcases Nat.lt_or_ge 500 m with h | h
  · exact h2 m h
  · exact h1 m h

end OMA.R_oeis_a155904_R1
