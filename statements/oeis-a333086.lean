import Mathlib

/-!
# OEIS A333086: primes in the primitive rows of the Wythoff array

A333086 retains the prime entries in each row of A333028, the array of all
primitive Wythoff rows, in their original order. The OEIS comment gives the
unique prime representation and conjectures that each of these rows is infinite.
The row index below is the original positive Wythoff row index. The column
index c starts at zero and represents the source's positive index k = c + 1.

Source: https://oeis.org/A333086 and https://oeis.org/A333028
Credit: @NOELOO6
-/
namespace OMA.S_oeis_a333086

/-- Entry at row n and at source column c + 1. -/
noncomputable def entry (n c : ℕ) : ℕ :=
  Nat.fib (c + 2) * ⌊(n : ℝ) * ((1 + Real.sqrt 5) / 2)⌋₊ + (n - 1) * Nat.fib (c + 1)

/-- A333028 retains precisely rows with coprime adjacent entries. -/
def IsPrimitive (n : ℕ) : Prop := ∀ c : ℕ, (entry n c).Coprime (entry n (c + 1))

/-- Every prime has a unique Wythoff representation and each retained row
contains infinitely many primes. -/
theorem main :
    (∀ p : ℕ, Nat.Prime p → ∃! index : ℕ × ℕ, 0 < index.1 ∧ entry index.1 index.2 = p) ∧
    (∀ n : ℕ, 0 < n → IsPrimitive n → Set.Infinite {c : ℕ | Nat.Prime (entry n c)}) := by
  sorry

end OMA.S_oeis_a333086
