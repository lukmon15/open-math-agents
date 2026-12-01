import Mathlib

/-!
# A276511 and Catalan–Mersenne numbers

Source: https://oeis.org/A276511
Auxiliary sequence: https://oeis.org/A007013
Credit: @retiredrats

Juri-Stepan Gerasimov proposes three claims. For `x = A007013(4) = 2^127 - 1`,
the number `2^x + 2*x - 3` belongs to A276511 and occupies its fifth position.
Every prime term of A007013 is an exponent of a Mersenne prime.
-/

namespace OMA.S_oeis_a276511

/-- Catalan–Mersenne numbers (A007013), with offset zero. -/
def catalanMersenne : ℕ → ℕ
  | 0 => 2
  | n + 1 => 2 ^ catalanMersenne n - 1

/-- A276511 counts a prime factor once for each occurrence in the factorization. -/
def inA276511 (p : ℕ) : Prop :=
  p.Prime ∧ ∃ m : ℕ, m.Perfect ∧ m.primeFactorsList.sum = p

/-- Membership and exactly four smaller distinct terms characterize position
five in the increasing sequence, whose offset is one. -/
theorem main :
    let x := catalanMersenne 4
    let candidate := 2 ^ x + 2 * x - 3
    inA276511 candidate ∧
      {p : ℕ | p < candidate ∧ inA276511 p}.ncard = 4 ∧
      ∀ k : ℕ, (catalanMersenne k).Prime → (2 ^ catalanMersenne k - 1).Prime := by
  sorry

end OMA.S_oeis_a276511

