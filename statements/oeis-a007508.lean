import Mathlib

/-!
# OEIS A007508

Source: https://oeis.org/A007508
Credit: @JensFred

For each n ≥ 1, count twin-prime pairs p,p+2 for which both primes are
strictly below 10^n. The sequence has offset 1.
-/

namespace OMA.S_oeis_a007508

def TwinPrimePairsBelow (n : ℕ) : ℕ :=
  ((Finset.range (10 ^ n)).filter fun p =>
    Nat.Prime p ∧ Nat.Prime (p + 2) ∧ p + 2 < 10 ^ n).card

def IsA007508 (a : {n : ℕ // 1 ≤ n} → ℕ) : Prop :=
  ∀ n : {n : ℕ // 1 ≤ n}, a n = TwinPrimePairsBelow n.1

theorem main : ∃! a : {n : ℕ // 1 ≤ n} → ℕ, IsA007508 a := by
  sorry

end OMA.S_oeis_a007508
