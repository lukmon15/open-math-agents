import Mathlib

/-!
# Semiprimes of the form 2^k + 1 (OEIS A092559)

Giuseppe Coppoletta's comment of May 9, 2017 relates the odd terms of A092559 to
the Wagstaff exponents A000978 and the indices of prime Jacobsthal numbers A107036.
The latter comparison concerns odd indices, since the fourth Jacobsthal number is 5.
A073936 requires two distinct prime factors. A092559 counts them with multiplicity.

The comment also lists eight further exponents as terms following the 57th term
(the sequence has offset 1). It reports probable-primality evidence at large
indices and allows gaps in the list. Membership of those exponents is therefore
included in the target, with no assertion that they are consecutive.

Source: https://oeis.org/A092559
-/

namespace OMA.S_oeis_a092559

/-- Exponents for which 2^k + 1 is a product of two primes, counted with multiplicity. -/
def IsTerm (k : ℕ) : Prop := Nat.IsSemiprime (2 ^ k + 1)

/-- The exponents in A000978. -/
def IsWagstaff (k : ℕ) : Prop := 3 ∣ 2 ^ k + 1 ∧ ((2 ^ k + 1) / 3).Prime

/-- A001045, the Jacobsthal numbers. -/
def jacobsthal : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => jacobsthal (n + 1) + 2 * jacobsthal n

/-- Exponents for which 2^k + 1 is a product of two distinct primes. -/
def IsA073936 (k : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ 2 ^ k + 1 = p * q

theorem main :
    (∀ k : ℕ, Odd k → IsTerm k → k.Prime) ∧
    (∀ k : ℕ, Odd k ∧ IsTerm k ↔ IsWagstaff k) ∧
    (∀ k : ℕ, Odd k → (IsTerm k ↔ (jacobsthal k).Prime)) ∧
    (∀ k p : ℕ, p.Prime → 2 ^ k + 1 = p ^ 2 → p = 3 ∧ k = 3) ∧
    (IsTerm 3 ∧ ¬ IsA073936 3 ∧ ∀ k : ℕ, k ≠ 3 → (IsTerm k ↔ IsA073936 k)) ∧
    (∀ k ∈ ([267017, 269987, 374321, 986191, 4031399, 4101572, 13347311, 13372531] : List ℕ),
      IsTerm k) ∧
    (∃ earlier : Finset ℕ, 57 ≤ earlier.card ∧ ∀ k ∈ earlier, k < 267017 ∧ IsTerm k) := by
  sorry

end OMA.S_oeis_a092559
