import Mathlib

/-!
# A306759: Decimal expansion of the sum of reciprocals of Brazilian primes, also called the Brazilian primes constant.

Source: https://oeis.org/A306759
Credit: @sobrien032

"According to the Goormaghtigh conjecture, there are only two Brazilian primes which are twice
Brazilian: 31 = (111)5 = (11111)2 and 8191 = (111)90 = (1111111111111)2.
The reciprocals of these two numbers are counted only once in the sum."

A125134 defines a Brazilian representation of `n` to have all digits equal in a base `b` with
`1 < b < n - 1`. The inequality `b + 1 < n` expresses the upper bound over the naturals.
`Nat.digits` lists the digits least significant first, without leading zeros. The order does
not affect equality of digits or any of the four displayed strings of ones. In this comment,
twice Brazilian means Brazilian in two distinct admissible bases.

A085104 defines Brazilian primes as primes of the form `1 + b + ... + b^k` with `b > 1`
and `k > 1`. Write `m = k + 1` for the length, so `m > 2`. In an admissible equal-digit
representation of a prime, the common digit divides the prime and is smaller than the prime,
so it is 1. The upper bound on the base excludes the two-digit repunit `b + 1`.

The linked Goormaghtigh conjecture says that for bases `x > y > 1` and lengths `m, n > 2`,
equality of `(x^m - 1)/(x - 1)` and `(y^n - 1)/(y - 1)` has only the solutions
`(x, y, m, n) = (5, 2, 3, 5)` and `(90, 2, 3, 13)`. The quotients are written as geometric
sums. The classification and the four displayed representations are under this hypothesis.

A306759 has offset `0,1`. Index 0 denotes the tenths digit, 3, and the second offset records
that this first term already exceeds 1. The source formula uses A085104 from index 1, starting
with 7. Indexing the real series directly by distinct prime values gives the same terms and
works even if there are finitely many Brazilian primes. The decimal digits are outside the
quoted claim. The counting rule is unconditional: the two reciprocals appear as separate
terms and the remaining series omits both primes.
-/

namespace OMA.S_oeis_a306759

/-- The value of a length-`m` string of ones in base `b`. -/
def repunit (b m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, b ^ i

/-- The Goormaghtigh conjecture with the larger base first. -/
def GoormaghtighConjecture : Prop :=
  ∀ x y m n : ℕ, 1 < y → y < x → 2 < m → 2 < n →
    repunit x m = repunit y n →
      (x = 5 ∧ y = 2 ∧ m = 3 ∧ n = 5) ∨ (x = 90 ∧ y = 2 ∧ m = 3 ∧ n = 13)

/-- A Brazilian representation uses equal digits and an admissible base. -/
def IsBrazilianInBase (n b : ℕ) : Prop :=
  1 < b ∧ b + 1 < n ∧ ∀ i ∈ Nat.digits b n, ∀ j ∈ Nat.digits b n, i = j

/-- The number is Brazilian in two distinct bases. -/
def IsTwiceBrazilian (n : ℕ) : Prop :=
  ∃ b c : ℕ, b ≠ c ∧ IsBrazilianInBase n b ∧ IsBrazilianInBase n c

/-- Membership in A085104. -/
def IsBrazilianPrime (p : ℕ) : Prop :=
  p.Prime ∧ ∃ b m : ℕ, 1 < b ∧ 2 < m ∧ p = repunit b m

open Classical in
/-- A prime value has a single reciprocal term, regardless of its representations. -/
noncomputable def reciprocalTerm (p : ℕ) : ℝ :=
  if IsBrazilianPrime p then 1 / (p : ℝ) else 0

/-- The sum whose decimal expansion is A306759. -/
noncomputable def brazilianPrimeConstant : ℝ :=
  ∑' p : ℕ, reciprocalTerm p

/-- The conditional classification, the stated digit strings, and the reciprocal counting rule. -/
theorem main :
    (GoormaghtighConjecture →
      (∀ p : ℕ, (p.Prime ∧ IsTwiceBrazilian p) ↔ p = 31 ∨ p = 8191) ∧
      Nat.digits 5 31 = List.replicate 3 1 ∧
      Nat.digits 2 31 = List.replicate 5 1 ∧
      Nat.digits 90 8191 = List.replicate 3 1 ∧
      Nat.digits 2 8191 = List.replicate 13 1) ∧
    brazilianPrimeConstant = 1 / 31 + 1 / 8191 +
      (∑' p : ℕ, if p = 31 ∨ p = 8191 then 0 else reciprocalTerm p) := by
  sorry

end OMA.S_oeis_a306759
