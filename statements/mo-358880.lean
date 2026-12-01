import Mathlib

/-!
# Divisors of shifted geometric progressions

Source: https://mathoverflow.net/questions/358880
Credit: @jaredwilder

READING CHOICES:
- a and k are natural numbers with a >= 1 and k >= 2; b is an arbitrary integer,
  exactly as the source states. In particular the source does not exclude b = 0.
- The exponent i starts at 1.
- P is the set of prime numbers dividing at least one a*k^i+b.
- Prime relative density is interpreted in the positive lower-relative-density sense
  that the asker explicitly uses to infer a bound comparable to x/log x.
- The counting interval is 1..x, represented by Finset.range (x+1).
- This formalizes the first and sharpest question, not the later weaker growth guess.
-/
namespace OMA.S_mo_358880

def HitPrime (a k : ℕ) (b : ℤ) (p : ℕ) : Prop :=
  p.Prime ∧ ∃ i : ℕ, 1 ≤ i ∧ (p : ℤ) ∣ (a : ℤ) * (k : ℤ) ^ i + b

noncomputable def primeCount (x : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter (fun p : ℕ => p.Prime)).card

noncomputable def hitCount (a k : ℕ) (b : ℤ) (x : ℕ) : ℕ := by
  classical
  exact ((Finset.range (x + 1)).filter (HitPrime a k b)).card

def PositiveRelDensity (a k : ℕ) (b : ℤ) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ᶠ x : ℕ in Filter.atTop,
      c * (primeCount x : ℝ) ≤ (hitCount a k b x : ℝ)

/-- The author's question whether P always has positive relative density among primes. -/
theorem main :
    ∀ (a k : ℕ) (b : ℤ), 1 ≤ a → 2 ≤ k → PositiveRelDensity a k b := by
  sorry

end OMA.S_mo_358880
