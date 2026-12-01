import Mathlib

/-!
# OEIS A349937. Odd exponents giving a strict local maximum in divisor counts

Source: https://oeis.org/A349937
Credit: @retiredrats

The entry compares the local maxima of A309906 with those of the limit inferior of
the divisor count along the primes. We use the formulas in https://oeis.org/A309906
and https://oeis.org/A079612 to define the first sequence independently of that limit.
-/

namespace OMA.S_oeis_a349937

/-- The fixed modulus A079612, written using the prime factorization from the OEIS entry. -/
def fixedModulus (n : ℕ) : ℕ :=
  if Odd n then 2
  else
    2 ^ (n.factorization 2 + 2) *
      ((Finset.Icc 3 (n + 1)).filter (fun p => p.Prime ∧ p - 1 ∣ n)).prod
        (fun p => p ^ (n.factorization p + 1))

/-- A309906 is the divisor count of the fixed modulus times two to the divisor count of n. -/
def predictedCount (n : ℕ) : ℕ :=
  (fixedModulus n).divisors.card * 2 ^ n.divisors.card

/-- Take the limit inferior of the divisor count of `p ^ k - 1` over the increasing primes. -/
noncomputable def primeLiminf (k : ℕ) : ℕ∞ :=
  Filter.liminf (fun i : ℕ => (((Nat.nth Nat.Prime i) ^ k - 1).divisors.card : ℕ∞)) Filter.atTop

/-- An odd exponent greater than one is a strict local maximum for one sequence iff it is for the other. -/
theorem main : ∀ k : ℕ, 1 < k → Odd k →
    ((predictedCount (k - 1) < predictedCount k ∧ predictedCount (k + 1) < predictedCount k) ↔
     (primeLiminf (k - 1) < primeLiminf k ∧ primeLiminf (k + 1) < primeLiminf k)) := by
  sorry

end OMA.S_oeis_a349937
