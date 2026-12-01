import Mathlib

/-!
# A201051: Record (maximal) gaps between prime septuplets (p, p+2, p+6, p+8, p+12, p+18, p+20).

Source: https://oeis.org/A201051
Credit: @trnorga

The entry lists the record gaps between prime septuplets; `a(n)` is the gap between the initial
prime of the `n`-th septuplet and that of the following one, whenever that gap is larger than every
preceding gap. The conjecture recorded in the Formula section is

  Gaps between prime septuplets are smaller than `0.02 * (log p)^8`, where `p` is the prime at the
  end of the gap,

with the entry noting: `There is no rigorous proof of this formula. The O(log^8(p)) growth rate is
suggested by numerical data and heuristics based on probability considerations.`  `log` is the
natural logarithm, and the `0.02` is transcribed as `1/50`.

`main` states that formula quantitatively: every gap between consecutive septuplets (not merely the
record gaps that this entry tabulates) is below `(1/50) * (Real.log q)^8`, where `q` is the initial
prime of the later septuplet, i.e. the prime at the end of the gap. Since `x ↦ (1/50)*(log x)^8` is
increasing, the record-gap version recorded by A201051 is the special case of this statement in
which each gap is required to exceed all previous ones, so this is the same claim with the record
hypothesis dropped rather than a different one.

Data check: the definition below reproduces the entry's own terms. Sieving the primes below `10^10`
gives 234 septuplet starts whose 233 consecutive gaps have running maxima
165690, 903000, 10831800, 13773480, 22813770, 31090080, 43751820, 60881310, 86746170, 118516860,
239951250, 281573040, matching the first 12 terms of the b-file, and the largest observed ratio
gap `/\` bound is `0.289` (at the gap 239951250 ending at 1699221521), so no small counterexample
is known.
-/

namespace OMA.S_oeis_a201051

/-- A prime septuplet: seven primes in the pattern `(p, p+2, p+6, p+8, p+12, p+18, p+20)`, one of
the two densest admissible constellations of seven primes (A022009, A022010). -/
def IsSeptuplet (p : ℕ) : Prop :=
  Nat.Prime p ∧ Nat.Prime (p + 2) ∧ Nat.Prime (p + 6) ∧ Nat.Prime (p + 8) ∧
    Nat.Prime (p + 12) ∧ Nat.Prime (p + 18) ∧ Nat.Prime (p + 20)

/-- `p` and `q` are the initial primes of two consecutive septuplets: each starts a septuplet and no
septuplet starts strictly between them. The gap between the septuplets is then `q - p`, and `q` is
the prime at the end of the gap. -/
def ConsecutiveSeptuplets (p q : ℕ) : Prop :=
  IsSeptuplet p ∧ IsSeptuplet q ∧ p < q ∧ ∀ r : ℕ, IsSeptuplet r → p < r → q ≤ r

/-- The formula conjectured in OEIS A201051: every gap between consecutive prime septuplets is
smaller than `0.02 * (log p)^8`, `p` being the prime at the end of the gap. -/
theorem main :
    ∀ p q : ℕ, ConsecutiveSeptuplets p q →
      ((q : ℝ) - (p : ℝ)) < ((1 : ℝ) / 50) * (Real.log (q : ℝ)) ^ 8 := by
  sorry

end OMA.S_oeis_a201051
