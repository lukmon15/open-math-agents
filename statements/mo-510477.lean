import Mathlib

/-!
# Bounded prime debt in the even-sopfr gap sequence

Source: https://mathoverflow.net/questions/510477
Credit: @SwetoFill
-/

namespace OMA.S_mo_510477

/-- The sequence starts at index zero and sums prime factors with multiplicity. -/
noncomputable def evenSopfr (i : ℕ) : ℕ :=
  Nat.nth (fun n => 2 ≤ n ∧ Even n.primeFactorsList.sum) i

noncomputable def gap (i : ℕ) : ℕ := evenSopfr (i + 1) - evenSopfr i

noncomputable def firstGap (p : ℕ) : ℕ := sInf {i : ℕ | gap i = p}

/-- The time from the appearance of all smaller primes to the first appearance of `p`.
If `p` has already appeared at that time, the debt is zero. -/
noncomputable def debt (p : ℕ) : ℕ :=
  firstGap p - ((Finset.range p).filter Nat.Prime).sup firstGap

/-- Every prime occurs as a gap, and prime debts have a uniform bound. -/
theorem main : ∃ C : ℕ, ∀ p : ℕ, p.Prime →
    (∃ i : ℕ, gap i = p) ∧ debt p ≤ C := by
  sorry

end OMA.S_mo_510477
