import Mathlib

/-!
# A265262: the Erdős-Turán conjecture that the profile of an additive basis is unbounded

Source: https://oeis.org/A265262
Credit: @trnorga

For a set `A` of nonnegative integers, the entry defines `pA(n)` as the number of pairs `(x, y)`
of elements of `A` with `n = x + y` and `x <= y`, and calls the resulting sequence `pA` the
profile of `A`. An order 2 additive basis of `ℕ` is a set whose profile has no zero, i.e. every
`n` is a sum of two elements of `A`. The entry records the conjecture of Erdős and Turán (1941)
that the profile of a basis is always unbounded, and notes that it is still undecided; it fails
exactly when the tree of hemitropic sequences that A265262 reads by rows has an infinite bounded
branch with no zeros.

`main` states the conjecture literally: if `pA(n) > 0` for every `n`, then `pA` is unbounded.
The entry's tree restricts attention to sets `A` containing `0` and `1`; that restriction is not
part of the conjecture as the entry words it, so it is not imposed here.

The profile below is the entry's formula `pA(n) = Sum_{k=0..floor(n/2)} u(k)*u(n-k)`. Computing it
that way reproduces the b-file terms of A265262 (first 200 terms) via the tree's convention that
`0` is always in `A`.
-/

namespace OMA.S_oeis_a265262

/-- `profile A n`: the number of pairs `(x, y)` of elements of `A` with `x <= y` and `x + y = n`. -/
noncomputable def profile (A : Set ℕ) (n : ℕ) : ℕ :=
  (by
    classical
    exact ((Finset.range (n / 2 + 1)).filter (fun x => x ∈ A ∧ n - x ∈ A)).card)

theorem main : ∀ A : Set ℕ, (∀ n : ℕ, 0 < profile A n) → ∀ N : ℕ, ∃ n : ℕ, N < profile A n := by
  sorry

end OMA.S_oeis_a265262
