import Mathlib

/-!
# A308047: the Lagarias inequality for dihedral groups

Source: https://oeis.org/A308047
Credit: @harryxo

The entry asks whether the sum of subgroup indices in the dihedral group of order
(2n) is bounded by (H+exp(H)log(H)), where (H) sums (1/(1+ell(g))) over
group elements and (ell(g)) is word length with respect to a generating set.

Formalization notes:
* The group is Mathlib's `DihedralGroup n` with `n > 0`.
* Word length counts words in the specified generators. This is the word convention
  in the linked MathOverflow question, where the single generator (+1) of a cyclic
  group gives the usual harmonic number. For finite groups, every generating set
  generates by such words since inverses of generators are nonnegative powers.
* The subgroup-index sum is expressed by the OEIS formula
  (sigma_2(n)+2sigma_1(n)=sum_{dmid n}(d^2+2d)).
-/

namespace OMA.S_oeis_a308047

/-- Length of a shortest word over the generating set. -/
noncomputable def wordLength {n : ℕ} (S : Set (DihedralGroup n)) (g : DihedralGroup n) : ℕ :=
  sInf {k | ∃ w : List (DihedralGroup n), (∀ x ∈ w, x ∈ S) ∧ w.prod = g ∧ w.length = k}

/-- The harmonic sum of the group with respect to the given generators. -/
noncomputable def groupHarmonic {n : ℕ} [NeZero n] (S : Set (DihedralGroup n)) : ℝ :=
  ∑ g : DihedralGroup n, 1 / ((wordLength S g : ℝ) + 1)

/-- The subgroup-index sum, expressed by the divisor-sum formula in A308047. -/
def indexSum (n : ℕ) : ℕ := ∑ d ∈ n.divisors, (d ^ 2 + 2 * d)

theorem main : ∀ (n : ℕ) [NeZero n] (S : Set (DihedralGroup n)),
    (∀ g : DihedralGroup n, ∃ w : List (DihedralGroup n), (∀ x ∈ w, x ∈ S) ∧ w.prod = g) →
    (indexSum n : ℝ) ≤ groupHarmonic S + Real.exp (groupHarmonic S) * Real.log (groupHarmonic S) := by
  sorry

end OMA.S_oeis_a308047
