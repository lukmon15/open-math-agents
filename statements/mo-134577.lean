import Mathlib

/-!
# Statistics on partitions equidistributed with number of even parts

Source: https://mathoverflow.net/questions/134577
Credit: @zarnab222-dev

The source states: for a partition of n, the number e of even parts is equidistributed on the partitions of n
with (1) the largest part that occurs more than once, and (2) the sum over i of floor(a_i / 2), where a_i is
the number of occurrences of i (it also lists a third statistic, not stated here).
This states the case n <= 8 of claims (1) and (2): for every k, the number of partitions of n with e = k
equals the number with statistic (1) equal to k, and equals the number with statistic (2) equal to k.
A partition of n is encoded by its multiplicity vector: a : Fin n -> N, where a i is the number of parts equal
to i + 1, subject to sum (i + 1) a_i = n (this is a bijection with the partitions of n; a_i <= n / (i + 1)
holds automatically, so the finite cube below loses nothing). Parts are counted with multiplicity in e.
Convention for (1): when no part occurs more than once the statistic is 0 (the supremum of the empty set);
this is the convention under which the claim holds.
-/

namespace OMA.S_mo_134577

/-- The partitions of `n`, as multiplicity vectors: `a i` is the number of parts equal to `i + 1`. -/
def partitions (n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun i : Fin n => Finset.range (n / (i.val + 1) + 1)).filter
    fun a => ∑ i, (i.val + 1) * a i = n

/-- The number of even parts, counted with multiplicity. -/
def evenParts {n : ℕ} (a : Fin n → ℕ) : ℕ := ∑ i, if Even (i.val + 1) then a i else 0

/-- Statistic (1): the largest part occurring more than once, or 0 if there is none. -/
def largestRepeated {n : ℕ} (a : Fin n → ℕ) : ℕ :=
  (Finset.univ.filter fun i => 2 ≤ a i).sup fun i => i.val + 1

/-- Statistic (2): the sum over i of floor(a_i / 2). -/
def halfMult {n : ℕ} (a : Fin n → ℕ) : ℕ := ∑ i, a i / 2

theorem main : ∀ n ≤ 8, ∀ k : ℕ,
    ((partitions n).filter fun a => evenParts a = k).card =
        ((partitions n).filter fun a => largestRepeated a = k).card ∧
      ((partitions n).filter fun a => evenParts a = k).card =
        ((partitions n).filter fun a => halfMult a = k).card := by
  sorry

end OMA.S_mo_134577
