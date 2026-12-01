import Mathlib

/-!
# A390878: Convolution of A000041 and A237271

Source: https://oeis.org/A390878
Credit: @hulkholden

For n >= 1 the conjecture identifies this convolution with the total
number of 2-dense divisor sublists in the integer list associated with
the partitions of n. We use the source author's explicit convention:
row n of A176206 contains each k=1,...,n exactly p(n-k) times, in
nonincreasing order, where p is A000041 and p(0)=1. Replacing every
occurrence by its positive divisor list gives all parts of all
partitions of n, with multiplicity. See the correspondence explained in
https://oeis.org/A176206, https://oeis.org/A338156 and
https://oeis.org/A221529 (linked from A390878).

A 2-dense sublist is a maximal nonempty contiguous block in a sorted
divisor list whose successive entries x,y satisfy y <= 2*x. Count each
block separately for each occurrence of its integer; singleton blocks
count, and blocks never join two different divisor lists. This is the
definition in https://oeis.org/A237271, Conjecture 2.

A237271 is independently defined by its published arithmetic formula:
one plus the number of consecutive divisor pairs (x,y) with y odd and
2*x <= y. It is not defined here to be the block count. The equality of
these two local counts has a public AlphaProof Nexus proof; A390878 is the corresponding finite
weighted-list identity.
https://github.com/google-deepmind/alphaproof-nexus-results/blob/main/APNOutputs/OEIS/oeis_a237271_conjecture_2.lean
-/

namespace OMA.S_oeis_a390878

/-- A000041, including the empty partition at zero. -/
noncomputable def partitionCount (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- Positive divisors, in increasing order. -/
def sortedDivisors (k : ℕ) : List ℕ := k.divisors.sort (· ≤ ·)

/-- The arithmetic formula for A237271 at a positive index. -/
def a237271 (k : ℕ) : ℕ :=
  1 + (sortedDivisors k).consecutivePairs.countP
    fun p => decide (Odd p.2 ∧ 2 * p.1 ≤ p.2)

/-- The convolution defining A390878, indexed from one. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((List.range n).map fun j => partitionCount (n - (j + 1)) * a237271 (j + 1)).sum

/-- Row n of A176206: k occurs p(n-k) times, from n down to one. -/
noncomputable def integerRow (n : ℕ) : List ℕ :=
  (List.range n).reverse.flatMap fun j =>
    List.replicate (partitionCount (n - (j + 1))) (j + 1)

/-- Maximal contiguous 2-dense blocks of one integer's divisor list. -/
def denseBlocks (k : ℕ) : List (List ℕ) :=
  (sortedDivisors k).splitBy fun x y => decide (y ≤ 2 * x)

/-- Count blocks separately in every divisor list represented by the row. -/
noncomputable def totalDenseBlocks (n : ℕ) : ℕ :=
  ((integerRow n).map fun k => (denseBlocks k).length).sum

/-- The conjectured interpretation of A390878, for its positive indices. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a n = totalDenseBlocks n := by
  sorry

end OMA.S_oeis_a390878
