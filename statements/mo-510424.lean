import Mathlib

/-!
# Remainders along paths in Pascal's triangle

Source: https://mathoverflow.net/questions/510424

At each candidate node, taking its binomial coefficient moves up one row
without changing columns. Skipping it moves up one row and left one column.
When one unit remains the last term is in column zero. `walk` records the
sum of the selected terms in rows strictly smaller than M. Once the path is
already in those rows, the entire remaining value contributes.

The displayed recurrence places the final unit of the example `(8, 5, 50)`
in row 0, while the diagram highlights it in row 1. This definition follows the
recurrence. Both conventions give the two stated remainders 15 and 5.

The original question uses a one-sided last inequality, and permits either
sign for the nonzero integer coefficients. Both occurrences of the remainder
require `x` to be less than the binomial coefficient at their respective
index, as in the domain of the source construction. The question is motivated
by the Pascal adic transformation.
-/

namespace OMA.S_mo_510424

def walk (M : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, r => if 0 < M then r else 0
  | n+1, k, r =>
    if n+1 < M then r
    else if r = 1 then if n+1-k < M then 1 else 0
    else if (n+1).choose k < r then walk M n k (r-(n+1).choose k)
    else walk M n (k-1) r

def remainder (N k M x : ℕ) : ℕ := walk M (N-1) (k-1) x

noncomputable def mass (N : ℕ) (K : Finset (Fin (N+1))) : ℝ :=
  (∑ k ∈ K, (N.choose k.val : ℝ)) / 2^N

theorem main : ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
    Set.Infinite {M : ℕ | 0 < M ∧ ∃ (N x : ℕ), M < N ∧ N < x ∧
      ∃ (φ : Equiv.Perm (Fin (N+1))) (K : Finset (Fin (N+1))),
        Disjoint K (K.image φ) ∧ α < min (mass N K) (mass N (K.image φ)) ∧
        ∀ k ∈ K, x < N.choose k.val ∧ x < N.choose (φ k).val ∧
          |((φ k).val : ℝ) - k.val| < β ∧
          ∃ c d : ℤ, c ≠ 0 ∧ d ≠ 0 ∧ |(c : ℝ) - d| < β ∧
            (c : ℝ) * remainder N k.val M x + (d : ℝ) * remainder N (φ k).val M x < β} := by
  sorry

end OMA.S_mo_510424
