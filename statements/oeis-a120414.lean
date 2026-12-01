import Mathlib

/-!
# The diagonal Ramsey number conjecture recorded in OEIS A120414

Source: https://oeis.org/A120414 (Jeff Boscole, OEIS Foundation, CC BY-SA 4.0)
Credit: @saphitv

The conjecture identifies the sequence given by the ceiling formula with the
diagonal two-colour Ramsey numbers. A clique in the complement of a simple
graph is an independent set in the original graph.
-/

namespace OMA.S_oeis_a120414

/-- The proposed value at index `n`. The exponent is signed, since it is −1 at index 2. -/
def proposed (n : ℕ) : ℕ :=
  if n ≤ 1 then n
  else ⌈(3 / 2 : ℚ) ^ ((n : ℤ) - 3) * (n : ℚ) * ((n : ℚ) - 1)⌉₊

/-- The proposed value is the least order at which every graph has either a
clique or an independent set of size `n`. -/
theorem main : ∀ n : ℕ,
    IsLeast {N : ℕ | ∀ G : SimpleGraph (Fin N), ∃ s : Finset (Fin N),
      G.IsNClique n s ∨ Gᶜ.IsNClique n s} (proposed n) := by
  sorry

end OMA.S_oeis_a120414
