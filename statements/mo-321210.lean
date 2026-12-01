import Mathlib

/-!
# Reversing factors preserves characteristic coefficients

For square integer matrices A,B of the same size, AB and BA have the same
characteristic polynomial, hence the same middle coefficients. This gives
an operation relevant to the question without requiring either factor to be
invertible. Mathlib uses det(tI-M); for equal-sized matrices this differs
from the question's det(M-tI) by the same overall sign for both matrices.

Source: https://mathoverflow.net/questions/321210
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_321210

theorem main : ∀ n : ℕ, ∀ A B : Matrix (Fin n) (Fin n) ℤ,
    (A * B).charpoly = (B * A).charpoly := by sorry

end OMA.S_mo_321210