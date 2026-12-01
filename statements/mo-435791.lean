import Mathlib

/-!
# A finite row-selection procedure for Hilbert 90 over the reals

Source: https://mathoverflow.net/questions/435791

Given a complex matrix z with z times its entrywise conjugate equal to
the identity, the question asks for a procedure to find invertible g with
entrywise conjugate of g equal to gz. It specifies a preferred answer for
the two-by-two swap matrix.

## Formalization notes

For each row, the procedure tries the corresponding row of either
I + conjugate(z) or i times (I − conjugate(z)). A finite set specifies the
rows that use the first choice. The theorem guarantees that testing the
finitely many choices for a nonzero determinant succeeds and verifies
the preferred matrix on the stated two-by-two example. The cocycle
equation already implies invertibility of z.
-/

open scoped Matrix

namespace OMA.S_mo_435791

def entryConj (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →+* Matrix (Fin n) (Fin n) ℂ :=
  (starRingEnd ℂ).mapMatrix

/-- Assemble a candidate from the two available choices for each row. -/
def rowCandidate {n : ℕ} (z : Matrix (Fin n) (Fin n) ℂ) (s : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    if i ∈ s then (1 + entryConj n z) i j else Complex.I * (1 - entryConj n z) i j

theorem main :
    (∀ (n : ℕ) (z : Matrix (Fin n) (Fin n) ℂ), z * entryConj n z = 1 →
      ∃ s : Finset (Fin n), (rowCandidate z s).det ≠ 0 ∧
        entryConj n (rowCandidate z s) = rowCandidate z s * z) ∧
    rowCandidate (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) {0} =
      !![1, 1; -Complex.I, Complex.I] := by
  sorry

end OMA.S_mo_435791
