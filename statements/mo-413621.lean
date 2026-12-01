import Mathlib

/-!
# Smooth scalar conjugation cannot be applied continuously to diagonalizable matrices

Source: https://mathoverflow.net/questions/413621.

On complex-diagonalizable matrices, the prescribed calculus for the smooth
function `z ↦ conj z` sends `P D P⁻¹` to `P (conj D) P⁻¹`. This calculus
is not even continuous at the zero matrix *within the diagonalizable locus*:
there are two sequences of diagonalizable 3 by 3 matrices tending to zero
whose prescribed images have distinct limits. Thus no continuous extension
can agree with this prescription, independently of any choice on Jordan blocks.
-/
namespace OMA.S_mo_413621
open Filter Matrix
open scoped Topology

abbrev M := Matrix (Fin 3) (Fin 3) ℂ

def ConjImage (A B : M) : Prop :=
  ∃ (P : M) (d : Fin 3 → ℂ), P.det ≠ 0 ∧
    A * P = P * diagonal d ∧ B * P = P * diagonal (fun j => star (d j))

theorem main : ∃ A B : Bool → ℕ → M, ∃ L : Bool → M,
    L false ≠ L true ∧ ∀ b,
      (∀ n, ConjImage (A b n) (B b n)) ∧
      Tendsto (A b) atTop (𝓝 0) ∧ Tendsto (B b) atTop (𝓝 (L b)) := by
  sorry

end OMA.S_mo_413621
