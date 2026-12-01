import Mathlib

/-!
A periodic orbit for the matrix Van der Pol equation

Source: https://mathoverflow.net/questions/254235

Part 2 asks whether the system $X'=Y-(X^3-X)$, $Y'=-X$ on pairs of real
$2\times 2$ matrices has a periodic orbit that avoids the set of pairs of
diagonal matrices.

Formalization notes:
* A solution is defined for all real times. The two matrix differential equations
  are stated entrywise with `HasDerivAt`, which is equivalent to differentiation
  of the matrix-valued functions in this finite-dimensional space.
* A periodic orbit is a nonconstant solution with a common positive period.
* The avoided set consists of pairs for which both matrices are diagonal, as
  expressed by `Matrix.IsDiag`.
-/

namespace OMA.S_mo_254235

theorem main : ∃ (X Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (T : ℝ),
    0 < T ∧ Function.Periodic X T ∧ Function.Periodic Y T ∧
    (∃ s t, (X s, Y s) ≠ (X t, Y t)) ∧
    (∀ t i j,
      HasDerivAt (fun s => X s i j) ((Y t - (X t ^ 3 - X t)) i j) t ∧
      HasDerivAt (fun s => Y s i j) ((-X t) i j) t) ∧
    ∀ t, ¬ ((X t).IsDiag ∧ (Y t).IsDiag) := by
  sorry

end OMA.S_mo_254235
