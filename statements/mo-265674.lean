import Mathlib

/-!
# Equality constraints in mixed-integer optimization

Source: https://mathoverflow.net/questions/265674
Credit: @jaredwilder

READING CHOICES (say every choice you made turning the source into Lean, one per line):
- Variables: x : Fin n → ℝ, y : Fin m → ℤ (used through its cast to ℝ).
- Constraints Ax + By ≤ b (p rows) and Cx + Dy = γ (q rows), with `Matrix.mulVec` and the
  pointwise order on vectors.
- Why equality constraints are absent from the literature is read as the precise fact given in
  the answers: every such MIP has exactly the same feasible set (hence the same objective values
  and optimum) as a MIP with inequality constraints only, A'x + B'y ≤ b' with p + q + q rows.
-/

namespace OMA.S_mo_265674

/-- Feasible set of the MIP with equality constraints. -/
def feas {n m p q : ℕ} (A : Matrix (Fin p) (Fin n) ℝ) (B : Matrix (Fin p) (Fin m) ℝ) (b : Fin p → ℝ)
    (C : Matrix (Fin q) (Fin n) ℝ) (D : Matrix (Fin q) (Fin m) ℝ) (γ : Fin q → ℝ) :
    Set ((Fin n → ℝ) × (Fin m → ℤ)) :=
  {z | A.mulVec z.1 + B.mulVec (fun j => (z.2 j : ℝ)) ≤ b ∧
       C.mulVec z.1 + D.mulVec (fun j => (z.2 j : ℝ)) = γ}

theorem main :
    ∀ {n m p q : ℕ} (A : Matrix (Fin p) (Fin n) ℝ) (B : Matrix (Fin p) (Fin m) ℝ) (b : Fin p → ℝ)
      (C : Matrix (Fin q) (Fin n) ℝ) (D : Matrix (Fin q) (Fin m) ℝ) (γ : Fin q → ℝ),
      ∃ (A' : Matrix (Fin (p + q + q)) (Fin n) ℝ) (B' : Matrix (Fin (p + q + q)) (Fin m) ℝ)
        (b' : Fin (p + q + q) → ℝ),
        feas A B b C D γ =
          {z | A'.mulVec z.1 + B'.mulVec (fun j => (z.2 j : ℝ)) ≤ b'} := by
  sorry

end OMA.S_mo_265674
