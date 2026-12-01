import Mathlib

/-!
# MO 448538: Bounds on the coin-flipping degree

For a polynomial `p : Polynomial ℝ` mapping `[0, 1]` to `[0, 1]` with `0 < p(x) < 1` on
`(0, 1)`, its coin-flipping degree is the smallest `n` such that its degree-`n` Bernstein
coefficients all lie in `[0, 1]`. Does there exist an upper bound on the coin-flipping degree
depending only on the algebraic degree of `p`?
-/

namespace OMA.S_mo_448538

/-- A polynomial `p` has a valid degree-`n` Bernstein form if it can be written in the degree-`n`
Bernstein basis with all coefficients in `[0, 1]`. -/
def HasValidBernsteinForm (p : Polynomial ℝ) (n : ℕ) : Prop :=
  ∃ b : Fin (n + 1) → ℝ,
    (∀ k, b k ∈ Set.Icc (0 : ℝ) 1) ∧
    p = ∑ k : Fin (n + 1),
      Polynomial.C (b k * (n.choose k.val : ℝ)) *
        Polynomial.X ^ k.val * (1 - Polynomial.X) ^ (n - k.val)

/-- Conjectured degree-only upper bound on the coin-flipping degree. -/
theorem main :
    ∃ B : ℕ → ℕ, ∀ p : Polynomial ℝ,
      (∀ x ∈ Set.Icc (0 : ℝ) 1, p.eval x ∈ Set.Icc (0 : ℝ) 1) →
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, p.eval x ∈ Set.Ioo (0 : ℝ) 1) →
      ∃ n ≤ B p.natDegree, HasValidBernsteinForm p n := by
  sorry

end OMA.S_mo_448538
