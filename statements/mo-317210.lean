import Mathlib

/-!
# MathOverflow 317210: An Ehrhart positivity question related to Schur polynomials

Source: https://mathoverflow.net/questions/317210
Credit: Sudharsan Rajendiran

For partitions `μ ⊆ λ` and `k ≥ 1`, the map `n ↦ s_{nλ/nμ}(1, …, 1) = |SSYT(nλ/nμ, k)|` (the number
of semistandard tableaux of the dilated skew shape with entries at most `k`) is a polynomial in
`n` (the Ehrhart polynomial of a Gelfand-Tsetlin polytope). For straight shapes (`μ = ∅`) the
hook-content formula shows that its coefficients are nonnegative; the asker asks for an argument
proving that this polynomial has nonnegative coefficients for skew shapes as well. We state this
claim.

Conventions: partitions are weakly decreasing lists of natural numbers, with
`μ.length ≤ λ.length` and `μᵢ ≤ λᵢ` (missing parts of `μ` are `0`). The cells of `nλ/nμ` are the
pairs `(i, j)` with `i < λ.length` and `n μᵢ ≤ j < n λᵢ`. A semistandard filling assigns to each
cell a value in `Fin k` (standing for `1, …, k`), weakly increasing along rows and strictly
increasing down columns. We ask for a polynomial with nonnegative rational coefficients agreeing
with the count for all `n ≥ 1` (if the polytope is empty the count is `0` for `n ≥ 1`).
-/

namespace OMA.S_mo_317210

/-- The cells of the skew shape `nλ/nμ`. -/
def cells (lam mu : List ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range lam.length).biUnion fun i =>
    (Finset.Ico (n * mu.getD i 0) (n * lam.getD i 0)).image fun j => (i, j)

open Classical in
/-- The number of semistandard tableaux of shape `nλ/nμ` with entries in `{1, …, k}`. -/
noncomputable def numSSYT (lam mu : List ℕ) (k n : ℕ) : ℕ :=
  ((Finset.univ : Finset ({c // c ∈ cells lam mu n} → Fin k)).filter fun T =>
    (∀ a b : {c // c ∈ cells lam mu n}, a.1.1 = b.1.1 → a.1.2 + 1 = b.1.2 → T a ≤ T b) ∧
    (∀ a b : {c // c ∈ cells lam mu n}, a.1.1 + 1 = b.1.1 → a.1.2 = b.1.2 → T a < T b)).card

theorem main :
    ∀ (k : ℕ) (lam mu : List ℕ), lam.Pairwise (· ≥ ·) → mu.Pairwise (· ≥ ·) →
      mu.length ≤ lam.length → (∀ i, mu.getD i 0 ≤ lam.getD i 0) →
      ∃ P : Polynomial ℚ, (∀ i, 0 ≤ P.coeff i) ∧
        ∀ n : ℕ, 1 ≤ n → P.eval (n : ℚ) = (numSSYT lam mu k n : ℚ) := by
  sorry

end OMA.S_mo_317210
