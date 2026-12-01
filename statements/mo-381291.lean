import Mathlib

/-!
# Conjectured symmetry of generalized Radon-Hurwitz numbers (MathOverflow 381291)

Source: https://mathoverflow.net/questions/381291
Credit: Sudharsan Rajendiran

The generalized Radon-Hurwitz number `ρ(m, n)` is the maximal dimension of a linear subspace
contained in `Q_(m,n)`, the set of real `m × n` matrices `A` with `A Aᵀ = λ I_m` for some
`λ ∈ ℝ`. From the table of known values, the asker conjectures, for every `k`:

1. for `(m, n) ∈ [1, 2^k] × [2^k, 2^(k+1) - 1]`: `ρ(m, n) = ρ(2^(k+1) - n, 2^(k+1) - m)`;
2. for `(m, n) ∈ [2^k + 1, 2^(k+1)] × [2^k, 2^(k+1) - 1]`: `ρ(m, n) = ρ(3·2^k - n, 3·2^k - m)`.

We state both parts as a conjunction. (The stronger isomorphism version (3) in the question
is not made precise there and is not stated.) The subtractions are in `ℕ` but never truncate
under the stated ranges.
-/

namespace OMA.S_mo_381291

/-- `Q_(m,n)`: real `m × n` matrices `A` with `A Aᵀ = λ I_m` for some real `λ`. -/
def Q (m n : ℕ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  {A | ∃ c : ℝ, A * A.transpose = c • (1 : Matrix (Fin m) (Fin m) ℝ)}

/-- The generalized Radon-Hurwitz number: the largest dimension of a subspace inside `Q_(m,n)`. -/
noncomputable def rho (m n : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ W : Submodule ℝ (Matrix (Fin m) (Fin n) ℝ),
    (W : Set (Matrix (Fin m) (Fin n) ℝ)) ⊆ Q m n ∧ Module.finrank ℝ W = d}

theorem main :
    ∀ k m n : ℕ,
      ((1 ≤ m ∧ m ≤ 2 ^ k ∧ 2 ^ k ≤ n ∧ n < 2 ^ (k + 1)) →
        rho m n = rho (2 ^ (k + 1) - n) (2 ^ (k + 1) - m)) ∧
      ((2 ^ k + 1 ≤ m ∧ m ≤ 2 ^ (k + 1) ∧ 2 ^ k ≤ n ∧ n < 2 ^ (k + 1)) →
        rho m n = rho (3 * 2 ^ k - n) (3 * 2 ^ k - m)) := by
  sorry

end OMA.S_mo_381291
