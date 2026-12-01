import FormalConjectures.ErdosProblems.«39»

/-!
# Erdős Problem 39: an integer core for the `N^(1/2 - ε)` lower bound

The target quantifies over real `ε > 0` and asks for a real-exponent big-O bound
`N^(1/2 - ε) = O(|A ∩ [1, N]|)`. `H2` is the integer core over the exponents `1/2 - 1/k`:
an infinite Sidon set `A` such that for every integer `k > 2` there is an integer `C` with
`N^(k-2) ≤ C^(2k) |A ∩ [1, N]|^(2k)` for all large `N` (natural powers only). `H1` is the bridge:
for `ε > 0` choose `k > 1/ε`, use monotonicity of `N^x` in `x` for `N ≥ 1`, and take `2k`-th powers
of real powers to compare with the integer inequality.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos39_erdos_39_R3

open Filter

/-- Bridge: integer bounds for the exponents `1/2 - 1/k` give the real `1/2 - ε` big-O bound. -/
def H1 : Prop :=
  (∃ (A : Set ℕ), A.Infinite ∧ IsSidon A ∧ ∀ k : ℕ, 2 < k → ∃ C N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      N ^ (k - 2) ≤ C ^ (2 * k) * ((Set.Icc 1 N) ∩ A).ncard ^ (2 * k)) →
    ∃ (A : Set ℕ), A.Infinite ∧ IsSidon A ∧
      ∀ᵉ  (ε  > (0 : ℝ)),
      (· ^ (1 / 2 - ε) : ℕ → ℝ) =O[atTop] fun N => (((Set.Icc 1 N) ∩ A).ncard : ℝ)

/-- Integer core: an infinite Sidon set with `N^(k-2) ≤ C^(2k) |A ∩ [1,N]|^(2k)` eventually, for every `k > 2`. -/
def H2 : Prop :=
  ∃ (A : Set ℕ), A.Infinite ∧ IsSidon A ∧ ∀ k : ℕ, 2 < k → ∃ C N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    N ^ (k - 2) ≤ C ^ (2 * k) * ((Set.Icc 1 N) ∩ A).ncard ^ (2 * k)

theorem main : H1 → H2 → type_of% @Erdos39.erdos_39 := fun h1 h2 => h1 h2

end OMA.R_Erdos39_erdos_39_R3
