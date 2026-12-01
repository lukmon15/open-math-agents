import FormalConjectures.GreensOpenProblems.«36»

/-!
# Green's problem 36 (SimultaneousDoubleProduct): an integer core over exponents `2 ± 1/j`

The target quantifies over real `ε > 0` with the real powers `n^(2-ε)` and `n^(2+ε)`. `H2` is the
integer core: for every `j ≥ 1`, frequently there are a finite abelian group `H` and families
`A, B` with the property and `n^(2j) ≤ |H|^j n`, `|H|^j ≤ n^(2j+1)`, `n^(2j) ≤ (|A_i| |B_i|)^j n`
(natural powers only). `H1` is the bridge: `(n^(2-1/j))^j n = n^(2j)` and `(n^(2+1/j))^j = n^(2j+1)`,
so `j`-th roots give the bounds with exponents `2 ∓ 1/j`, and for `ε > 0` we pick `j` with `1/j ≤ ε`.
-/

-- Credit: @dogaozden

namespace OMA.R_Green36_green_36_variants_cks05_R1

open Filter
open scoped Pointwise

/-- Bridge: the integer bounds for every `j` give the real `ε` statement. -/
def H1 : Prop :=
  (∀ j : ℕ, 0 < j → ∃ᶠ n in atTop,
      ∃ (H : Type) (_ : AddCommGroup H) (_ : Finite H) (A B : Fin n → Finset H),
        n ^ (2 * j) ≤ Nat.card H ^ j * n ∧ Nat.card H ^ j ≤ n ^ (2 * j + 1) ∧
        (∀ i, n ^ (2 * j) ≤ ((A i).card * (B i).card) ^ j * n) ∧
        Green36.SimultaneousDoubleProduct A B) →
    ∀ ε > (0 : ℝ), ∃ᶠ n in atTop,
      ∃ (H : Type) (_ : AddCommGroup H) (_ : Finite H) (A B : Fin n → Finset H),
        (n : ℝ) ^ (2 - ε) ≤ Nat.card H ∧ Nat.card H ≤ (n : ℝ) ^ (2 + ε) ∧
        (∀ i, (n : ℝ) ^ (2 - ε) ≤ (A i).card * (B i).card) ∧
        Green36.SimultaneousDoubleProduct A B

/-- Integer core: for every `j ≥ 1`, frequently the property holds with the integer size bounds. -/
def H2 : Prop :=
  ∀ j : ℕ, 0 < j → ∃ᶠ n in atTop,
    ∃ (H : Type) (_ : AddCommGroup H) (_ : Finite H) (A B : Fin n → Finset H),
      n ^ (2 * j) ≤ Nat.card H ^ j * n ∧ Nat.card H ^ j ≤ n ^ (2 * j + 1) ∧
      (∀ i, n ^ (2 * j) ≤ ((A i).card * (B i).card) ^ j * n) ∧
      Green36.SimultaneousDoubleProduct A B

theorem main : H1 → H2 → type_of% @Green36.green_36.variants.cks05 := fun h1 h2 => h1 h2

end OMA.R_Green36_green_36_variants_cks05_R1
