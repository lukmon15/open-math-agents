import OMAStatements.S_oeis_a055940
import Mathlib

/-! Three parts. `H1` is the upper bound for `N(x)`. `H2` is the family: for prime
`p = 5m + 1` and `q = 20m + 13`, `σ(pq) - pq = p + q + 1 = 5(5m + 3)` divides
`φ(pq) = 5m(20m + 12)`. `H3` is the bridge from `H2` to the conditional infinitude: the map
`m ↦ (5m + 1)(20m + 13)` is injective, so infinitely many such `m` give infinitely many terms. -/

-- Credit: @dogaozden

namespace OMA.R_oeis_a055940_R1
open OMA.S_oeis_a055940

/-- The upper bound `N(x) ≤ x exp(-((1/3)(log 8)^(1/3) + o(1)) (log x)^(1/3) (log log x)^(1/3))`. -/
def H1 : Prop :=
  ∃ f : ℝ → ℝ, Filter.Tendsto f Filter.atTop (nhds 0) ∧
    ∀ᶠ x in Filter.atTop, (N x : ℝ) ≤
      x * Real.exp (-(((1 / 3 : ℝ) * Real.log 8 ^ (1 / 3 : ℝ) + f x) *
        Real.log x ^ (1 / 3 : ℝ) * Real.log (Real.log x) ^ (1 / 3 : ℝ)))

/-- For prime `5m + 1` and `20m + 13`, their product is a counterbalanced number. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → (5 * m + 1).Prime → (20 * m + 13).Prime →
    IsTerm ((5 * m + 1) * (20 * m + 13))

/-- Bridge: the family gives infinitely many terms from infinitely many prime pairs. -/
def H3 : Prop :=
  (∀ m : ℕ, 1 ≤ m → (5 * m + 1).Prime → (20 * m + 13).Prime →
      IsTerm ((5 * m + 1) * (20 * m + 13))) →
    Set.Infinite {m : ℕ | (5 * m + 1).Prime ∧ (20 * m + 13).Prime} →
      Set.Infinite {k : ℕ | IsTerm k}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a055940.main :=
  fun h1 h2 h3 => ⟨h1, h2, h3 h2⟩

end OMA.R_oeis_a055940_R1
