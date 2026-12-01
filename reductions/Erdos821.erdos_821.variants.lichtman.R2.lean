import FormalConjectures.ErdosProblems.«821»

/-!
# Erdős Problem 821 (Lichtman): an integer core with rational exponent `a/b`

The target asks for a real `c > 0.71568` with `n ^ c < g(n)` for infinitely many `n`. `H2` is the
integer core with `c = a/b`: naturals `a, b` with `b ≥ 1`, `71568 b < 100000 a` and `n ^ a < g(n) ^ b`
for infinitely many `n` (natural powers). `H1` is the bridge: `a/b > 0.71568`, and taking `b`-th roots
with real powers, `n ^ (a/b) = (n ^ a) ^ (1/b) < (g(n) ^ b) ^ (1/b) = g(n)`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos821_erdos_821_variants_lichtman_R2

open Filter Asymptotics

/-- Bridge: the rational-exponent integer bound `n ^ a < g(n) ^ b` gives `n ^ (a/b) < g(n)` infinitely often. -/
def H1 : Prop :=
  (∃ a b : ℕ, 0 < b ∧ 71568 * b < 100000 * a ∧ {n : ℕ | n ^ a < Erdos821.g n ^ b}.Infinite) →
    ∃ c > (0.71568 : ℝ), {n : ℕ | (n : ℝ) ^ c < (Erdos821.g n : ℝ)}.Infinite

/-- Integer core: naturals `a, b ≥ 1` with `a/b > 0.71568` and `n ^ a < g(n) ^ b` for infinitely many `n`. -/
def H2 : Prop :=
  ∃ a b : ℕ, 0 < b ∧ 71568 * b < 100000 * a ∧ {n : ℕ | n ^ a < Erdos821.g n ^ b}.Infinite

theorem main : H1 → H2 → type_of% @Erdos821.erdos_821.variants.lichtman := fun h1 h2 => h1 h2

end OMA.R_Erdos821_erdos_821_variants_lichtman_R2
