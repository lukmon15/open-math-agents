import FormalConjectures.ErdosProblems.«1072»

/-!
# Erdős Problem 1072 (little-o form): an integer core for `#{p ≤ x : f(p) = p - 1} = o(x / log x)`

The target is a real `IsLittleO` statement involving `Real.log`. `H2` is the integer core with
the binary integer logarithm: for every `M` there is `N` such that every `x ≥ N` has
`M · c(x) · (⌊log₂ x⌋ + 1) ≤ x`, where `c(x)` is the counting function. `H1` is the bridge:
`x < 2^{⌊log₂ x⌋ + 1}` gives `log x < ⌊log₂ x⌋ + 1`, hence `c(x) ≤ x / (M log x)` for `x ≥ 2`,
and taking `M > 1/ε` gives the little-o bound.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos1072_erdos_1072_variants_littleo_R2

open Nat Filter Finset Set
open scoped Topology

/-- Bridge: integer bounds `M c(x) (⌊log₂ x⌋+1) ≤ x` for every `M` give `c(x) = o(x / log x)`. -/
def H1 : Prop :=
  (∀ M : ℕ, ∃ N : ℕ, ∀ x ≥ N,
      M * ({p | p.Prime ∧ Erdos1072.f p = p - 1} ∩ Set.Icc 0 x).ncard * (Nat.log 2 x + 1) ≤ x) →
    (fun x ↦ (({p | p.Prime ∧ Erdos1072.f p = p - 1} ∩ Set.Icc 0 x).ncard : ℝ)) =o[atTop]
      (fun x ↦ x / Real.log x)

/-- Integer core: `c(x) (⌊log₂ x⌋ + 1) ≤ x / M` eventually, for every `M`. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ N : ℕ, ∀ x ≥ N,
    M * ({p | p.Prime ∧ Erdos1072.f p = p - 1} ∩ Set.Icc 0 x).ncard * (Nat.log 2 x + 1) ≤ x

theorem main : H1 → H2 → type_of% @Erdos1072.erdos_1072.variants.littleo := fun h1 h2 => h1 h2

end OMA.R_Erdos1072_erdos_1072_variants_littleo_R2
