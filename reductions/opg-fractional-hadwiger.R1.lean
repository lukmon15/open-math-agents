import OMAStatements.S_opg_fractional_hadwiger

/-!
# opg-fractional-hadwiger: part (c) follows from part (b) and `χ_f ≤ χ`

The target is the conjunction of parts (a) `χ_f(G) ≤ had(G)`, (b) `χ(G) ≤ had_f(G)` and (c) `χ_f(G) ≤ had_f(G)`.
Part (c) is a consequence of part (b) together with the classical inequality `χ_f(G) ≤ χ(G)`: an optimal proper
colouring with `χ(G)` colours gives the fractional colouring that puts weight `1` on each colour class, so the
infimum defining `χ_f` is at most the number of (distinct) colour classes, which is at most `χ(G)`.

* `H1`: `χ_f(G) ≤ χ(G)` for every finite graph, proved.
* `H2`: part (a), `χ_f(G) ≤ had(G)`.
* `H3`: part (b), `χ(G) ≤ had_f(G)`.
-/

-- Credit: @dogaozden

namespace OMA.R_opg_fractional_hadwiger_R1

open OMA.S_opg_fractional_hadwiger

/-- The fractional chromatic number is at most the chromatic number. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), chif G ≤ chi G

/-- Part (a): `χ_f(G) ≤ had(G)`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), chif G ≤ (had G : ℝ)

/-- Part (b): `χ(G) ≤ had_f(G)`. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), chi G ≤ hadf G

theorem main : H1 → H2 → H3 → type_of% @OMA.S_opg_fractional_hadwiger.main := by
  intro h1 h2 h3 V _ _ G
  exact ⟨h2 V G, h3 V G, (h1 V G).trans (h3 V G)⟩

end OMA.R_opg_fractional_hadwiger_R1
