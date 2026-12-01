import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Perm

/-!
# Fraction of graphs with bound on number of perfect matchings

Source: https://mathoverflow.net/questions/236424

The vertices are labeled and the two parts are fixed, with `n` vertices in each.
A graph is a subset of the possible left-right edges. A perfect matching is a
bijection between the parts whose pairs are edges. We count all graphs satisfying
the edge bound equally, including graphs with no perfect matching. Both bounds
are comparisons in the reals, so a nonintegral bound includes precisely the
integers at most its floor.

The limiting fraction is one when the edge bound grows linearly and zero for
every larger exponent in the question's range.
-/

namespace OMA.S_mo_236424

/-- A simple bipartite graph on two fixed, labeled parts of size `n`. -/
abbrev Graph (n : ℕ) := Set (Fin n × Fin n)

/-- The number of perfect matchings of a bipartite graph. -/
noncomputable def matchingCount {n : ℕ} (g : Graph n) : ℕ :=
  {f : Equiv.Perm (Fin n) | ∀ i, (i, f i) ∈ g}.ncard

/-- The graphs whose number of edges is at most the given real bound. -/
def cappedGraphs (n : ℕ) (bound : ℝ) : Set (Graph n) :=
  {g | (g.ncard : ℝ) ≤ bound}

/-- The fraction of the edge-capped graphs with at most the given matching bound. -/
noncomputable def fraction (c α β : ℝ) (n : ℕ) : ℝ :=
  let graphs := cappedGraphs n (c * (n : ℝ) ^ β)
  ((graphs ∩ {g | (matchingCount g : ℝ) ≤ (n : ℝ) ^ α}).ncard : ℝ) /
    (graphs.ncard : ℝ)

theorem main :
    ∀ c α β : ℝ, 0 < c → 0 < α → 1 ≤ β → β ≤ (3 : ℝ) / 2 →
      Filter.Tendsto (fraction c α β) Filter.atTop
        (nhds (if β = 1 then (1 : ℝ) else 0)) := by sorry

end OMA.S_mo_236424
