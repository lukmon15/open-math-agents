import Mathlib.Combinatorics.SimpleGraph.FiveWheelLike
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Tactic

namespace GraphIsoResearch.TriangleFreeCrown

/-- Every triangle-free half-order regular graph of order greater than ten is
bipartite, by the Andrásfai–Erdős–Sós theorem. Connectedness is unnecessary. -/
theorem bipartite_of_large {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (triangleFree : G.CliqueFree 3)
    (regular : ∀ v, 2 * (G.degree v + 1) = Fintype.card V)
    (large : 10 < Fintype.card V) : G.IsBipartite := by
  classical
  let : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  have hr := regular v
  rw [← hv] at hr
  have hd : (3 * 2 - 4) * Fintype.card V / (3 * 2 - 1) < G.minDegree := by omega
  exact G.colorable_of_cliqueFree_lt_minDegree (r := 2) triangleFree hd

/-- A nonbipartite triangle-free graph satisfying the H2 degree equation has
at most ten vertices. -/
theorem nonbipartite_order_le_ten {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (triangleFree : G.CliqueFree 3)
    (regular : ∀ v, 2 * (G.degree v + 1) = Fintype.card V)
    (nonbipartite : ¬ G.IsBipartite) : Fintype.card V ≤ 10 := by
  by_contra h
  exact nonbipartite (bipartite_of_large G triangleFree regular (by omega))

end GraphIsoResearch.TriangleFreeCrown
