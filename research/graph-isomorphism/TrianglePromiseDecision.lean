import BipartitePromiseDecision
import TriangleFreeCrown
import ExactDecision

namespace GraphIsoResearch.TrianglePromiseDecision

open OMA.S_wpc_graph_isomorphism_in_p BipartitePromiseDecision

/-- First reject different orders, then use a finite search up to ten vertices.
At larger equal orders the bipartite test covers every triangle-free input. -/
def answer (q : FiniteGraph × FiniteGraph)
    [DecidableRel q.1.graph.Adj] [DecidableRel q.2.graph.Adj] : Option Bool :=
  if q.1.n ≠ q.2.n then some false
  else if q.1.n ≤ 10 then some (GraphIsomorphismResearch.graphSearch q.1.graph q.2.graph)
  else decidePair q

variable (g h : FiniteGraph) [DecidableRel g.graph.Adj] [DecidableRel h.graph.Adj]
    (cg : g.graph.Connected) (ch : h.graph.Connected)
    (dg : ∀ u, 2 * (Nat.card (g.graph.neighborSet u) + 1) = g.n)
    (dh : ∀ v, 2 * (Nat.card (h.graph.neighborSet v) + 1) = h.n)

include cg ch dg dh

open scoped Classical in
theorem spec : answer (g,h) =
    if g.n ≠ h.n ∨ g.n ≤ 10 ∨ g.graph.IsBipartite ∨ h.graph.IsBipartite
    then some (isIsomorphic (g,h)) else none := by
  classical
  by_cases size : g.n = h.n
  · by_cases small : g.n ≤ 10
    · simp [answer,← size,small,graphSearch_eq_isIsomorphic (g,h)]
    · simp [answer,← size,small,decidePair_spec g h cg ch dg dh]
  · have noniso : ¬ Nonempty (g.graph ≃g h.graph) := fun ⟨e⟩ =>
      size (by simpa using e.card_eq)
    simp [answer,size,isIsomorphic,noniso]

theorem covers_triangle_free (free : g.graph.CliqueFree 3 ∨ h.graph.CliqueFree 3) :
    answer (g,h) = some (isIsomorphic (g,h)) := by
  classical
  rw [spec g h cg ch dg dh, if_pos]
  by_cases size : g.n = h.n
  · by_cases small : g.n ≤ 10
    · exact Or.inr (Or.inl small)
    · right; right
      have bip (a : FiniteGraph) [DecidableRel a.graph.Adj]
          (reg : ∀ u, 2 * (Nat.card (a.graph.neighborSet u) + 1) = a.n)
          (large : 10 < a.n) (f : a.graph.CliqueFree 3) : a.graph.IsBipartite := by
        apply TriangleFreeCrown.bipartite_of_large a.graph f
        · intro v
          have hv := reg v
          rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree] at hv
          simpa using hv
        · simpa using large
      exact free.imp (bip g dg (by omega)) (bip h dh (by omega))
  · exact Or.inl size

end GraphIsoResearch.TrianglePromiseDecision
