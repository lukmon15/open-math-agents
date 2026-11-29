import MachineOrderGuard
import BipartiteCrown
import TriangleFreeCrown
import OMAStatements.S_wpc_graph_isomorphism_in_p

namespace GraphIsoResearch.CrownPromiseMachine

open OMA.S_wpc_graph_isomorphism_in_p

theorem equalOrder_bipartite (g h : FiniteGraph)
    (cg : g.graph.Connected) (ch : h.graph.Connected)
    (dg : ∀ u, 2 * (Nat.card (g.graph.neighborSet u) + 1) = g.n)
    (dh : ∀ v, 2 * (Nat.card (h.graph.neighborSet v) + 1) = h.n) (bg : g.graph.IsBipartite) (bh : h.graph.IsBipartite) :
    MachineOrderGuard.equalOrder (g,h) = isIsomorphic (g,h) := by
  classical
  have iso := BipartiteCrown.iso_iff_order g.graph h.graph cg ch
    (fun u => by
      have d := dg u
      rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree] at d
      simpa using d)
    (fun v => by
      have d := dh v
      rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree] at d
      simpa using d) bg bh
  simp [MachineOrderGuard.equalOrder, isIsomorphic, iso]

theorem equalOrder_large (g h : FiniteGraph)
    (cg : g.graph.Connected) (ch : h.graph.Connected)
    (dg : ∀ u, 2 * (Nat.card (g.graph.neighborSet u) + 1) = g.n)
    (dh : ∀ v, 2 * (Nat.card (h.graph.neighborSet v) + 1) = h.n)
    (lg : 10 < g.n) (lh : 10 < h.n) (fg : g.graph.CliqueFree 3) (fh : h.graph.CliqueFree 3) :
    MachineOrderGuard.equalOrder (g,h) = isIsomorphic (g,h) := by
  classical
  have classify (g : FiniteGraph) (d : ∀ u, 2 * (Nat.card (g.graph.neighborSet u)+1) = g.n)
      (large : 10 < g.n) (free : g.graph.CliqueFree 3) : g.graph.IsBipartite := by
    apply TriangleFreeCrown.bipartite_of_large g.graph free
    · intro u
      have h := d u
      rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree] at h
      simpa using h
    · simpa using large
  exact equalOrder_bipartite g h cg ch dg dh (classify g dg lg fg) (classify h dh lh fh)

/-- A polynomial-time machine on the official encoding suffices for the entire
promise in which both half-regular connected input graphs are bipartite. -/
theorem bipartite :
    ∃ a : FiniteGraph × FiniteGraph → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime encodeGraphPair encodeBool a) ∧
      ∀ g h : FiniteGraph, g.graph.Connected → h.graph.Connected →
        (∀ u, 2 * (Nat.card (g.graph.neighborSet u) + 1) = g.n) →
        (∀ v, 2 * (Nat.card (h.graph.neighborSet v) + 1) = h.n) →
        g.graph.IsBipartite → h.graph.IsBipartite → a (g,h) = isIsomorphic (g,h) :=
  ⟨MachineOrderGuard.equalOrder, ⟨MachineOrderGuard.compute⟩, equalOrder_bipartite⟩

theorem triangle_free_large :
    ∃ a : FiniteGraph × FiniteGraph → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime encodeGraphPair encodeBool a) ∧
      ∀ g h : FiniteGraph, g.graph.Connected → h.graph.Connected →
        (∀ u, 2 * (Nat.card (g.graph.neighborSet u) + 1) = g.n) →
        (∀ v, 2 * (Nat.card (h.graph.neighborSet v) + 1) = h.n) →
        10 < g.n → 10 < h.n → g.graph.CliqueFree 3 → h.graph.CliqueFree 3 →
        a (g,h) = isIsomorphic (g,h) :=
  ⟨MachineOrderGuard.equalOrder, ⟨MachineOrderGuard.compute⟩, equalOrder_large⟩

end GraphIsoResearch.CrownPromiseMachine
