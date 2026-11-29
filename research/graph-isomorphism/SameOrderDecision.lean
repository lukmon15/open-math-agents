import TriangleDecisionEquivalence
import MachineBoolCopy
import MachineOrderGuard

namespace GraphIsoResearch.SameOrderDecision

open OMA.S_wpc_graph_isomorphism_in_p OMA.R_wpc_graph_isomorphism_in_p_R1
open TriangleDecisionEquivalence

/-- The oracle can give arbitrary answers on graphs with different orders. -/
def SameOrderH2 (eligible : FiniteGraph → Prop) : Prop :=
  ∃ a : FiniteGraph × FiniteGraph → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime encodeGraphPair encodeBool a) ∧
    ∀ g h : FiniteGraph, g.n = h.n →
      g.graph.Connected → h.graph.Connected →
      (∀ u, 2 * (Nat.card (g.graph.neighborSet u) + 1) = g.n) →
      (∀ v, 2 * (Nat.card (h.graph.neighborSet v) + 1) = h.n) →
      (∀ u v, ∃ p : g.graph.Walk u v, p.length ≤ 3) →
      (∀ u v, ∃ p : h.graph.Walk u v, p.length ≤ 3) →
      10 < g.n → 10 < h.n → eligible g → eligible h →
      a (g, h) = isIsomorphic (g, h)

abbrev Guarded (a : FiniteGraph × FiniteGraph → Bool) (p : FiniteGraph × FiniteGraph) :=
  decide (p.1.n = p.2.n) && a p

private theorem iff_same_order_of_guard (eligible : FiniteGraph → Prop)
    (canGuard : ∀ a : FiniteGraph × FiniteGraph → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime encodeGraphPair encodeBool a) →
      Nonempty (Turing.TM2ComputableInPolyTime encodeGraphPair encodeBool (Guarded a))) :
    RestrictedH2 eligible ↔ SameOrderH2 eligible := by
  constructor
  · rintro ⟨a, machine, exactOn⟩
    exact ⟨a, machine, fun g h _ => exactOn g h⟩
  · rintro ⟨a, machine, exactOn⟩
    refine ⟨Guarded a, canGuard a machine, ?_⟩
    intro g h cg ch dg dh sg sh lg lh eg eh
    by_cases size : g.n = h.n
    · simp [Guarded, size, exactOn g h size cg ch dg dh sg sh lg lh eg eh]
    · have noIso : ¬ Nonempty (g.graph ≃g h.graph) := fun ⟨e⟩ =>
        size (by simpa using e.card_eq)
      simp [Guarded, size, isIsomorphic, noIso]

theorem iff_same_order (eligible : FiniteGraph → Prop) :
    RestrictedH2 eligible ↔ SameOrderH2 eligible := by
  apply iff_same_order_of_guard
  exact fun _ ⟨a⟩ => ⟨MachineBoolCopy.computeAnd MachineOrderGuard.compute a⟩

theorem iff_large_clique_same_order : H2 ↔ SameOrderH2 HasLargeClique :=
  iff_large_clique.trans (iff_same_order HasLargeClique)

end GraphIsoResearch.SameOrderDecision
