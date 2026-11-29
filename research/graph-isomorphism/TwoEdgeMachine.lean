import MachineOrderGuard
import TwoEdgeCut

namespace GraphIsoResearch.TwoEdgeMachine

open OMA.S_wpc_graph_isomorphism_in_p
open scoped Classical

/-- Existence of a two-edge cut in a half-regular graph of degree at least three. -/
def promise (g : FiniteGraph) : Prop :=
  ∃ d : ℕ, 3 ≤ d ∧ (∀ x, g.graph.degree x = d) ∧ g.n = 2*(d+1) ∧
    ∃ A : Finset (Fin g.n), (TwoEdgeCut.cutEdges g.graph A).card = 2

theorem correct (g h : FiniteGraph) (pg : promise g) (ph : promise h) :
    MachineOrderGuard.equalOrder (g,h) = isIsomorphic (g,h) := by
  obtain ⟨d,hd,rd,hg,A,hA⟩ := pg
  obtain ⟨e,he,re,hh,B,hB⟩ := ph
  have equiv := TwoEdgeCut.iso_iff_order g.graph h.graph A B hd he rd re
    (by simpa only [Fintype.card_fin] using hg) (by simpa only [Fintype.card_fin] using hh) hA hB
  simp only [Fintype.card_fin] at equiv
  unfold isIsomorphic MachineOrderGuard.equalOrder
  exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using equiv.symm)

/-- The input is the standard pair encoding. A cut witness is unnecessary. -/
theorem decides : ∃ a : FiniteGraph × FiniteGraph → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime encodeGraphPair encodeBool a) ∧
    ∀ g h, promise g → promise h → a (g,h) = isIsomorphic (g,h) :=
  ⟨MachineOrderGuard.equalOrder,⟨MachineOrderGuard.compute⟩,correct⟩

end GraphIsoResearch.TwoEdgeMachine
