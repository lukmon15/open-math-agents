import OMAReductions.R_wpc_graph_isomorphism_in_p_R1
import LiftPromise
import LiftStreamPair
import PromiseDiameter

namespace GraphIsoResearch.LiftReductionAudit

open OMA.S_wpc_graph_isomorphism_in_p OMA.R_wpc_graph_isomorphism_in_p_R1 CompleteLift

/-- The remaining machine obligation for this particular witness to R1.H1. -/
abbrev Preprocess := Nonempty (Turing.TM2ComputableInPolyTime encodeGraphPair encodeGraphPair
    (fun p => (query p.1, query p.2)))

theorem preprocessing_suffices (prep : Preprocess) : H1 :=
  ⟨query, query_promise, query_correct, prep, query_continuation prep⟩

/-- With this preprocessing machine, the promise solver and the unrestricted
decision theorem have exactly the same mathematical strength. -/
theorem promise_equivalence (prep : Preprocess) :
    H2 ↔ Nonempty (Turing.TM2ComputableInPolyTime encodeGraphPair encodeBool isIsomorphic) := by
  constructor
  · exact OMA.R_wpc_graph_isomorphism_in_p_R1.main (preprocessing_suffices prep)
  · intro h
    exact ⟨isIsomorphic, h, fun _ _ _ _ _ _ _ _ => rfl⟩

/-- The diameter clauses in H2 follow from the other two promises alone. -/
theorem solver_specification : H2 ↔
    ∃ a : FiniteGraph × FiniteGraph → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime encodeGraphPair encodeBool a) ∧
      ∀ g h : FiniteGraph, g.graph.Connected → h.graph.Connected →
        (∀ u, 2 * (Nat.card (g.graph.neighborSet u) + 1) = g.n) →
        (∀ v, 2 * (Nat.card (h.graph.neighborSet v) + 1) = h.n) →
        a (g,h) = isIsomorphic (g,h) := by
  classical
  constructor
  · rintro ⟨a, machine, correct⟩
    refine ⟨a, machine, ?_⟩
    intro g h cg ch rg rh
    exact correct g h cg ch rg rh
      (PromiseDiameter.walk_le_three g.graph cg (by simpa using rg))
      (PromiseDiameter.walk_le_three h.graph ch (by simpa using rh))
  · rintro ⟨a, machine, correct⟩
    exact ⟨a, machine, fun g h cg ch rg rh _ _ => correct g h cg ch rg rh⟩

end GraphIsoResearch.LiftReductionAudit
