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

end GraphIsoResearch.LiftReductionAudit
