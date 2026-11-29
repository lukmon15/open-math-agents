import LiftPreprocessingProof
import LiftReductionAudit

namespace GraphIsoResearch.LiftDecisionEquivalence

open OMA.S_wpc_graph_isomorphism_in_p OMA.R_wpc_graph_isomorphism_in_p_R1

/-- The prescribed connected regular promise has exactly the same polynomial
decision complexity as unrestricted GI under the official pair encoding. -/
theorem iff_unrestricted :
    H2 ↔ Nonempty (Turing.TM2ComputableInPolyTime encodeGraphPair encodeBool isIsomorphic) := by
  constructor
  · exact OMA.R_wpc_graph_isomorphism_in_p_R1.main LiftPreprocessingProof.first_child
  · intro algorithm
    exact ⟨isIsomorphic, algorithm, fun _ _ _ _ _ _ _ _ => rfl⟩

theorem iff_connected_regular :
    PromiseDiameter.SimplifiedH2 ↔
      Nonempty (Turing.TM2ComputableInPolyTime encodeGraphPair encodeBool isIsomorphic) :=
  PromiseDiameter.h2_iff_simplified.symm.trans iff_unrestricted

end GraphIsoResearch.LiftDecisionEquivalence
