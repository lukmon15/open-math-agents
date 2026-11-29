import OMAReductions.R_wpc_graph_isomorphism_in_p_R1_H2_R1
import TriangleClassifierMachine
import TriangleFreeMachine
import LiftDecisionEquivalence

namespace GraphIsoResearch.TriangleBranchEquivalence

open OMA.S_wpc_graph_isomorphism_in_p OMA.R_wpc_graph_isomorphism_in_p_R1_H2_R1

/-- In the submitted reduction tree, the unrestricted decision theorem follows
from the triangle-containing branch alone. The reverse implication restricts
any unrestricted machine to this promised class. -/
theorem iff_unrestricted : H2 ↔ type_of% @OMA.S_wpc_graph_isomorphism_in_p.main := by
  constructor
  · intro h
    exact LiftDecisionEquivalence.iff_unrestricted.mp
      (OMA.R_wpc_graph_isomorphism_in_p_R1_H2_R1.main TriangleFreeMachine.decides h
        TriangleClassifierMachine.decides)
  · intro m
    exact ⟨isIsomorphic,m,fun _ _ _ _ _ _ _ _ _ _ => rfl⟩

end GraphIsoResearch.TriangleBranchEquivalence
