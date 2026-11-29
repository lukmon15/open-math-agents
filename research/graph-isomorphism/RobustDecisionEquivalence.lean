import DoubleLiftMachine
import TriangleBranchEquivalence

namespace GraphIsoResearch.RobustDecisionEquivalence

open OMA.S_wpc_graph_isomorphism_in_p OMA.R_wpc_graph_isomorphism_in_p_R1_H2_R1_H2_R1

/-- The only open child in the nested reductions is equivalent to the exact
unrestricted polynomial-time graph-isomorphism decision statement. -/
theorem iff_unrestricted : H2 ↔ type_of% @OMA.S_wpc_graph_isomorphism_in_p.main := by
  constructor
  · intro robust
    exact TriangleBranchEquivalence.iff_unrestricted.mp
      (OMA.R_wpc_graph_isomorphism_in_p_R1_H2_R1_H2_R1.main DoubleLiftMachine.first_child robust)
  · intro m
    exact ⟨isIsomorphic,m,fun _ _ _ _ _ _ _ _ _ _ => rfl⟩

end GraphIsoResearch.RobustDecisionEquivalence
