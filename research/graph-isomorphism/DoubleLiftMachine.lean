import DoubleLiftConnectivity
import LiftTriangle
import LiftPreprocessingProof
import OMAReductions.R_wpc_graph_isomorphism_in_p_R1_H2_R1_H2_R1

namespace GraphIsoResearch.DoubleLiftMachine

open CompleteLift DoubleLiftConnectivity OMA.S_wpc_graph_isomorphism_in_p

/-- The same clean graph-pair transducer can be run twice before the final test. -/
theorem first_child : OMA.R_wpc_graph_isomorphism_in_p_R1_H2_R1_H2_R1.H1 := by
  let mapped := MachinePairDriver.computeGraphPairs LiftPreprocessingProof.single
  refine ⟨queryTwice,?_,?_,?_⟩
  · intro g
    obtain ⟨size,_,reg,short⟩ := query_promise (query g)
    refine ⟨queryTwice_order g,reg,short,?_,delete_lt_order_div_32 g⟩
    have n : 3*(queryTwice g).n/8 = 3*(query g).n+5 := by
      change 3*(query (query g)).n/8 = _
      omega
    rw [n]
    exact ⟨LiftTriangle.query_clique (query g)⟩
  · exact fun g h => (query_correct (query g) (query h)).trans (query_correct g h)
  · intro a ha
    exact query_continuation ⟨mapped⟩ _ (query_continuation ⟨mapped⟩ a ha)

end GraphIsoResearch.DoubleLiftMachine
