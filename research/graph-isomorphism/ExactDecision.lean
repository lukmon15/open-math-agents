import Encoding
import PermutationSearch

namespace OMA.S_wpc_graph_isomorphism_in_p

/-- The finite search agrees with the site's Boolean target on every graph
pair. A time bound for a Turing machine is a separate requirement. -/
theorem graphSearch_eq_isIsomorphic (p : FiniteGraph × FiniteGraph)
    [DecidableRel p.1.graph.Adj] [DecidableRel p.2.graph.Adj] :
    GraphIsomorphismResearch.graphSearch p.1.graph p.2.graph = isIsomorphic p := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [GraphIsomorphismResearch.graphSearch_correct]
  simp [isIsomorphic]

end OMA.S_wpc_graph_isomorphism_in_p
