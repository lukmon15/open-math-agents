import PartialQueryOracle
import Defect64

namespace GraphIsoResearch.Defect64Queries

open OMA.S_wpc_graph_isomorphism_in_p
open RobustTwinFreeNonLift PartialAntipodes PartialAntipodalQuery PartialQueryOracle

theorem order (r : Fin 64) : (query graph r).n = 41 := by
  have h := PartialAntipodalQuery.order graph r
  rw [Defect64.exceptional_count] at h
  omega

theorem zero_exceptional : (0 : Fin 64) ∈ exceptional graph := by
  rw [Defect64.exceptional_eq_defects,Defect64.defects_exact]
  decide

theorem candidates_count : (candidates graph graph 0).length = 4 := by
  rw [exceptional_queries graph graph 0 zero_exceptional, Defect64.exceptional_count]

/-- The same bound holds for an arbitrarily relabelled copy of the example. -/
theorem relabeled {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (e : graph ≃g H) :
    (candidates graph H 0).length = 4 ∧ ∀ s, (query H s).n = 41 := by
  have count : (exceptional H).card = 4 := by
    rw [← exceptional_map graph H e,Finset.card_map,Defect64.exceptional_count]
  have size : m = 64 := by simpa using (Fintype.card_congr e.toEquiv).symm
  refine ⟨(exceptional_queries graph H 0 zero_exceptional).trans count,?_⟩
  intro s
  have h := PartialAntipodalQuery.order H s
  omega

end GraphIsoResearch.Defect64Queries
