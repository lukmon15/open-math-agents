import LiftWholeHead
import LiftWholeTail
import LiftWholeClock
import MachinePairDriver
import LiftPromise
import OMAReductions.R_wpc_graph_isomorphism_in_p_R1

namespace GraphIsoResearch.LiftPreprocessingProof

open Turing OMA.S_wpc_graph_isomorphism_in_p CompleteLift

/-- Exact clean run on one graph, including order zero and the entire resized
header. All four phases run on the same finite TM2. -/
theorem run (g : FiniteGraph) :
    (flip Option.bind LiftWholeGraph.machine.step)^[LiftWholeClock.total g]
      (some (initList LiftWholeGraph.machine (encodeGraph g))) =
      some (haltList LiftWholeGraph.machine (encodeGraph (query g))) := by
  have hc : LiftWholeClock.total g =
      (LiftFinishMatrix.clock g + LiftWholeTail.generationClock g) + LiftWholeHead.clock g := by
    rw [LiftWholeClock.total, LiftWholeClock.phaseC_eq]
    unfold LiftWholeTail.generationClock LiftWholeClock.quotientSize LiftWholeHead.clock
      LiftWholeClock.phaseB LiftWholeClock.phaseA
    omega
  rw [hc, Function.iterate_add_apply]
  rw (config := { transparency := .default }) [LiftWholeHead.run]
  exact LiftWholeTail.tail_run g

noncomputable def single : TM2ComputableInPolyTime encodeGraph encodeGraph query where
  tm := LiftWholeGraph.machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := LiftWholeClock.time
  outputsFun g := by
    change TM2OutputsInTime LiftWholeGraph.machine ((encodeGraph g).map id)
      (some ((encodeGraph (query g)).map id)) _
    rw (config := { transparency := .default }) [List.map_id, List.map_id]
    exact ⟨⟨LiftWholeClock.total g, run g⟩, LiftWholeClock.total_le_eval g⟩

/-- The exact first child of the submitted GI reduction. -/
theorem first_child : OMA.R_wpc_graph_isomorphism_in_p_R1.H1 := by
  let prep := MachinePairDriver.computeGraphPairs single
  exact ⟨query, query_promise, query_correct, ⟨prep⟩, query_continuation ⟨prep⟩⟩

end GraphIsoResearch.LiftPreprocessingProof
