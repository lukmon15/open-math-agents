import LiftHeaderMachine
import LiftDelimiterMachine
import LiftUnframeMachine
import LiftPromise

namespace GraphIsoResearch.LiftFramedHeader

open GraphIsoResearch OMA.S_wpc_graph_isomorphism_in_p
open Turing

def sizeField (n : ℕ) := delimit (Computability.encodeNat n)

/-- A composite machine on the actual self-delimited order field. -/
noncomputable def compute :
    TM2ComputableInPolyTime sizeField sizeField (fun n : ℕ => 8*n+14) := by
  let unframe : TM2ComputableInPolyTime sizeField id Computability.encodeNat :=
    { LiftUnframeMachine.compute with outputsFun := fun n =>
        LiftUnframeMachine.compute.outputsFun (Computability.encodeNat n) }
  let resize := MachineComposition.compose unframe LiftHeaderMachine.streamCompute
  let reframe := MachineComposition.compose resize LiftDelimiterMachine.compute
  refine { reframe with outputsFun := ?_ }
  intro n
  simpa only [Function.comp_def, LiftHeader.stream_header, sizeField, id_eq] using reframe.outputsFun n

/-- Within an encoded graph the delimiter parser consumes just the size header,
leaving the full adjacency matrix followed by any caller-supplied suffix. -/
theorem scan_graph (g : FiniteGraph) (suffix acc : List Bool) :
    (flip Option.bind LiftUnframeMachine.rawMachine.step)^[(Computability.encodeNat g.n).length+1]
      (some (LiftUnframeMachine.scanning (encodeGraph g ++ suffix) acc)) =
      some (LiftUnframeMachine.stopped (adjBits g ++ suffix)
        ((Computability.encodeNat g.n).reverse ++ acc)) := by
  simpa only [encodeGraph, List.append_assoc] using
    LiftUnframeMachine.run_scanning (Computability.encodeNat g.n) (adjBits g ++ suffix) acc

end GraphIsoResearch.LiftFramedHeader
