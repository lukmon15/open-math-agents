import TriangleInput
import TriangleDispatch
import TriangleMatrixScan

namespace GraphIsoResearch.TriangleClassification

open Turing OMA.S_wpc_graph_isomorphism_in_p

noncomputable def classify (g : FiniteGraph) : Bool :=
  TriangleMatrixScan.free g.n (adjBits g)

/-- A machine deciding the matrix scan from a unary order and adjacency payload
suffices for the entire classification and branch-dispatch hypothesis. -/
theorem dispatch_of_scan
    (scan : TM2ComputableInPolyTime TriangleInput.encoding encodeBool classify) :
    ∃ q : FiniteGraph → Bool,
      Nonempty (TM2ComputableInPolyTime encodeGraph encodeBool q) ∧
      (∀ g, q g = true ↔ g.graph.CliqueFree 3) ∧
      ∀ a b : FiniteGraph × FiniteGraph → Bool,
        Nonempty (TM2ComputableInPolyTime encodeGraphPair encodeBool a) →
        Nonempty (TM2ComputableInPolyTime encodeGraphPair encodeBool b) →
        Nonempty (TM2ComputableInPolyTime encodeGraphPair encodeBool
          (fun p => if q p.1 then (if q p.2 then a p else false)
                    else (if q p.2 then false else b p))) := by
  let m : TM2ComputableInPolyTime encodeGraph encodeBool classify :=
    MachineComposition.compose TriangleInput.compute scan
  refine ⟨classify,⟨m⟩,TriangleMatrixScan.correct,?_⟩
  rintro a b ⟨ha⟩ ⟨hb⟩
  exact ⟨TriangleDispatch.compute m ha hb⟩

end GraphIsoResearch.TriangleClassification
