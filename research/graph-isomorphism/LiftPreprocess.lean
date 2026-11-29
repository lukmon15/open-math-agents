import LiftBitLayout
import LiftFraming
import LiftHeader

namespace GraphIsoResearch.LiftPreprocess

open OMA.S_wpc_graph_isomorphism_in_p
open CompleteLift LiftBitLayout

private def matrix (n : ℕ) (cell : ℕ → ℕ → Bool) :=
  let vertices := List.finRange ((4*(n+1)+3)*2)
  vertices.flatMap fun r => vertices.map fun c => cell r.val c.val

/-- Transform a binary graph header and its flat matrix without a graph,
a decision oracle, or a choice of vertex labeling. -/
def transform (header bits : List Bool) : List Bool × List Bool :=
  let n := Computability.decodeNat header
  ([false, true, true] ++ LiftHeader.increment header, matrix n (liftBit n bits))

theorem transform_correct (g : FiniteGraph) :
    transform (Computability.encodeNat g.n) (adjBits g) =
      (Computability.encodeNat (query g).n, adjBits (query g)) := by
  classical
  apply Prod.ext
  · change [false, true, true] ++ LiftHeader.increment _ = _
    rw [LiftHeader.stream_header]
    congr 1
    dsimp [query]
    omega
  · simp only [transform, Computability.decode_encodeNat]
    let vs := List.finRange (query g).n
    change vs.flatMap (fun r => vs.map (fun c => liftBit g.n (adjBits g) r.val c.val)) =
      vs.flatMap (fun r => vs.map (fun c => decide ((query g).graph.Adj r c)))
    apply congrArg (fun f => vs.flatMap f)
    funext r
    apply congrArg (fun f => vs.map f)
    funext c
    exact query_bit g r c

/-- Exact bitstring semantics of the graph-pair preprocessing program. -/
theorem preprocess_correct (g h : FiniteGraph) :
    LiftFraming.mapPair transform (encodeGraphPair (g, h)) =
      some (encodeGraphPair (query g, query h)) :=
  LiftFraming.mapPair_correct query transform transform_correct g h

end GraphIsoResearch.LiftPreprocess
