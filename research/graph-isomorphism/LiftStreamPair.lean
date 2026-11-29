import LiftStreaming
import LiftFraming
import LiftHeader

namespace GraphIsoResearch.LiftStreamPair

open OMA.S_wpc_graph_isomorphism_in_p CompleteLift

/-- Consume one graph from the input and return its resized encoding together
with the unread tail. Rows of the original matrix are consumed in order. -/
def readGraph (bits : List Bool) : Option (List Bool × List Bool) := do
  let (header, matrix) ← LiftFraming.readField bits
  let n := Computability.decodeNat header
  let (output, tail) := LiftStreaming.loop n (4*(n+1)+3) 0 matrix
  return (delimit ([false,true,true] ++ LiftHeader.increment header) ++ output, tail)

theorem readGraph_correct (g : FiniteGraph) (suffix : List Bool) :
    readGraph (encodeGraph g ++ suffix) = some (encodeGraph (query g), suffix) := by
  have h := LiftStreaming.full_correct g.n (adjBits g) suffix (by simp [adjBits_length, pow_two])
  rw [LiftRowLayout.numeric_matrix] at h
  have ord : 8*g.n+14 = (query g).n := by dsimp [query]; omega
  simp [readGraph, encodeGraph, List.append_assoc, LiftFraming.readField_delimit, h]
  exact congrArg delimit ((LiftHeader.stream_header g.n).trans (congrArg Computability.encodeNat ord))

/-- Framing the first graph also allows the second graph to carry an arbitrary suffix. -/
def readPair (bits : List Bool) : Option (List Bool × List Bool) := do
  let (left, right) ← LiftFraming.readField bits
  let (first, _) ← readGraph left
  let (second, rest) ← readGraph right
  return (delimit first ++ second, rest)

theorem readPair_correct (g h : FiniteGraph) (suffix : List Bool) :
    readPair (encodeGraphPair (g,h) ++ suffix) =
      some (encodeGraphPair (query g,query h),suffix) := by
  have first := readGraph_correct g []
  simp only [List.append_nil] at first
  simp [readPair, encodeGraphPair, List.append_assoc, LiftFraming.readField_delimit,
    first, readGraph_correct]

end GraphIsoResearch.LiftStreamPair
