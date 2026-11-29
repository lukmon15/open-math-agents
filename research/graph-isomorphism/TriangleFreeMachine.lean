import SmallPairExceptions
import MachineFiniteExceptions

namespace GraphIsoResearch.TriangleFreeMachine

open Turing OMA.S_wpc_graph_isomorphism_in_p SmallPairExceptions

private noncomputable def onEncoding {X : Type} (enc : X → List Bool) {accept : List Bool → Bool}
    (machine : TM2ComputableInPolyTime (id : List Bool → List Bool) encodeBool accept) :
    TM2ComputableInPolyTime enc encodeBool (fun x => accept (enc x)) where
  tm := machine.tm
  time := machine.time
  inputAlphabet := machine.inputAlphabet
  outputAlphabet := machine.outputAlphabet
  outputsFun x := machine.outputsFun (enc x)

private noncomputable def of_finite_check
    (mem : TM2ComputableInPolyTime (id : List Bool → List Bool) encodeBool
      (fun word => decide (word ∈ exceptions.toList))) :
    TM2ComputableInPolyTime encodeGraphPair encodeBool corrected := by
  classical
  let guard := MachineFiniteExceptions.complement (onEncoding encodeGraphPair mem)
  have combined := MachineBoolCopy.computeAnd MachineOrderGuard.compute guard
  have eq : (fun p => MachineOrderGuard.equalOrder p &&
      !decide (encodeGraphPair p ∈ exceptions.toList)) = corrected := by
    funext p
    by_cases h : encodeGraphPair p ∈ exceptions <;> simp [corrected,h]
  exact eq ▸ combined

/-- The finite exception set and its machine are fixed independently of the input. -/
noncomputable def compute :
    TM2ComputableInPolyTime encodeGraphPair encodeBool corrected :=
  of_finite_check (MachineFiniteExceptions.computeFinite exceptions.toList)

/-- Exact polynomial-time decision on the official pair encoding whenever both
input graphs satisfy the triangle-free subpromise, at every vertex count. -/
theorem decides :
    ∃ a : FiniteGraph × FiniteGraph → Bool,
      Nonempty (TM2ComputableInPolyTime encodeGraphPair encodeBool a) ∧
      ∀ g h : FiniteGraph, g.graph.Connected → h.graph.Connected →
        (∀ u, 2 * (Nat.card (g.graph.neighborSet u) + 1) = g.n) →
        (∀ v, 2 * (Nat.card (h.graph.neighborSet v) + 1) = h.n) →
        g.graph.CliqueFree 3 → h.graph.CliqueFree 3 → a (g,h) = isIsomorphic (g,h) :=
  ⟨corrected, ⟨compute⟩, correct⟩

end GraphIsoResearch.TriangleFreeMachine
