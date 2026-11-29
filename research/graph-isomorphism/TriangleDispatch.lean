import MachinePairDriver
import MachineFiniteExceptions

namespace GraphIsoResearch.TriangleDispatch

open Turing MachinePairDriver
open OMA.S_wpc_graph_isomorphism_in_p (encodeBool)

/-- Recognize a constant pair of classification bits in the official framing. -/
private noncomputable def constantPair (b : Bool) :
    TM2ComputableInPolyTime (pairEncoding encodeBool) encodeBool
      (fun p => decide (p = (b,b))) := by
  let enc := pairEncoding encodeBool
  let m := MachineFiniteExceptions.Singleton.compute (enc (b,b))
  refine { tm := m.tm, time := m.time, inputAlphabet := m.inputAlphabet,
           outputAlphabet := m.outputAlphabet, outputsFun := ?_ }
  rintro ⟨u,v⟩
  have h := m.outputsFun (enc (u,v))
  cases u <;> cases v <;> cases b <;> exact h

/-- Run the appropriate branch test if the two classifications agree and reject
mixed classifications. The classifier and both branch tests can use different machines. -/
noncomputable def compute {X : Type} {enc : X → List Bool} {q : X → Bool}
    {a b : X × X → Bool} (c : TM2ComputableInPolyTime enc encodeBool q)
    (m : TM2ComputableInPolyTime (pairEncoding enc) encodeBool a)
    (n : TM2ComputableInPolyTime (pairEncoding enc) encodeBool b) :
    TM2ComputableInPolyTime (pairEncoding enc) encodeBool
      (fun p => if q p.1 then (if q p.2 then a p else false)
                else (if q p.2 then false else b p)) := by
  let test := fun bit => MachineComposition.compose (computePairs c) (constantPair bit)
  have run := MachineFiniteExceptions.disjoin (MachineBoolCopy.computeAnd (test true) m)
    (MachineBoolCopy.computeAnd (test false) n)
  have eq : (fun p : X × X =>
      (decide ((q p.1,q p.2) = (true,true)) && a p) ||
      (decide ((q p.1,q p.2) = (false,false)) && b p)) =
      (fun p => if q p.1 then (if q p.2 then a p else false)
                else (if q p.2 then false else b p)) := by
    funext p
    cases h : q p.1 <;> cases k : q p.2 <;> simp
  exact eq ▸ run

end GraphIsoResearch.TriangleDispatch
