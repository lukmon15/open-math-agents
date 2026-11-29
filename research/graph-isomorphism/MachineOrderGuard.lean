import Encoding
import MachinePairDriver
import MachineComposition
import MachineFramedEquality

namespace GraphIsoResearch.MachineOrderGuard

open Turing Turing.TM2 Polynomial
open OMA.S_wpc_graph_isomorphism_in_p
open GraphIsoResearch.MachinePairDriver (pairEncoding)

def orderWord (n : ℕ) : List Bool := (Computability.encodeNat n).reverse

theorem orderWord_injective : Function.Injective orderWord := by
  intro n m h
  have b := congrArg (fun bits => Computability.decodeNat bits.reverse) h
  simpa [orderWord, Computability.decode_encodeNat] using b

private def scan : Stmt (fun _ : Bool => Bool) Bool (Option Bool) :=
  .pop false (fun _ bit => bit)
    (.branch (fun r => r.getD false)
      (.pop false (fun _ bit => bit)
        (.push true (fun r => r.getD false)
          (.load (fun _ => none) (.goto (fun _ => false)))))
      (.load (fun _ => none) (.goto (fun _ => true))))

private def drain : Stmt (fun _ : Bool => Bool) Bool (Option Bool) :=
  .pop false (fun _ bit => bit)
    (.branch Option.isNone .halt
      (.load (fun _ => none) (.goto (fun _ => true))))

/-- Read and reverse the framed order field, then discard the adjacency bits. -/
def singleMachine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := fun _ => Bool
  Λ := Bool
  main := false
  σ := Option Bool
  initialState := none
  m := fun phase => if phase then drain else scan

private def cfg (phase : Bool) (input output : List Bool) : singleMachine.Cfg where
  l := some phase
  var := none
  stk | false => input | true => output

private theorem cfg_ext {x y : singleMachine.Cfg} (hl : x.l = y.l)
    (hr : x.var = y.var) (hs : x.stk = y.stk) : x = y := by
  cases x; cases y; congr

private theorem init_cfg (input : List Bool) : initList singleMachine input = cfg false input [] :=
  cfg_ext rfl rfl (funext fun k => by cases k <;> rfl)

private theorem step_scan_bit (b : Bool) (rest acc : List Bool) :
    singleMachine.step (cfg false (true :: b :: rest) acc) =
      some (cfg false rest (b :: acc)) :=
  congrArg some (cfg_ext rfl rfl (funext fun k => by cases k <;> rfl))

private theorem step_scan_end (rest acc : List Bool) :
    singleMachine.step (cfg false (false :: rest) acc) =
      some (cfg true rest acc) :=
  congrArg some (cfg_ext rfl rfl (funext fun k => by cases k <;> rfl))

private theorem step_drain_bit (b : Bool) (rest acc : List Bool) :
    singleMachine.step (cfg true (b :: rest) acc) = some (cfg true rest acc) :=
  congrArg some (cfg_ext rfl rfl (funext fun k => by cases k <;> rfl))

private theorem step_drain_end (acc : List Bool) :
    singleMachine.step (cfg true [] acc) = some (haltList singleMachine acc) :=
  congrArg some (cfg_ext rfl rfl (funext fun k => by cases k <;> rfl))

private theorem run_drain (rest acc : List Bool) :
    (flip Option.bind singleMachine.step)^[rest.length + 1] (some (cfg true rest acc)) =
      some (haltList singleMachine acc) := by
  induction rest with
  | nil => exact step_drain_end acc
  | cons b rest ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change (flip Option.bind singleMachine.step)^[rest.length + 1]
      (singleMachine.step (cfg true (b :: rest) acc)) = _
    rw [step_drain_bit, ih]

private theorem run_scan (header rest acc : List Bool) :
    (flip Option.bind singleMachine.step)^[(rest.length + 1) + (header.length + 1)]
      (some (cfg false (delimit header ++ rest) acc)) =
      some (haltList singleMachine (header.reverse ++ acc)) := by
  induction header generalizing acc with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_succ_apply]
    change (flip Option.bind singleMachine.step)^[rest.length + 1]
      (singleMachine.step (cfg false (false :: rest) acc)) =
      some (haltList singleMachine acc)
    rw [step_scan_end, run_drain]
  | cons b header ih =>
    rw [List.length_cons, Nat.add_succ, Nat.add_succ, Function.iterate_succ_apply]
    change (flip Option.bind singleMachine.step)^[(rest.length + 1) + (header.length + 1)]
      (singleMachine.step (cfg false (true :: b :: (delimit header ++ rest)) acc)) = _
    rw [step_scan_bit, ih, List.reverse_cons, List.append_assoc, List.singleton_append]

/-- Single graph projection takes one step per header symbol, one per discarded
matrix bit, and two transitions at the boundaries. -/
noncomputable def singleOutputs (g : FiniteGraph) :
    TM2OutputsInTime singleMachine (encodeGraph g) (some (orderWord g.n))
      ((encodeGraph g).length + 1) where
  steps := ((adjBits g).length + 1) + ((Computability.encodeNat g.n).length + 1)
  evals_in_steps := by
    rw [init_cfg]
    change (flip Option.bind singleMachine.step)^[((adjBits g).length + 1) +
      ((Computability.encodeNat g.n).length + 1)]
      (some (cfg false (encodeGraph g) [])) = some (haltList singleMachine (orderWord g.n))
    simpa only [orderWord, encodeGraph, List.append_nil] using
      run_scan (Computability.encodeNat g.n) (adjBits g) []
  steps_le_m := by
    simp only [encodeGraph, List.length_append, delimit_length]
    omega

noncomputable def single : TM2ComputableInPolyTime encodeGraph orderWord (fun g : FiniteGraph => g.n) where
  tm := singleMachine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := X + C 1
  outputsFun g := by
    change TM2OutputsInTime singleMachine ((encodeGraph g).map id)
      (some ((orderWord g.n).map id)) ((X + C 1 : Polynomial ℕ).eval (encodeGraph g).length)
    rw (config := { transparency := .default }) [List.map_id, List.map_id]
    simpa only [eval_add, eval_X, eval_C] using singleOutputs g

noncomputable def projectOrders :
    TM2ComputableInPolyTime encodeGraphPair (pairEncoding orderWord)
      (fun p => (p.1.n, p.2.n)) :=
  MachinePairDriver.computePairs single

def equalOrder (p : FiniteGraph × FiniteGraph) : Bool := decide (p.1.n = p.2.n)

/-- A comparator for the framed words becomes a comparator for graph orders. -/
noncomputable def composeOrderEquality
    (compare : TM2ComputableInPolyTime
      (pairEncoding (id : List Bool → List Bool)) id
      (fun p : List Bool × List Bool => [decide (p.1 = p.2)])) :
    TM2ComputableInPolyTime encodeGraphPair Computability.encodeBool equalOrder := by
  let projected : TM2ComputableInPolyTime (pairEncoding orderWord) Computability.encodeBool
      (fun p : ℕ × ℕ => decide (p.1 = p.2)) := {
    compare with
    outputsFun := fun p => by
      have h := compare.outputsFun (orderWord p.1, orderWord p.2)
      have eq : decide (orderWord p.1 = orderWord p.2) = decide (p.1 = p.2) :=
        decide_eq_decide.mpr orderWord_injective.eq_iff
      simpa only [pairEncoding, Computability.encodeBool, List.pure_def, eq, id_eq] using h
  }
  exact MachineComposition.compose projectOrders projected

/-- Deterministic polynomial-time equality of the two official order headers. -/
noncomputable def compute :
    TM2ComputableInPolyTime encodeGraphPair Computability.encodeBool equalOrder :=
  composeOrderEquality MachineFramedEquality.compute

end GraphIsoResearch.MachineOrderGuard
