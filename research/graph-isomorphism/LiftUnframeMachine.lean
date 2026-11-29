import Encoding
import MachineComposition
import StreamTransferMachine

/-! A streaming parser for the official self-delimiting Bool framing. -/

namespace GraphIsoResearch.LiftUnframeMachine

open Turing Turing.TM2 Turing.MachineStacks Polynomial
open OMA.S_wpc_graph_isomorphism_in_p (delimit delimit_length)

private def clearHalt : Stmt (fun _ : Bool => Bool) Unit (Option Bool) :=
  .load (fun _ => none) .halt

private def run : Stmt (fun _ : Bool => Bool) Unit (Option Bool) :=
  .pop false (fun _ bit => bit)
    (.branch (fun marker => marker.getD false)
      (.pop false (fun _ bit => bit)
        (.branch Option.isNone
          clearHalt
          (.push true (fun bit => bit.getD false) (.load (fun _ => none) (.goto (fun _ => ()))))))
      clearHalt)

/-- Parse a framed field onto the output stack in reverse order. -/
def rawMachine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m := fun _ => run

/-- A running parser with a remaining input stream and an existing output buffer. -/
def scanning (input output : List Bool) : rawMachine.Cfg where
  l := some ()
  var := none
  stk
    | false => input
    | true => output

/-- Stopped at a field boundary, with the remaining suffix still available. -/
def stopped (input output : List Bool) : rawMachine.Cfg where
  l := none
  var := none
  stk
    | false => input
    | true => output

private theorem cfg_eq {a b : rawMachine.Cfg} (hl : a.l = b.l) (hv : a.var = b.var)
    (hs : a.stk = b.stk) : a = b := by
  cases a
  cases b
  congr

private theorem scan_init (xs : List Bool) : scanning xs [] = initList rawMachine xs := by
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    cases k <;> rfl

private theorem stopped_halt (ys : List Bool) : stopped [] ys = haltList rawMachine ys := by
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    cases k <;> rfl

private theorem step_marker (b : Bool) (tail acc : List Bool) :
    rawMachine.step (scanning (true :: b :: tail) acc) =
      some (scanning tail (b :: acc)) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    cases k <;> rfl

private theorem step_terminator (tail acc : List Bool) :
    rawMachine.step (scanning (false :: tail) acc) = some (stopped tail acc) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    cases k <;> rfl

/-- The parser consumes precisely one frame. It stops at the terminator,
leaves the suffix untouched, and prepends the reversed field to the buffer. -/
theorem run_scanning (field suffix acc : List Bool) :
    (flip Option.bind rawMachine.step)^[field.length + 1]
        (some (scanning (delimit field ++ suffix) acc)) =
      some (stopped suffix (field.reverse ++ acc)) := by
  induction field generalizing acc with
  | nil =>
    change rawMachine.step (scanning (false :: suffix) acc) = _
    exact step_terminator suffix acc
  | cons b field ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change (flip Option.bind rawMachine.step)^[field.length + 1]
      (rawMachine.step (scanning (true :: b :: (delimit field ++ suffix)) acc)) = _
    rw [step_marker, ih]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

/-- When there is no suffix, the parser reaches a standard halt configuration. -/
def rawOutputs (field : List Bool) :
    TM2OutputsInTime rawMachine (delimit field) (some field.reverse) (field.length + 1) where
  steps := field.length + 1
  evals_in_steps := by
    rw [← scan_init]
    change (flip Option.bind rawMachine.step)^[field.length + 1]
      (some (scanning (delimit field) [])) = some (haltList rawMachine field.reverse)
    simpa only [List.append_nil, stopped_halt] using run_scanning field [] []
  steps_le_m := le_rfl

private abbrev reverseMachine := StreamTransferMachine.machine Bool

private def bridge : rawMachine.Γ rawMachine.k₁ ≃ reverseMachine.Γ reverseMachine.k₀ :=
  Equiv.refl Bool

/-- Strip the frame and reverse the buffer to restore the original order. -/
noncomputable def machine : FinTM2 :=
  MachineComposition.machine rawMachine reverseMachine bridge

noncomputable def inputAlphabet : machine.Γ machine.k₀ ≃ Bool :=
  (leftAlphabet rawMachine reverseMachine rawMachine.k₀).symm

noncomputable def outputAlphabet : machine.Γ machine.k₁ ≃ Bool :=
  (rightAlphabet rawMachine reverseMachine bridge reverseMachine.k₁).symm

/-- The two passes take at most two times the field length plus two steps. -/
noncomputable def outputs (field : List Bool) :
    TM2OutputsInTime machine ((delimit field).map inputAlphabet.invFun)
      (some (field.map outputAlphabet.invFun)) (2 * field.length + 2) := by
  have reverseRun : TM2OutputsInTime reverseMachine (field.reverse.map bridge)
      (some field) (field.length + 1) := by
    change TM2OutputsInTime reverseMachine (field.reverse.map id) (some field) (field.length + 1)
    rw (config := { transparency := .default }) [List.map_id]
    simpa only [List.reverse_reverse, List.length_reverse]
      using StreamTransferMachine.outputs Bool field.reverse
  have combined := MachineComposition.outputs rawMachine reverseMachine bridge
    (rawOutputs field) reverseRun
  have clock : field.length + 1 + (field.length + 1) = 2 * field.length + 2 := by omega
  change TM2OutputsInTime (MachineComposition.machine rawMachine reverseMachine bridge)
    ((delimit field).map (leftAlphabet rawMachine reverseMachine rawMachine.k₀))
    (some (field.map (rightAlphabet rawMachine reverseMachine bridge reverseMachine.k₁)))
    (2 * field.length + 2)
  simpa only [clock] using combined

/-- Decode a well-framed word in time linear in its encoded length. -/
noncomputable def compute :
    TM2ComputableInPolyTime delimit (id : List Bool → List Bool) id where
  tm := machine
  inputAlphabet := inputAlphabet
  outputAlphabet := outputAlphabet
  time := X + 1
  outputsFun field := by
    simp only [id, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, delimit_length]
    have clock : 2 * field.length + 1 + 1 = 2 * field.length + 2 := by omega
    rw [clock]
    exact outputs field

end GraphIsoResearch.LiftUnframeMachine
