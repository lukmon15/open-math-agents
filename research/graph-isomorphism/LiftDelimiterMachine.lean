import Encoding
import MachineComposition
import StreamTransferMachine

/-! A linear-time TM2 for the official self-delimiting word framing. -/

namespace GraphIsoResearch.LiftDelimiterMachine

open Turing Turing.TM2 Turing.MachineStacks Polynomial
open OMA.S_wpc_graph_isomorphism_in_p (delimit delimit_length)

private def run : Stmt (fun _ : Bool => Bool) Unit (Option Bool) :=
  .pop false (fun _ bit => bit)
    (.branch Option.isNone
      (.push true (fun _ => false) .halt)
      (.push true (fun _ => true)
        (.push true (fun bit => bit.getD false) (.load (fun _ => none) (.goto (fun _ => ()))))))

/-- Write the delimiter frame in reverse order on the second stack. -/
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

private def scan (xs acc : List Bool) : rawMachine.Cfg where
  l := some ()
  var := none
  stk
    | false => xs
    | true => acc

private theorem cfg_eq {a b : rawMachine.Cfg} (hl : a.l = b.l) (hv : a.var = b.var)
    (hs : a.stk = b.stk) : a = b := by
  cases a
  cases b
  congr

private theorem scan_init (xs : List Bool) : scan xs [] = initList rawMachine xs := by
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    cases k <;> rfl

private theorem scan_nil (acc : List Bool) :
    rawMachine.step (scan [] acc) = some (haltList rawMachine (false :: acc)) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    cases k <;> rfl

private theorem scan_cons (b : Bool) (xs acc : List Bool) :
    rawMachine.step (scan (b :: xs) acc) = some (scan xs (b :: true :: acc)) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    cases k <;> rfl

private theorem scan_run (xs acc : List Bool) :
    (flip Option.bind rawMachine.step)^[xs.length + 1] (some (scan xs acc)) =
      some (haltList rawMachine ((delimit xs).reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    change rawMachine.step (scan [] acc) = _
    exact scan_nil acc
  | cons b xs ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change (flip Option.bind rawMachine.step)^[xs.length + 1]
      (rawMachine.step (scan (b :: xs) acc)) = _
    rw [scan_cons, ih]
    simp only [delimit, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]

/-- The reversed frame costs one step per input bit and one terminator step. -/
def rawOutputs (xs : List Bool) :
    TM2OutputsInTime rawMachine xs (some (delimit xs).reverse) (xs.length + 1) where
  steps := xs.length + 1
  evals_in_steps := by
    rw [← scan_init]
    change (flip Option.bind rawMachine.step)^[xs.length + 1] (some (scan xs [])) =
      some (haltList rawMachine (delimit xs).reverse)
    simpa only [List.append_nil] using scan_run xs []
  steps_le_m := le_rfl

private abbrev reverseMachine := StreamTransferMachine.machine Bool

private def bridge : rawMachine.Γ rawMachine.k₁ ≃ reverseMachine.Γ reverseMachine.k₀ :=
  Equiv.refl Bool

/-- Feed the reversed frame directly into the verified reversal machine. -/
noncomputable def machine : FinTM2 :=
  MachineComposition.machine rawMachine reverseMachine bridge

noncomputable def inputAlphabet : machine.Γ machine.k₀ ≃ Bool :=
  (leftAlphabet rawMachine reverseMachine rawMachine.k₀).symm

noncomputable def outputAlphabet : machine.Γ machine.k₁ ≃ Bool :=
  (rightAlphabet rawMachine reverseMachine bridge reverseMachine.k₁).symm

/-- The two streaming passes, including the two terminating steps, take
at most three times the input length plus three steps. -/
noncomputable def outputs (xs : List Bool) :
    TM2OutputsInTime machine (xs.map inputAlphabet.invFun)
      (some ((delimit xs).map outputAlphabet.invFun)) (3 * xs.length + 3) := by
  have reverseRun : TM2OutputsInTime reverseMachine ((delimit xs).reverse.map bridge)
      (some (delimit xs)) ((delimit xs).length + 1) := by
    change TM2OutputsInTime reverseMachine ((delimit xs).reverse.map id)
      (some (delimit xs)) ((delimit xs).length + 1)
    rw (config := { transparency := .default }) [List.map_id]
    simpa only [List.reverse_reverse, List.length_reverse]
      using StreamTransferMachine.outputs Bool (delimit xs).reverse
  have combined := MachineComposition.outputs rawMachine reverseMachine bridge
    (rawOutputs xs) reverseRun
  have clock : (delimit xs).length + 1 + (xs.length + 1) = 3 * xs.length + 3 := by
    rw [delimit_length]
    omega
  change TM2OutputsInTime (MachineComposition.machine rawMachine reverseMachine bridge)
    (xs.map (leftAlphabet rawMachine reverseMachine rawMachine.k₀))
    (some ((delimit xs).map (rightAlphabet rawMachine reverseMachine bridge reverseMachine.k₁)))
    (3 * xs.length + 3)
  simpa only [clock] using combined

/-- The executable TM2 computes the official delimiter function in linear time. -/
noncomputable def compute : TM2ComputableInPolyTime (id : List Bool → List Bool) id delimit where
  tm := machine
  inputAlphabet := inputAlphabet
  outputAlphabet := outputAlphabet
  time := C 3 * X + C 3
  outputsFun xs := by
    simpa only [id, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      using outputs xs

end GraphIsoResearch.LiftDelimiterMachine
