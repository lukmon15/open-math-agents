import LiftHeader
import StreamTransferMachine
import MachineComposition
import Mathlib.Tactic

/-! A finite stack machine for little-endian binary increment. -/
namespace GraphIsoResearch.LiftHeaderMachine
open Turing Turing.TM2 Polynomial
open GraphIsoResearch.LiftHeader

private def carryStmt : Stmt (fun _ : Bool => Bool) Bool (Option Bool) :=
  .pop false (fun _ x => x)
    (.branch Option.isNone
      (.push true (fun _ => true) .halt)
      (.branch (fun r => r.getD false)
        (.push true (fun _ => false) (.goto (fun _ => true)))
        (.push true (fun _ => true) (.goto (fun _ => false)))))

private def copyStmt : Stmt (fun _ : Bool => Bool) Bool (Option Bool) :=
  .pop false (fun _ x => x)
    (.branch Option.isNone .halt
      (.push true (fun r => r.getD false) (.goto (fun _ => false))))

def machine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := fun _ => Bool
  Λ := Bool
  main := true
  σ := Option Bool
  initialState := none
  m := fun l => if l then carryStmt else copyStmt

def scanning (phase : Bool) (input output : List Bool) (reg : Option Bool) : machine.Cfg where
  l := some phase
  var := reg
  stk | false => input | true => output

private theorem cfg_eq {a b : machine.Cfg} (hl : a.l = b.l) (hv : a.var = b.var)
    (hs : a.stk = b.stk) : a = b := by
  cases a; cases b; congr

private theorem scan_init (xs : List Bool) : scanning true xs [] none = initList machine xs := by
  apply cfg_eq <;> try rfl
  funext k; cases k <;> rfl

private theorem step_carry_nil (acc : List Bool) (reg : Option Bool) :
    machine.step (scanning true [] acc reg) = some (haltList machine (true :: acc)) := by
  apply congrArg some
  apply cfg_eq <;> try rfl
  funext k; cases k <;> rfl

private theorem step_carry_true (xs acc : List Bool) (reg : Option Bool) :
    machine.step (scanning true (true :: xs) acc reg) = some (scanning true xs (false :: acc) (some true)) := by
  apply congrArg some
  apply cfg_eq <;> try rfl
  funext k; cases k <;> rfl

private theorem step_carry_false (xs acc : List Bool) (reg : Option Bool) :
    machine.step (scanning true (false :: xs) acc reg) = some (scanning false xs (true :: acc) (some false)) := by
  apply congrArg some
  apply cfg_eq <;> try rfl
  funext k; cases k <;> rfl

private theorem step_copy_nil (acc : List Bool) (reg : Option Bool) :
    machine.step (scanning false [] acc reg) = some (haltList machine acc) := by
  apply congrArg some
  apply cfg_eq <;> try rfl
  funext k; cases k <;> rfl

private theorem step_copy_cons (x : Bool) (xs acc : List Bool) (reg : Option Bool) :
    machine.step (scanning false (x :: xs) acc reg) = some (scanning false xs (x :: acc) (some x)) := by
  apply congrArg some
  apply cfg_eq <;> try rfl
  funext k; cases k <;> rfl

theorem run_copy (xs acc : List Bool) (reg : Option Bool) :
    (flip Option.bind machine.step)^[xs.length + 1] (some (scanning false xs acc reg)) =
      some (haltList machine (xs.reverse ++ acc)) := by
  induction xs generalizing acc reg with
  | nil =>
    change machine.step (scanning false [] acc reg) = _
    simpa using step_copy_nil acc reg
  | cons x xs ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change (flip Option.bind machine.step)^[xs.length + 1]
      (machine.step (scanning false (x::xs) acc reg)) = _
    rw [step_copy_cons, ih, List.reverse_cons, List.append_assoc]
    rfl

theorem run_carry (xs acc : List Bool) (reg : Option Bool) :
    (flip Option.bind machine.step)^[xs.length + 1] (some (scanning true xs acc reg)) =
      some (haltList machine ((increment xs).reverse ++ acc)) := by
  induction xs generalizing acc reg with
  | nil =>
    change machine.step (scanning true [] acc reg) = some (haltList machine (true :: acc))
    exact step_carry_nil acc reg
  | cons x xs ih =>
    cases x with
    | false =>
      rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
      change (flip Option.bind machine.step)^[xs.length + 1]
        (machine.step (scanning true (false::xs) acc reg)) = _
      rw [step_carry_false, run_copy]
      simp [increment, List.reverse_cons, List.append_assoc]
    | true =>
      rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
      change (flip Option.bind machine.step)^[xs.length + 1]
        (machine.step (scanning true (true::xs) acc reg)) = _
      rw [step_carry_true, ih]
      simp [increment, List.reverse_cons, List.append_assoc]

def outputs (xs : List Bool) :
    TM2OutputsInTime machine xs (some (increment xs).reverse) (xs.length + 1) where
  steps := xs.length + 1
  evals_in_steps := by
    rw [← scan_init]
    change (flip Option.bind machine.step)^[xs.length + 1] (some (scanning true xs [] none)) =
      some (haltList machine (increment xs).reverse)
    simpa only [List.append_nil] using run_carry xs [] none
  steps_le_m := le_rfl

noncomputable def carryCompute :
    TM2ComputableInPolyTime (id : List Bool → List Bool) id (fun xs => (increment xs).reverse) where
  tm := machine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := X + 1
  outputsFun xs := by
    change TM2OutputsInTime machine (xs.map id) (some ((increment xs).reverse.map id)) _
    rw (config := { transparency := .default }) [List.map_id, List.map_id]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    exact outputs xs

noncomputable def compute :
    TM2ComputableInPolyTime (id : List Bool → List Bool) id increment := by
  have h := GraphIsoResearch.MachineComposition.compose carryCompute
    (GraphIsoResearch.StreamTransferMachine.compute Bool)
  simpa only [Function.comp_def, List.reverse_reverse] using h

/-- The composed machine increments a canonical little-endian natural codeword,
    including the empty representation of zero. -/
noncomputable def computeNat :
    TM2ComputableInPolyTime Computability.encodeNat Computability.encodeNat (fun n : ℕ => n+1) := by
  refine { compute with outputsFun := ?_ }
  intro n
  simpa only [id_eq, increment_encode] using compute.outputsFun (Computability.encodeNat n)

/-- Prepend the three low bits in one TM2 statement. -/
def prefixMachine : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Unit
  initialState := ()
  m := fun _ => .push () (fun _ => true)
    (.push () (fun _ => true) (.push () (fun _ => false) .halt))

def prefixOutputs (xs : List Bool) :
    TM2OutputsInTime prefixMachine xs (some ([false,true,true] ++ xs)) 1 where
  steps := 1
  evals_in_steps := by
    change prefixMachine.step (initList prefixMachine xs) =
      some (haltList prefixMachine ([false,true,true] ++ xs))
    rfl
  steps_le_m := le_rfl

noncomputable def prefixCompute :
    TM2ComputableInPolyTime (id : List Bool → List Bool) id (fun xs => [false,true,true] ++ xs) where
  tm := prefixMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 1
  outputsFun xs := by
    change TM2OutputsInTime prefixMachine (xs.map id) (some (([false,true,true] ++ xs).map id)) _
    rw (config := { transparency := .default }) [List.map_id, List.map_id]
    simp only [Polynomial.eval_one]
    exact prefixOutputs xs

noncomputable def streamCompute :
    TM2ComputableInPolyTime (id : List Bool → List Bool) id
      (fun xs => [false,true,true] ++ increment xs) := by
  have h := GraphIsoResearch.MachineComposition.compose compute prefixCompute
  simpa only [Function.comp_def] using h

/-- The complete machine transforms canonical natural codewords for n into
    the canonical codeword for 8n+14, within a stated polynomial time. -/
noncomputable def liftedNatCompute :
    TM2ComputableInPolyTime Computability.encodeNat Computability.encodeNat (fun n : ℕ => 8*n+14) := by
  refine { streamCompute with outputsFun := ?_ }
  intro n
  simpa only [id_eq, stream_header] using streamCompute.outputsFun (Computability.encodeNat n)

end GraphIsoResearch.LiftHeaderMachine
