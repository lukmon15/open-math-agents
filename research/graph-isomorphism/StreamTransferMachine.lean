import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fintype.Option

/-! A streaming stack reversal. A step moves one symbol from input to output;
the final step sees the empty input and halts with the initial control state. -/

namespace GraphIsoResearch.StreamTransferMachine

open Turing Turing.TM2 Polynomial

variable (Γ : Type) [Fintype Γ] [Inhabited Γ]

private def run : Stmt (fun _ : Bool => Γ) Unit (Option Γ) :=
  .pop false (fun _ symbol => symbol)
    (.branch Option.isNone
      .halt
      (.push true (fun symbol => symbol.getD default) (.goto (fun _ => ()))))

/-- Two stacks, with one finite register holding the symbol just popped. -/
def machine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := fun _ => Γ
  Λ := Unit
  main := ()
  σ := Option Γ
  initialState := none
  m := fun _ => run Γ

/-- A running configuration, with the remaining input and the accumulated output. -/
def scanning (input output : List Γ) : (machine Γ).Cfg where
  l := some ()
  var := none
  stk
    | false => input
    | true => output

private theorem cfg_eq {a b : (machine Γ).Cfg}
    (hl : a.l = b.l) (hv : a.var = b.var) (hs : a.stk = b.stk) : a = b := by
  cases a
  cases b
  congr

@[simp] theorem scanning_init (xs : List Γ) :
    scanning Γ xs [] = initList (machine Γ) xs := by
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    cases k <;> rfl

@[simp] theorem step_scanning_cons (x : Γ) (xs acc : List Γ) :
    (machine Γ).step (scanning Γ (x :: xs) acc) =
      some { scanning Γ xs (x :: acc) with var := some x } := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    cases k <;> rfl

/-- The register is overwritten by the next pop, so it has no effect on the transfer. -/
private theorem step_from_register (xs acc : List Γ) (reg : Option Γ) :
    (machine Γ).step { scanning Γ xs acc with var := reg } =
      (machine Γ).step (scanning Γ xs acc) := by
  rfl

@[simp] theorem step_scanning_nil (acc : List Γ) :
    (machine Γ).step (scanning Γ [] acc) = some (haltList (machine Γ) acc) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    cases k <;> rfl

/-- Transfer all of the remaining input to the top of an arbitrary output buffer.
The machine takes one step per symbol followed by a single halt step. -/
theorem run_scanning (xs acc : List Γ) (reg : Option Γ) :
    (flip Option.bind (machine Γ).step)^[xs.length + 1]
        (some { scanning Γ xs acc with var := reg }) =
      some (haltList (machine Γ) (xs.reverse ++ acc)) := by
  induction xs generalizing acc reg with
  | nil =>
    change (machine Γ).step { scanning Γ [] acc with var := reg } = _
    rw [step_from_register, step_scanning_nil]
    rfl
  | cons x xs ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change (flip Option.bind (machine Γ).step)^[xs.length + 1]
      ((machine Γ).step { scanning Γ (x :: xs) acc with var := reg }) = _
    rw [step_from_register, step_scanning_cons, ih, List.reverse_cons, List.append_assoc]
    rfl

/-- From the standard initial configuration, reverse the input in `length + 1` steps. -/
def outputs (xs : List Γ) :
    TM2OutputsInTime (machine Γ) xs (some xs.reverse) (xs.length + 1) where
  steps := xs.length + 1
  evals_in_steps := by
    rw [← scanning_init]
    change (flip Option.bind (machine Γ).step)^[xs.length + 1]
      (some { scanning Γ xs [] with var := none }) = some (haltList (machine Γ) xs.reverse)
    simpa only [List.append_nil] using run_scanning Γ xs [] none
  steps_le_m := le_rfl

/-- Word reversal with unchanged input and output alphabets is linear-time. -/
noncomputable def compute :
    TM2ComputableInPolyTime (id : List Γ → List Γ) id List.reverse where
  tm := machine Γ
  inputAlphabet := Equiv.refl Γ
  outputAlphabet := Equiv.refl Γ
  time := X + 1
  outputsFun xs := by
    change TM2OutputsInTime (machine Γ) (xs.map id)
      (some (xs.reverse.map id)) ((X + 1 : Polynomial ℕ).eval xs.length)
    rw (config := { transparency := .default }) [List.map_id, List.map_id]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    exact outputs Γ xs

end GraphIsoResearch.StreamTransferMachine
