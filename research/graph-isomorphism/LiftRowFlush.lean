import LiftCellMachine

/-! Append the second lifted row to a reversed output accumulator. The cell
schedule is already exhausted, so its stack can hold the intermediate reversal. -/
namespace GraphIsoResearch.LiftRowFlush

open Turing Turing.TM2
open LiftCellMachine (Instruction)

private abbrev Stack := Bool × Bool
private abbrev scratchStack : Stack := (false, false)
private abbrev lowStack : Stack := (true, false)
private abbrev highStack : Stack := (true, true)
private abbrev Alphabet := LiftCellMachine.machine.Γ
private abbrev Register := Option Instruction × Option Bool
private abbrev Code := Stmt Alphabet Bool Register

private def jump (label : Bool) : Code :=
  .load (fun _ => (none, none)) (.goto (fun _ => label))

private def constantBit : Option Instruction → Bool
  | some (.constant b) => b
  | _ => false

private def program : Bool → Code
  | false =>
    .pop highStack (fun _ b => (none, b)) (.branch (fun r => r.2.isSome)
      (.push scratchStack (fun r => .constant (r.2.getD false)) (jump false))
      (jump true))
  | true =>
    .pop scratchStack (fun _ i => (i, none)) (.branch (fun r => r.1.isSome)
      (.push lowStack (fun r => constantBit r.1) (jump true))
      .halt)

/-- The stack indices and alphabets agree with the cell evaluator. -/
def machine : FinTM2 where
  K := Stack
  k₀ := scratchStack
  k₁ := lowStack
  Γ := Alphabet
  Λ := Bool
  main := false
  σ := Register
  initialState := (none, none)
  Γk₀Fin := inferInstanceAs (Fintype Instruction)
  m := program

private def cfg (phase : Option Bool) (scratch : List Instruction)
    (source low high : List Bool) : machine.Cfg where
  l := phase
  var := (none, none)
  stk
    | (false, false) => scratch
    | (false, true) => source
    | (true, false) => low
    | (true, true) => high

def starting (source low high : List Bool) : machine.Cfg :=
  cfg (some false) [] source low high

def flushed (source low : List Bool) : machine.Cfg :=
  cfg none [] source low []

private theorem cfg_eq {a b : machine.Cfg} (hl : a.l = b.l) (hv : a.var = b.var)
    (hs : a.stk = b.stk) : a = b := by
  cases a
  cases b
  congr

private theorem step_move_high (source low high : List Bool) (scratch : List Instruction)
    (b : Bool) :
    machine.step (cfg (some false) scratch source low (b :: high)) =
      some (cfg (some false) (.constant b :: scratch) source low high) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    obtain ⟨a, b⟩ := k
    cases a <;> cases b <;> rfl

private theorem step_high_done (source low : List Bool) (scratch : List Instruction) :
    machine.step (cfg (some false) scratch source low []) =
      some (cfg (some true) scratch source low []) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    obtain ⟨a, b⟩ := k
    cases a <;> cases b <;> rfl

private theorem step_move_scratch (source low : List Bool) (scratch : List Instruction)
    (b : Bool) :
    machine.step (cfg (some true) (.constant b :: scratch) source low []) =
      some (cfg (some true) scratch source (b :: low) []) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    obtain ⟨a, b⟩ := k
    cases a <;> cases b <;> rfl

private theorem step_scratch_done (source low : List Bool) :
    machine.step (cfg (some true) [] source low []) = some (flushed source low) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    obtain ⟨a, b⟩ := k
    cases a <;> cases b <;> rfl

private abbrev Step := flip Option.bind machine.step

private theorem run_high (source low high : List Bool) (scratch : List Instruction) :
    Step^[high.length + 1] (some (cfg (some false) scratch source low high)) =
      some (cfg (some true) ((high.map Instruction.constant).reverse ++ scratch) source low []) := by
  induction high generalizing scratch with
  | nil => exact step_high_done source low scratch
  | cons b bs ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change Step^[bs.length + 1] (machine.step (cfg (some false) scratch source low (b :: bs))) = _
    rw [step_move_high, ih]
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem run_scratch (source low xs : List Bool) :
    Step^[xs.length + 1] (some (cfg (some true) (xs.map Instruction.constant) source low [])) =
      some (flushed source (xs.reverse ++ low)) := by
  induction xs generalizing low with
  | nil => exact step_scratch_done source low
  | cons b bs ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change Step^[bs.length + 1]
      (machine.step (cfg (some true) (.constant b :: bs.map Instruction.constant) source low [])) = _
    rw [step_move_scratch, ih]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

/-- Two transfers append the already-reversed high row to the reversed low
accumulator, preserving the source and clearing both working buffers. -/
theorem run_flush (source low high : List Bool) :
    Step^[2 * high.length + 2] (some (starting source low high)) =
      some (flushed source (high ++ low)) := by
  rw [show 2 * high.length + 2 = (high.length + 1) + (high.length + 1) by omega,
    Function.iterate_add_apply, starting, run_high]
  simp only [List.append_nil, ← List.map_reverse]
  simpa only [List.length_reverse, List.reverse_reverse] using run_scratch source low high.reverse

end GraphIsoResearch.LiftRowFlush
