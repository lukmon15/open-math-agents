import LiftRowMachine

/-! Evaluate a cell schedule in one scan of its instruction stack and the
original adjacency suffix. Each cell writes both lifted row pairs. -/

namespace GraphIsoResearch.LiftCellMachine

open Turing Turing.TM2

/-- A diagonal cell may discard an original bit. An off-diagonal cell either
uses a constant sign or consumes its sign from the original matrix. -/
inductive Instruction
  | diagonal (consume : Bool)
  | constant (sign : Bool)
  | read
  deriving DecidableEq, Fintype

def Instruction.readsSource : Instruction → Bool
  | .diagonal consume => consume
  | .constant _ => false
  | .read => true

private def Instruction.sign : Instruction → Option Bool → Option Bool
  | .diagonal _, _ => none
  | .constant sign, _ => some sign
  | .read, b => some (b.getD false)

/-- The marked sign and unread source after one instruction. On source
exhaustion a read uses `false`, and the empty source remains empty. -/
def cell (i : Instruction) (source : List Bool) : Option Bool × List Bool :=
  if i.readsSource then (i.sign source.head?, source.tail) else (i.sign none, source)

/-- Evaluate a cell schedule from left to right, retaining the unread suffix. -/
def evaluate : List Instruction → List Bool → List (Option Bool) × List Bool
  | [], source => ([], source)
  | i :: rest, source =>
    let c := cell i source
    let out := evaluate rest c.2
    (c.1 :: out.1, out.2)

@[simp] theorem cell_diagonal_skip (source : List Bool) :
    cell (.diagonal false) source = (none, source) := rfl

@[simp] theorem cell_diagonal_consume (source : List Bool) :
    cell (.diagonal true) source = (none, source.tail) := rfl

@[simp] theorem cell_constant (sign : Bool) (source : List Bool) :
    cell (.constant sign) source = (some sign, source) := rfl

@[simp] theorem cell_read_cons (b : Bool) (source : List Bool) :
    cell .read (b :: source) = (some b, source) := rfl

@[simp] theorem cell_read_nil : cell .read [] = (some false, []) := rfl

private abbrev Stack := Bool × Bool
private abbrev scheduleStack : Stack := (false, false)
private abbrev sourceStack : Stack := (false, true)
private abbrev lowStack : Stack := (true, false)
private abbrev highStack : Stack := (true, true)

private def alphabet : Stack → Type
  | (false, false) => Instruction
  | _ => Bool

private abbrev Register := Option Instruction × Option Bool
private abbrev Code := Stmt alphabet Unit Register

private def emit : Code :=
  .push lowStack (fun r => LiftRowMachine.first false r.2)
    (.push lowStack (fun r => LiftRowMachine.second false r.2)
      (.push highStack (fun r => LiftRowMachine.first true r.2)
        (.push highStack (fun r => LiftRowMachine.second true r.2)
          (.load (fun _ => (none, none)) (.goto (fun _ => ()))))))

private def program : Code :=
  .pop scheduleStack (fun _ i => (i, none))
    (.branch (fun r => r.1.isNone) .halt
      (.branch (fun r => (r.1.getD (.diagonal false)).readsSource)
        (.pop sourceStack (fun r b => (r.1, (r.1.getD (.diagonal false)).sign b)) emit)
        (.load (fun r => (r.1, (r.1.getD (.diagonal false)).sign none)) emit)))

/-- One schedule stack, one source stack, and two reversed output buffers. -/
def machine : FinTM2 where
  K := Stack
  k₀ := scheduleStack
  k₁ := lowStack
  Γ := alphabet
  Λ := Unit
  main := ()
  σ := Register
  initialState := (none, none)
  Γk₀Fin := inferInstanceAs (Fintype Instruction)
  m := fun _ => program

private def configuration (label : Option Unit) (is : List Instruction)
    (source low high : List Bool) : machine.Cfg where
  l := label
  var := (none, none)
  stk
    | (false, false) => is
    | (false, true) => source
    | (true, false) => low
    | (true, true) => high

/-- Start or resume processing an instruction schedule. -/
def scanning (is : List Instruction) (source low high : List Bool) : machine.Cfg :=
  configuration (some ()) is source low high

/-- The schedule is exhausted; the source and both buffers are retained. -/
def stopped (source low high : List Bool) : machine.Cfg :=
  configuration none [] source low high

private theorem cfg_eq {a b : machine.Cfg} (hl : a.l = b.l) (hv : a.var = b.var)
    (hs : a.stk = b.stk) : a = b := by
  cases a
  cases b
  congr

/-- One machine step consumes exactly one instruction and performs its two writes. -/
theorem step_cell (i : Instruction) (is : List Instruction) (source low high : List Bool) :
    machine.step (scanning (i :: is) source low high) =
      some (scanning is (cell i source).2
        (LiftRowMachine.second false (cell i source).1 ::
          LiftRowMachine.first false (cell i source).1 :: low)
        (LiftRowMachine.second true (cell i source).1 ::
          LiftRowMachine.first true (cell i source).1 :: high)) := by
  cases i
  case' diagonal consume => cases consume
  all_goals
    cases source
  all_goals
    apply congrArg some
    apply cfg_eq
    · rfl
    · rfl
    · funext k
      obtain ⟨a, b⟩ := k
      cases a <;> cases b <;> rfl

theorem step_done (source low high : List Bool) :
    machine.step (scanning [] source low high) = some (stopped source low high) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    obtain ⟨a, b⟩ := k
    cases a <;> cases b <;> rfl

/-- Exactly one step per cell. The machine is still running with an empty
schedule, with both buffers and the original unread suffix exposed. -/
theorem run_cells (is : List Instruction) (source low high : List Bool) :
    (flip Option.bind machine.step)^[is.length] (some (scanning is source low high)) =
      some (scanning [] (evaluate is source).2
        ((LiftRowMachine.expand false (evaluate is source).1).reverse ++ low)
        ((LiftRowMachine.expand true (evaluate is source).1).reverse ++ high)) := by
  induction is generalizing source low high with
  | nil => rfl
  | cons i is ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip Option.bind machine.step)^[is.length]
      (machine.step (scanning (i :: is) source low high)) = _
    rw [step_cell, ih]
    simp only [evaluate, LiftRowMachine.expand, List.flatMap_cons, LiftRowMachine.bits_eq,
      List.reverse_cons, List.append_assoc,
      List.cons_append, List.nil_append]

/-- Taking the final halt step preserves both buffers and the unread suffix. -/
theorem run_scanning (is : List Instruction) (source low high : List Bool) :
    (flip Option.bind machine.step)^[is.length + 1] (some (scanning is source low high)) =
      some (stopped (evaluate is source).2
        ((LiftRowMachine.expand false (evaluate is source).1).reverse ++ low)
        ((LiftRowMachine.expand true (evaluate is source).1).reverse ++ high)) := by
  rw [Function.iterate_succ_apply', run_cells]
  exact step_done _ _ _

end GraphIsoResearch.LiftCellMachine
