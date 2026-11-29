import LiftCellSchedule
import LiftRowFlush
import MachineSimulation

/-! Run the cell evaluator followed by the row flush on the same banks. -/
namespace GraphIsoResearch.LiftRowPass

open Turing
open GraphIsomorphismResearch.MachineSimulation
open LiftCellMachine (Instruction evaluate)
open LiftCellSchedule (schedule rowPlan)
open LiftMarkedRow (markedRow)
open LiftRowMachine (expand)

private abbrev Stack := Bool × Bool
private abbrev Alphabet := LiftCellMachine.machine.Γ
private abbrev Register := Option Instruction × Option Bool
private abbrev Labels := Unit ⊕ Bool

private def onSameBanks {L L' : Type} (label : L ↪ L') (finish : Option L') :
    Context Alphabet Alphabet L L' Register Register where
  stack := Function.Embedding.refl _
  symbol k := Equiv.refl (Alphabet k)
  label := label
  reg := id
  read := id
  write _ v := v
  read_reg _ := rfl
  write_reg _ _ := rfl
  embedStacks := id
  lookup S k := (List.map_id (S k)).symm
  update S k xs := congrArg (Function.update S k) (List.map_id xs).symm
  finish := finish

private def cellsContext : Context Alphabet Alphabet Unit Labels Register Register :=
  onSameBanks Function.Embedding.inl (some (.inr false))

private def flushContext : Context Alphabet Alphabet Bool Labels Register Register :=
  onSameBanks Function.Embedding.inr none

/-- The cell phase jumps straight to the flush phase after consuming the schedule. -/
def machine : FinTM2 where
  K := Stack
  k₀ := (false, false)
  k₁ := (true, false)
  Γ := Alphabet
  Λ := Labels
  main := .inl ()
  σ := Register
  initialState := (none, none)
  Γk₀Fin := inferInstanceAs (Fintype Instruction)
  m := Sum.elim (fun l => cellsContext.compile (LiftCellMachine.machine.m l))
    (fun l => flushContext.compile (LiftRowFlush.machine.m l))

/-- Install the schedule, remaining source bits, and previous reversed output. -/
def starting (is : List Instruction) (source acc : List Bool) : machine.Cfg :=
  cellsContext.cfg (LiftCellMachine.scanning is source acc [])

/-- The unread source and reversed output remain. Both working buffers are empty. -/
def finished (source acc : List Bool) : machine.Cfg :=
  flushContext.cfg (LiftRowFlush.flushed source acc)

private theorem handoff (source low high : List Bool) :
    cellsContext.cfg (LiftCellMachine.stopped source low high) =
      flushContext.cfg (LiftRowFlush.starting source low high) := rfl

/-- Exact joined trace on any instruction schedule. The former cell halt
is itself the jump, so it adds no transition beyond the cell machine's clock. -/
theorem run_schedule (is : List Instruction) (source acc : List Bool) :
    (flip Option.bind machine.step)^[
      (2 * (expand true (evaluate is source).1).length + 2) + (is.length + 1)]
      (some (starting is source acc)) =
      some (finished (evaluate is source).2
        ((expand true (evaluate is source).1).reverse ++
          ((expand false (evaluate is source).1).reverse ++ acc))) := by
  have hCells := iterate_some cellsContext.cfg
    (f := LiftCellMachine.machine.step) (g := machine.step)
    (fun {_ _} h => cellsContext.simulate_step (M := LiftCellMachine.machine.m)
      (M' := machine.m) (fun _ => rfl) h)
    (is.length + 1) (LiftCellMachine.run_scanning is source acc [])
  rw [List.append_nil, handoff] at hCells
  have hFlush := iterate_some flushContext.cfg
    (f := LiftRowFlush.machine.step) (g := machine.step)
    (fun {_ _} h => flushContext.simulate_step (M := LiftRowFlush.machine.m)
      (M' := machine.m) (fun _ => rfl) h)
    _
    (LiftRowFlush.run_flush (evaluate is source).2
      ((expand false (evaluate is source).1).reverse ++ acc)
      ((expand true (evaluate is source).1).reverse))
  simp only [List.length_reverse] at hFlush
  rw [Function.iterate_add_apply]
  exact (congrArg ((flip Option.bind machine.step)^[
    2 * (expand true (evaluate is source).1).length + 2]) hCells).trans hFlush

/-- One base row emits its two lifted rows, in row-major order within the
reversed accumulator, using a fixed linear clock in the padded width. -/
theorem run_row (n u : ℕ) (row rest acc : List Bool)
    (width : 2 ≤ u → u < n+2 → row.length = n) :
    (flip Option.bind machine.step)^[5 * (4*(n+1)+3) + 3]
      (some (starting (schedule u (rowPlan n u))
        (if 2 ≤ u ∧ u < n+2 then row ++ rest else rest) acc)) =
      some (finished rest
        ((expand true (markedRow n u row)).reverse ++
          ((expand false (markedRow n u row)).reverse ++ acc))) := by
  have h := run_schedule (schedule u (rowPlan n u))
    (if 2 ≤ u ∧ u < n+2 then row ++ rest else rest) acc
  rw [LiftCellSchedule.row_run n u row rest width,
    LiftRowMachine.expand_length, LiftMarkedRow.markedRow_length n u row width,
    LiftCellSchedule.schedule_length, LiftCellSchedule.rowPlan_length] at h
  have ht : 2 * (2 * (4*(n+1)+3)) + 2 + (4*(n+1)+3+1) = 5 * (4*(n+1)+3) + 3 := by
    omega
  rw [ht] at h
  exact h

end GraphIsoResearch.LiftRowPass
