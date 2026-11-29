import LiftCellSchedule
import LiftIndexedEmitMachine

/-! Compile a const/read plan and a unary diagonal index to a row instruction
schedule. The machine keeps unary tokens separate from source-read symbols. -/
namespace GraphIsoResearch.LiftScheduleMachine

open Turing
open LiftCellMachine (Instruction)
open LiftCellSchedule (ordinary schedule)

private def emitter : LiftIndexedEmitMachine.Emitter (Option Bool) Instruction where
  ordinary := ordinary
  marked x := .diagonal x.isNone
  defaultInput := none
  defaultOutput := .constant false

/-- A unary token is absent. The plan's absent entry is a present read symbol. -/
abbrev encodeInput (p : ℕ × List (Option Bool)) : List (Option (Option Bool)) :=
  LiftIndexedEmitMachine.encodeInput p

abbrev machine : FinTM2 := LiftIndexedEmitMachine.machine emitter

private theorem result_eq (k : ℕ) (plan : List (Option Bool)) :
    LiftIndexedEmitMachine.result emitter k plan = schedule k plan := by
  induction plan generalizing k with
  | nil => cases k <;> rfl
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change ordinary x :: LiftIndexedEmitMachine.result emitter k xs = ordinary x :: schedule k xs
      rw [ih]

theorem schedule_trace (k : ℕ) (plan : List (Option Bool)) :
    (flip bind machine.step)^[(plan.length+1) + (k-plan.length+1) + (plan.length+1) + (k+1)]
      (some (initList machine (encodeInput (k, plan)))) =
      some (haltList machine (schedule k plan)) := by
  rw (config := { transparency := .default }) [← result_eq]
  exact LiftIndexedEmitMachine.mark_trace emitter k plan

def outputs (k : ℕ) (plan : List (Option Bool)) :
    TM2OutputsInTime machine (encodeInput (k, plan)) (some (schedule k plan))
      (2*(encodeInput (k, plan)).length+4) := by
  rw (config := { transparency := .default }) [← result_eq]
  exact LiftIndexedEmitMachine.outputs emitter k plan

/-- Generate a schedule with linear time in the encoded index and plan length. -/
noncomputable def compute : TM2ComputableInPolyTime encodeInput id
    (fun (p : ℕ × List (Option Bool)) => schedule p.1 p.2) := by
  have h : (fun (p : ℕ × List (Option Bool)) => LiftIndexedEmitMachine.result emitter p.1 p.2) =
      (fun p => schedule p.1 p.2) := funext fun p => result_eq p.1 p.2
  exact h ▸ LiftIndexedEmitMachine.compute emitter

end GraphIsoResearch.LiftScheduleMachine
