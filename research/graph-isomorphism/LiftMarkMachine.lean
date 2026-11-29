import LiftMarkedRow
import LiftIndexedEmitMachine

/-! A finite stack machine for marking one position of a Boolean row. -/
namespace GraphIsoResearch.LiftMarkMachine

open Turing
open LiftMarkedRow (markAt)

abbrev Cell := Option Bool

private def emitter : LiftIndexedEmitMachine.Emitter Bool Cell where
  ordinary := some
  marked := fun _ => none
  defaultInput := false
  defaultOutput := none

/-- Initial unary tokens are distinct from the Boolean data bits. -/
abbrev encodeInput (p : ℕ × List Bool) : List Cell :=
  LiftIndexedEmitMachine.encodeInput p

abbrev machine : FinTM2 := LiftIndexedEmitMachine.machine emitter

private theorem result_eq (k : ℕ) (row : List Bool) :
    LiftIndexedEmitMachine.result emitter k row = markAt k row := by
  induction row generalizing k with
  | nil => cases k <;> rfl
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change some x :: LiftIndexedEmitMachine.result emitter k xs = some x :: markAt k xs
      rw [ih]

/-- Exact trace, including cleanup if the index is beyond the row end. -/
theorem mark_trace (k : ℕ) (row : List Bool) :
    (flip bind machine.step)^[(row.length+1) + (k-row.length+1) + (row.length+1) + (k+1)]
      (some (initList machine (encodeInput (k, row)))) =
      some (haltList machine (markAt k row)) := by
  rw (config := { transparency := .default }) [← result_eq]
  exact LiftIndexedEmitMachine.mark_trace emitter k row

def outputs (k : ℕ) (row : List Bool) :
    TM2OutputsInTime machine (encodeInput (k, row)) (some (markAt k row))
      (2*(encodeInput (k, row)).length+4) := by
  rw (config := { transparency := .default }) [← result_eq]
  exact LiftIndexedEmitMachine.outputs emitter k row

/-- A row and its unary diagonal position can be marked in linear time. -/
noncomputable def compute : TM2ComputableInPolyTime encodeInput id
    (fun (p : ℕ × List Bool) => markAt p.1 p.2) := by
  have h : (fun (p : ℕ × List Bool) => LiftIndexedEmitMachine.result emitter p.1 p.2) =
      (fun p => markAt p.1 p.2) := funext fun p => result_eq p.1 p.2
  exact h ▸ LiftIndexedEmitMachine.compute emitter

end GraphIsoResearch.LiftMarkMachine
