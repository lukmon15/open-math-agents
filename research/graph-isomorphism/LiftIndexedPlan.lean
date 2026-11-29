import LiftIndexedEmitMachine
import LiftPlanMachine

namespace GraphIsoResearch.LiftIndexedPlan

open Turing LiftCellMachine LiftCellSchedule LiftPlanMachine LiftVertexMachine

/-- Generate a row schedule directly from vertex categories. Index counting,
diagonal handling, and constant-versus-read selection share a single machine. -/
def emitter (row : VertexType) : LiftIndexedEmitMachine.Emitter VertexType Instruction where
  ordinary x := ordinary (letter row x)
  marked x := .diagonal (letter row x).isNone
  defaultInput := .padding
  defaultOutput := .constant false

theorem result_eq (row : VertexType) (k : ℕ) (cols : List VertexType) :
    LiftIndexedEmitMachine.result (emitter row) k cols = schedule k (cols.map (letter row)) := by
  induction cols generalizing k with
  | nil => cases k <;> rfl
  | cons col cols ih =>
    cases k with
    | zero => simp [LiftIndexedEmitMachine.result, schedule, emitter, List.map_map, Function.comp_def]
    | succ k =>
      change ordinary (letter row col) :: LiftIndexedEmitMachine.result (emitter row) k cols =
        ordinary (letter row col) :: schedule k (cols.map (letter row))
      rw [ih]

/-- At every in-range row index the exact cost of schedule generation is
two column traversals, one index traversal and four control transitions. -/
theorem run (n u : ℕ) (hu : u < 4*(n+1)+3) :
    let machine := LiftIndexedEmitMachine.machine (emitter (rowType n u))
    (flip Option.bind machine.step)^[2*(4*(n+1)+3)+u+4]
      (some (initList machine (LiftIndexedEmitMachine.encodeInput (u,vertices n)))) =
      some (haltList machine (schedule u (rowPlan n u))) := by
  dsimp only
  have h := LiftIndexedEmitMachine.mark_trace (emitter (rowType n u)) u (vertices n)
  rw (config := { transparency := .default }) [result_eq, word_plan, vertices_length] at h
  have clock : (4*(n+1)+3+1) + (u-(4*(n+1)+3)+1) + (4*(n+1)+3+1) + (u+1) =
      2*(4*(n+1)+3)+u+4 := by omega
  rw [clock] at h
  exact h

end GraphIsoResearch.LiftIndexedPlan
