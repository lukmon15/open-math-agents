import LiftPlanMachine
import LiftCellMachine
import Mathlib.Tactic

/-! Verified column-control bridge. The marker at the diagonal retains the
row's source-consumption behavior, including original-graph diagonal bits. -/
namespace GraphIsoResearch.LiftMatrixDriver
open LiftVertexMachine LiftPlanMachine LiftCellSchedule LiftCellMachine

/-- Replace exactly the selected vertex token with a diagonal marker. -/
def markColumns : ℕ → List VertexType → List (Option VertexType)
  | _, [] => []
  | 0, _ :: xs => none :: xs.map some
  | k+1, x :: xs => some x :: markColumns k xs

/-- Convert the next column token into the already verified cell instruction.
    Diagonal markers read the source exactly for an original row. -/
def instruction (row : VertexType) : Option VertexType → Instruction
  | none => .diagonal (decide (row = .original))
  | some col => ordinary (letter row col)

private lemma letter_self (row : VertexType) :
    (letter row row).isNone = decide (row = .original) := by
  cases row <;> rfl

/-- A marked vertex layout generates exactly the diagonal-aware instruction
    schedule, provided its marked position has the chosen row type. -/
theorem mark_schedule (row : VertexType) (u : ℕ) (word : List VertexType)
    (h : word[u]? = some row) :
    (markColumns u word).map (instruction row) = schedule u (word.map (letter row)) := by
  induction word generalizing u with
  | nil => cases u <;> simp at h
  | cons x xs ih =>
    cases u with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst x
      simp [markColumns, instruction, schedule, List.map_map, Function.comp_def, letter_self]
    | succ u =>
      simp only [List.getElem?_cons_succ] at h
      simp [markColumns, instruction, schedule, ih u h]

/-- A row's vertex word, with its current vertex marked, generates exactly the
    row plan consumed by the concrete cell machine. -/
theorem layout_schedule (n u : ℕ) (hu : u < 4*(n+1)+3) :
    (markColumns u (vertices n)).map (instruction (rowType n u)) =
      schedule u (rowPlan n u) := by
  rw [mark_schedule (rowType n u) u (vertices n) (rowType_get n u hu), word_plan]

/-- A concrete cell-machine row trace when its schedule is generated from the
    marked vertex layout. The unread source and both reversed buffers are exact. -/
theorem row_trace (n u : ℕ) (hu : u < 4*(n+1)+3)
    (row rest low high : List Bool)
    (width : 2 ≤ u → u < n+2 → row.length = n) :
    (flip Option.bind LiftCellMachine.machine.step)^[4*(n+1)+4]
      (some (LiftCellMachine.scanning ((markColumns u (vertices n)).map (instruction (rowType n u)))
        (if 2 ≤ u ∧ u < n+2 then row ++ rest else rest) low high)) =
      some (stopped rest
        ((LiftRowMachine.expand false (LiftMarkedRow.markedRow n u row)).reverse ++ low)
        ((LiftRowMachine.expand true (LiftMarkedRow.markedRow n u row)).reverse ++ high)) := by
  rw [layout_schedule n u hu]
  exact machine_row n u row rest low high width

namespace InlineColumns

private abbrev Stack := Bool × Bool
private def alphabet : Stack → Type
  | (false,false) => Option VertexType
  | _ => Bool
private abbrev Register := Option (Option VertexType) × Option Bool
private abbrev Code := Turing.TM2.Stmt alphabet Unit Register
private def ins (row : VertexType) (r : Register) : Instruction :=
  instruction row (r.1.getD none)
private def sign (row : VertexType) (r : Register) (b : Option Bool) : Option Bool :=
  (cell (ins row r) b.toList).1
private def emit : Code :=
  .push (true,false) (fun r => LiftRowMachine.first false r.2)
    (.push (true,false) (fun r => LiftRowMachine.second false r.2)
      (.push (true,true) (fun r => LiftRowMachine.first true r.2)
        (.push (true,true) (fun r => LiftRowMachine.second true r.2)
          (.load (fun _ => (none,none)) (.goto (fun _ => ()))))))
private def program (row : VertexType) : Code :=
  .pop (false,false) (fun _ x => (x,none))
    (.branch (fun r => r.1.isNone) .halt
      (.branch (fun r => (ins row r).readsSource)
        (.pop (false,true) (fun r b => (r.1, sign row r b)) emit)
        (.load (fun r => (r.1, sign row r none)) emit)))

def machine (row : VertexType) : Turing.FinTM2 where
  K := Stack
  k₀ := (false,false)
  k₁ := (true,false)
  Γ := alphabet
  Λ := Unit
  main := ()
  σ := Register
  initialState := (none,none)
  Γk₀Fin := inferInstanceAs (Fintype (Option VertexType))
  m := fun _ => program row

def configuration (row : VertexType) (label : Option Unit) (columns : List (Option VertexType))
    (source low high : List Bool) : (machine row).Cfg where
  l := label
  var := (none,none)
  stk
    | (false,false) => columns
    | (false,true) => source
    | (true,false) => low
    | (true,true) => high

def scanning (row : VertexType) (columns : List (Option VertexType)) (source low high : List Bool) :=
  configuration row (some ()) columns source low high

def stopped (row : VertexType) (source low high : List Bool) :=
  configuration row none [] source low high

private theorem cfg_eq {row : VertexType} {a b : (machine row).Cfg}
    (hl : a.l = b.l) (hv : a.var = b.var) (hs : a.stk = b.stk) : a = b := by
  cases a; cases b; congr

theorem step_column (row : VertexType) (col : Option VertexType) (columns : List (Option VertexType))
    (source low high : List Bool) :
    (machine row).step (scanning row (col::columns) source low high) =
      some (scanning row columns (cell (instruction row col) source).2
        (LiftRowMachine.second false (cell (instruction row col) source).1 ::
          LiftRowMachine.first false (cell (instruction row col) source).1 :: low)
        (LiftRowMachine.second true (cell (instruction row col) source).1 ::
          LiftRowMachine.first true (cell (instruction row col) source).1 :: high)) := by
  cases col with
  | none =>
    cases row <;> cases source <;> apply congrArg some <;> apply cfg_eq <;> try rfl
    all_goals
      funext k
      obtain ⟨a,b⟩ := k
      cases a <;> cases b <;> rfl
  | some c =>
    cases c <;> cases row <;> cases source <;> apply congrArg some <;> apply cfg_eq <;> try rfl
    all_goals
      funext k
      obtain ⟨a,b⟩ := k
      cases a <;> cases b <;> rfl

theorem step_done (row : VertexType) (source low high : List Bool) :
    (machine row).step (scanning row [] source low high) = some (stopped row source low high) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    obtain ⟨a,b⟩ := k
    cases a <;> cases b <;> rfl

theorem run_columns (row : VertexType) (columns : List (Option VertexType))
    (source low high : List Bool) :
    (flip Option.bind (machine row).step)^[columns.length+1]
      (some (scanning row columns source low high)) =
      some (stopped row (evaluate (columns.map (instruction row)) source).2
        ((LiftRowMachine.expand false (evaluate (columns.map (instruction row)) source).1).reverse ++ low)
        ((LiftRowMachine.expand true (evaluate (columns.map (instruction row)) source).1).reverse ++ high)) := by
  have h : (flip Option.bind (machine row).step)^[columns.length]
      (some (scanning row columns source low high)) =
      some (scanning row [] (evaluate (columns.map (instruction row)) source).2
        ((LiftRowMachine.expand false (evaluate (columns.map (instruction row)) source).1).reverse ++ low)
        ((LiftRowMachine.expand true (evaluate (columns.map (instruction row)) source).1).reverse ++ high)) := by
    induction columns generalizing source low high with
    | nil => rfl
    | cons col cols ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      change (flip Option.bind (machine row).step)^[cols.length]
        ((machine row).step (scanning row (col::cols) source low high)) = _
      rw [step_column, ih]
      simp only [List.map_cons, evaluate, LiftRowMachine.expand, List.flatMap_cons,
        LiftRowMachine.bits_eq, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
  rw [Function.iterate_succ_apply', h]
  exact step_done _ _ _ _

end InlineColumns

end GraphIsoResearch.LiftMatrixDriver
