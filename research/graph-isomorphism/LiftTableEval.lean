import LiftRowPass
import LiftStreaming
import Mathlib.Data.Fintype.Option

/-! Load each reversed row schedule and run it on the shared source and
output stacks. The independent schedule tape survives each call. -/
namespace GraphIsoResearch.LiftTableEval

open Turing
open GraphIsomorphismResearch.MachineSimulation
open LiftCellMachine (Instruction evaluate)
open LiftRowMachine (expand expand_length)

abbrev Token := Option Instruction

/-- Rows are chronological, instructions within each row are reversed, and
every row has a terminator. The loader pushes a row onto the workspace. -/
def encodeSchedules (rows : List (List Instruction)) : List Token :=
  rows.flatMap fun row => row.reverse.map some ++ [none]

private abbrev Stack := Bool × Bool
private abbrev Banks := Option Stack
private abbrev RowLabel := Unit ⊕ Bool
private abbrev Label := Option RowLabel
private abbrev RowRegister := Option Instruction × Option Bool
private abbrev Register := Option Token × RowRegister
private abbrev scheduleStack : Stack := (false, false)

private def alphabet : Banks → Type
  | none => Token
  | some k => LiftRowPass.machine.Γ k

private def extend (tape : List Token) (S : ∀ k : Stack, List (LiftRowPass.machine.Γ k)) :
    ∀ k : Banks, List (alphabet k)
  | none => tape
  | some k => S k

private theorem extend_update (tape : List Token) (S : ∀ k : Stack, List (LiftRowPass.machine.Γ k))
    (k : Stack) (xs : List (LiftRowPass.machine.Γ k)) :
    extend tape (Function.update S k xs) = Function.update (extend tape S) (some k) xs := by
  funext b
  cases b with
  | none =>
    exact (Function.update_of_ne (show (none : Banks) ≠ some k from by simp)
      xs (extend tape S)).symm
  | some b =>
    by_cases h : b = k
    · subst b
      exact (Function.update_self k xs S).trans
        (Function.update_self (some k) xs (extend tape S)).symm
    · exact (Function.update_of_ne h xs S).trans
        (Function.update_of_ne (fun hb => h (Option.some.inj hb)) xs (extend tape S)).symm

private def rowContext (tape : List Token) :
    Context LiftRowPass.machine.Γ alphabet RowLabel Label RowRegister Register where
  stack := ⟨some, fun {_ _} h => Option.some.inj h⟩
  symbol k := Equiv.refl (LiftRowPass.machine.Γ k)
  label := ⟨some, fun {_ _} h => Option.some.inj h⟩
  reg r := (none, r)
  read := Prod.snd
  write r v := (r.1, v)
  read_reg _ := rfl
  write_reg _ _ := rfl
  embedStacks := extend tape
  lookup S k := (List.map_id (S k)).symm
  update S k xs := (extend_update tape S k xs).trans
    (congrArg (Function.update (extend tape S) (some k)) (List.map_id xs).symm)
  finish := some none

private abbrev Code := TM2.Stmt alphabet Label Register

private def initial : Register := (none, none, none)

private def jump (label : Label) : Code :=
  .load (fun _ => initial) (.goto (fun _ => label))

private def loadSchedule : Code :=
  .pop none (fun r sym => (sym, r.2)) (.branch (fun r => r.1.isNone)
    .halt
    (.branch (fun r => (r.1.getD none).isNone)
      (jump (some LiftRowPass.machine.main))
      (.push (some scheduleStack) (fun r => (r.1.getD none).getD (.constant false))
        (jump none))))

/-- The extra bank holds the schedule tape. The row program sees only its
original banks, and returns to the loader from its ordinary halt. -/
def machine : FinTM2 where
  K := Banks
  k₀ := none
  k₁ := some (true, false)
  Γ := alphabet
  Λ := Label
  main := none
  σ := Register
  initialState := initial
  Γk₀Fin := inferInstanceAs (Fintype Token)
  m
    | none => loadSchedule
    | some l => (rowContext []).compile (LiftRowPass.machine.m l)

private theorem compile_frame (tape : List Token) (q : LiftRowPass.machine.Stmt) :
    (rowContext []).compile q = (rowContext tape).compile q := by
  induction q <;> simp only [Context.compile, *] <;> rfl

private def loading (tape : List Token) (schedule : List Instruction)
    (source acc : List Bool) : machine.Cfg where
  l := some none
  var := initial
  stk := extend tape (LiftRowPass.starting schedule source acc).stk

/-- Begin with an empty row workspace, independent tape, and original source. -/
def starting (tape : List Token) (source acc : List Bool) : machine.Cfg :=
  loading tape [] source acc

/-- Halt with an empty tape and row workspace, retaining the unread original suffix. -/
def finished (source acc : List Bool) : machine.Cfg where
  l := none
  var := initial
  stk := extend [] (LiftRowPass.finished source acc).stk

private theorem cfg_eq {a b : machine.Cfg} (hl : a.l = b.l) (hv : a.var = b.var)
    (hs : a.stk = b.stk) : a = b := by
  cases a
  cases b
  congr

private theorem step_instruction (i : Instruction) (tape : List Token)
    (schedule : List Instruction) (source acc : List Bool) :
    machine.step (loading (some i :: tape) schedule source acc) =
      some (loading tape (i :: schedule) source acc) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    change Banks at k
    rcases k with (_ | ⟨a, b⟩)
    · rfl
    · cases a <;> cases b <;> rfl

private theorem step_boundary (tape : List Token) (schedule : List Instruction)
    (source acc : List Bool) :
    machine.step (loading (none :: tape) schedule source acc) =
      some ((rowContext tape).cfg (LiftRowPass.starting schedule source acc)) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    change Banks at k
    rcases k with (_ | ⟨a, b⟩)
    · rfl
    · cases a <;> cases b <;> rfl

private theorem step_end (source acc : List Bool) :
    machine.step (starting [] source acc) = some (finished source acc) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    change Banks at k
    rcases k with (_ | ⟨a, b⟩)
    · rfl
    · cases a <;> cases b <;> rfl

private abbrev Step := flip Option.bind machine.step

private theorem run_load (tokens schedule : List Instruction) (tape : List Token)
    (source acc : List Bool) :
    Step^[tokens.length + 1] (some (loading (tokens.map some ++ none :: tape) schedule source acc)) =
      some ((rowContext tape).cfg (LiftRowPass.starting (tokens.reverse ++ schedule) source acc)) := by
  induction tokens generalizing schedule with
  | nil => exact step_boundary tape schedule source acc
  | cons i tokens ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change Step^[tokens.length + 1]
      (machine.step (loading (some i :: (tokens.map some ++ none :: tape)) schedule source acc)) = _
    rw [step_instruction, ih]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    rfl

private theorem evaluate_length (is : List Instruction) (source : List Bool) :
    (evaluate is source).1.length = is.length := by
  induction is generalizing source with
  | nil => rfl
  | cons i is ih => simp [evaluate, ih]

/-- One row of state evolution, with the low and high outputs in forward order
before appending to the reversed accumulator. -/
def applyRow (is : List Instruction) (source acc : List Bool) : List Bool × List Bool :=
  let out := evaluate is source
  (out.2, (expand true out.1).reverse ++ ((expand false out.1).reverse ++ acc))

/-- Loading and evaluating a row returns to the loader with its independent
tape suffix, and both work buffers are again empty. -/
theorem run_one (is : List Instruction) (tape : List Token) (source acc : List Bool) :
    Step^[6 * is.length + 4]
      (some (starting (is.reverse.map some ++ none :: tape) source acc)) =
      some (starting tape (applyRow is source acc).1 (applyRow is source acc).2) := by
  have hLoad := run_load is.reverse [] tape source acc
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at hLoad
  have hPass := iterate_some (rowContext tape).cfg
    (f := LiftRowPass.machine.step) (g := machine.step)
    (fun {_ _} h => (rowContext tape).simulate_step
      (M := LiftRowPass.machine.m) (M' := machine.m)
      (fun l => compile_frame tape (LiftRowPass.machine.m l)) h) _
    (LiftRowPass.run_schedule is source acc)
  have ht := expand_length true (evaluate is source).1
  rw [evaluate_length] at ht
  have htime : (2 * (expand true (evaluate is source).1).length + 2) + (is.length + 1) +
      (is.length + 1) = 6 * is.length + 4 := by omega
  rw [← htime, Function.iterate_add_apply]
  exact (congrArg (Step^[(2 * (expand true (evaluate is source).1).length + 2) +
    (is.length + 1)]) hLoad).trans hPass

def evaluateSchedules : List (List Instruction) → List Bool → List Bool → List Bool × List Bool
  | [], source, acc => (source, acc)
  | row :: rows, source, acc =>
    let next := applyRow row source acc
    evaluateSchedules rows next.1 next.2

/-- The exact clock includes loading, both row buffers, and the final halt. -/
def clock : List (List Instruction) → ℕ
  | [] => 1
  | row :: rows => clock rows + (6 * row.length + 4)

theorem clock_bound (rows : List (List Instruction)) :
    clock rows ≤ 6 * (encodeSchedules rows).length + 1 := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    simp only [clock, encodeSchedules, List.flatMap_cons, List.length_append, List.length_map,
      List.length_reverse, List.length_cons, List.length_nil] at *
    omega

/-- Complete matrix-table execution in one finite machine. The bound concerns
only this evaluator, with the table already on the independent schedule tape. -/
theorem run_table (rows : List (List Instruction)) (source acc : List Bool) :
    Step^[clock rows] (some (starting (encodeSchedules rows) source acc)) =
      some (finished (evaluateSchedules rows source acc).1 (evaluateSchedules rows source acc).2) := by
  induction rows generalizing source acc with
  | nil => exact step_end source acc
  | cons row rows ih =>
    rw [clock, Function.iterate_add_apply]
    have h := run_one row (encodeSchedules rows) source acc
    have he : encodeSchedules (row :: rows) = row.reverse.map some ++ none :: encodeSchedules rows := by
      simp [encodeSchedules, List.append_assoc]
    rw [he, h]
    exact ih _ _

open LiftCellSchedule (schedule rowPlan)
open LiftMarkedRow (sourceRow)

/-- The chronological list of schedules for the numbered base vertices. -/
def tableRows (n : ℕ) : List (List Instruction) :=
  (List.range (4*(n+1)+3)).map fun u => schedule u (rowPlan n u)

/-- Every canonical row has the padded width. -/
theorem table_clock (n : ℕ) :
    clock (tableRows n) = 1 + (4*(n+1)+3) * (6 * (4*(n+1)+3) + 4) := by
  have hc (xs : List ℕ) :
      clock (xs.map fun u => schedule u (rowPlan n u)) =
        1 + xs.length * (6 * (4*(n+1)+3) + 4) := by
    induction xs with
    | nil => simp [clock]
    | cons x xs ih =>
      simp only [List.map_cons, clock, LiftCellSchedule.schedule_length,
        LiftCellSchedule.rowPlan_length, ih, List.length_cons, Nat.succ_mul]
      omega
  simpa only [tableRows, List.length_range] using hc (List.range (4*(n+1)+3))

private theorem exhausted (n u : ℕ) (bits : List Bool) (hbits : bits.length = n*n)
    (hu : n+2 ≤ u) : bits.drop ((u-2)*n) = [] := by
  apply List.drop_eq_nil_of_le
  rw [hbits]
  exact Nat.mul_le_mul_right n (by omega)

private theorem table_step (n u : ℕ) (bits suffix acc : List Bool) (hbits : bits.length = n*n) :
    applyRow (schedule u (rowPlan n u)) (bits.drop ((u-2)*n) ++ suffix) acc =
      (bits.drop (((u+1)-2)*n) ++ suffix,
        (LiftStreaming.outputRow n u (sourceRow n bits u)).reverse ++ acc) := by
  by_cases h : 2 ≤ u ∧ u < n+2
  · have hdrop : (bits.drop ((u-2)*n)).drop n = bits.drop (((u+1)-2)*n) := by
      rw [List.drop_drop, show (u+1)-2 = u-2+1 by omega, Nat.add_mul, Nat.one_mul]
    have hinput : sourceRow n bits u ++ (bits.drop (((u+1)-2)*n) ++ suffix) =
        bits.drop ((u-2)*n) ++ suffix := by
      rw [sourceRow, ← hdrop, ← List.append_assoc, List.take_append_drop]
    have hr := LiftCellSchedule.row_run n u (sourceRow n bits u) (bits.drop (((u+1)-2)*n) ++ suffix)
      (fun _ hhi => LiftMarkedRow.sourceRow_length n bits u hbits hhi)
    rw [if_pos h, hinput] at hr
    simp only [applyRow, hr, LiftStreaming.outputRow, List.reverse_append, List.append_assoc]
  · have hnext : bits.drop ((u-2)*n) = bits.drop (((u+1)-2)*n) := by
      by_cases he : u < 2
      · simp [show u-2 = 0 by omega, show (u+1)-2 = 0 by omega]
      · rw [exhausted n u bits hbits (by omega), exhausted n (u+1) bits hbits (by omega)]
    have hr := LiftCellSchedule.row_run n u (sourceRow n bits u) (bits.drop ((u-2)*n) ++ suffix)
      (fun _ hhi => LiftMarkedRow.sourceRow_length n bits u hbits hhi)
    rw [if_neg h] at hr
    simp only [applyRow, hr, LiftStreaming.outputRow, List.reverse_append, List.append_assoc]
    rw [hnext]

private theorem eval_range (n count u : ℕ) (bits suffix acc : List Bool)
    (hbits : bits.length = n*n) :
    evaluateSchedules ((List.range' u count).map fun v => schedule v (rowPlan n v))
      (bits.drop ((u-2)*n) ++ suffix) acc =
      (bits.drop (((u+count)-2)*n) ++ suffix,
        (LiftStreaming.expected n bits count u).reverse ++ acc) := by
  induction count generalizing u acc with
  | zero => simp [evaluateSchedules, LiftStreaming.expected]
  | succ count ih =>
    simp only [List.range'_succ, List.map_cons, evaluateSchedules,
      table_step n u bits suffix acc hbits]
    rw [ih]
    simp only [LiftStreaming.expected, List.reverse_append, List.append_assoc]
    rw [show u + 1 + count = u + (count+1) by omega]

open OMA.S_wpc_graph_isomorphism_in_p
open CompleteLift (query)

/-- The scheduled rows consume precisely the original matrix and append the
numbered complete lift's adjacency matrix to the reversed output. -/
theorem graph_table_eval (g : FiniteGraph) (suffix acc : List Bool) :
    evaluateSchedules (tableRows g.n) (adjBits g ++ suffix) acc =
      (suffix, (adjBits (query g)).reverse ++ acc) := by
  have hbits : (adjBits g).length = g.n*g.n := by simp [adjBits_length, pow_two]
  have hReference := LiftStreaming.full_correct g.n (adjBits g) suffix hbits
  rw [LiftRowLayout.numeric_matrix g] at hReference
  have hLoop := LiftStreaming.loop_correct g.n (4*(g.n+1)+3) 0 (adjBits g) suffix hbits
  simp only [Nat.zero_sub, Nat.zero_mul, List.drop_zero, Nat.zero_add] at hLoop
  have he := eval_range g.n (4*(g.n+1)+3) 0 (adjBits g) suffix acc hbits
  simp only [Nat.zero_sub, Nat.zero_mul, List.drop_zero, Nat.zero_add,
    List.range'_eq_map_range, List.map_map, Function.comp_def] at he
  exact he.trans (congrArg (fun p : List Bool × List Bool => (p.2, p.1.reverse ++ acc))
    (hLoop.symm.trans hReference))

theorem run_graph_matrix (g : FiniteGraph) (suffix acc : List Bool) :
    Step^[clock (tableRows g.n)]
      (some (starting (encodeSchedules (tableRows g.n)) (adjBits g ++ suffix) acc)) =
      some (finished suffix ((adjBits (query g)).reverse ++ acc)) := by
  have h := run_table (tableRows g.n) (adjBits g ++ suffix) acc
  simp only [graph_table_eval] at h
  exact h

end GraphIsoResearch.LiftTableEval
