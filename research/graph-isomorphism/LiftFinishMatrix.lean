import LiftTableEval
import LiftSize

/-! The table evaluator hands its reversed graph word directly to a reversal
loop on the same machine, with one additional output bank. -/
namespace GraphIsoResearch.LiftFinishMatrix

open Turing
open GraphIsomorphismResearch.MachineSimulation
open LiftCellMachine (Instruction)
open LiftTableEval (Token tableRows encodeSchedules)
open OMA.S_wpc_graph_isomorphism_in_p
open CompleteLift (query)

private abbrev TableBank := Option (Bool × Bool)
private abbrev Banks := Option TableBank
private abbrev TableLabel := Option (Unit ⊕ Bool)
private abbrev Label := Option TableLabel
private abbrev TableRegister := Option Token × Option Instruction × Option Bool
private abbrev Register := TableRegister × Option Bool

private def alphabet : Banks → Type
  | none => Bool
  | some k => LiftTableEval.machine.Γ k

private def extend (out : List Bool) (S : ∀ k : TableBank, List (LiftTableEval.machine.Γ k)) :
    ∀ k : Banks, List (alphabet k)
  | none => out
  | some k => S k

private theorem extend_update (out : List Bool) (S : ∀ k : TableBank, List (LiftTableEval.machine.Γ k))
    (k : TableBank) (xs : List (LiftTableEval.machine.Γ k)) :
    extend out (Function.update S k xs) = Function.update (extend out S) (some k) xs := by
  funext b
  cases b with
  | none =>
    exact (Function.update_of_ne (show (none : Banks) ≠ some k from by simp)
      xs (extend out S)).symm
  | some b =>
    by_cases h : b = k
    · subst b
      exact (Function.update_self k xs S).trans
        (Function.update_self (some k) xs (extend out S)).symm
    · exact (Function.update_of_ne h xs S).trans
        (Function.update_of_ne (fun hb => h (Option.some.inj hb)) xs (extend out S)).symm

private def tableContext :
    Context LiftTableEval.machine.Γ alphabet TableLabel Label TableRegister Register where
  stack := ⟨some, fun {_ _} h => Option.some.inj h⟩
  symbol k := Equiv.refl (LiftTableEval.machine.Γ k)
  label := ⟨some, fun {_ _} h => Option.some.inj h⟩
  reg v := (v, none)
  read := Prod.fst
  write w v := (v, w.2)
  read_reg _ := rfl
  write_reg _ _ := rfl
  embedStacks := extend []
  lookup S k := (List.map_id (S k)).symm
  update S k xs := (extend_update [] S k xs).trans
    (congrArg (Function.update (extend [] S) (some k)) (List.map_id xs).symm)
  finish := some none

private abbrev Code := TM2.Stmt alphabet Label Register

private def initial : Register := (LiftTableEval.machine.initialState, none)

private def reverseCode : Code :=
  .pop (some (some (true, false))) (fun v sym => (v.1, sym))
    (.branch (fun v => v.2.isNone)
      .halt
      (.push none (fun v => v.2.getD false) (.load (fun _ => initial) (.goto (fun _ => none)))))

/-- The only extra stack is the forward output. The table halt enters reversal
directly, so handing off the word takes no extra transition. -/
def machine : FinTM2 where
  K := Banks
  k₀ := some none
  k₁ := none
  Γ := alphabet
  Λ := Label
  main := some LiftTableEval.machine.main
  σ := Register
  initialState := initial
  Γk₀Fin := inferInstanceAs (Fintype Token)
  m
    | none => reverseCode
    | some l => tableContext.compile (LiftTableEval.machine.m l)

/-- Install the schedule tape, original adjacency, and reversed resized header. -/
def starting (tape : List Token) (source headerRev : List Bool) : machine.Cfg :=
  tableContext.cfg (LiftTableEval.starting tape source headerRev)

private def reversing (suffix rawRev acc : List Bool) : machine.Cfg where
  l := some none
  var := initial
  stk := extend acc (LiftTableEval.finished suffix rawRev).stk

/-- All internal banks are cleared apart from an optionally preserved suffix. -/
def finished (suffix out : List Bool) : machine.Cfg where
  l := none
  var := initial
  stk := extend out (LiftTableEval.finished suffix []).stk

private theorem cfg_eq {a b : machine.Cfg} (hl : a.l = b.l) (hv : a.var = b.var)
    (hs : a.stk = b.stk) : a = b := by
  cases a
  cases b
  congr

theorem finished_clean (out : List Bool) : finished [] out = haltList machine out := by
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    change Banks at k
    rcases k with (_ | (_ | ⟨a, b⟩))
    · rfl
    · rfl
    · cases a <;> cases b <;> rfl

private theorem handoff (suffix rawRev : List Bool) :
    tableContext.cfg (LiftTableEval.finished suffix rawRev) = reversing suffix rawRev [] := rfl

private theorem step_bit (suffix rawRev acc : List Bool) (b : Bool) :
    machine.step (reversing suffix (b :: rawRev) acc) =
      some (reversing suffix rawRev (b :: acc)) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    change Banks at k
    rcases k with (_ | (_ | ⟨a, b⟩))
    · rfl
    · rfl
    · cases a <;> cases b <;> rfl

private theorem step_end (suffix acc : List Bool) :
    machine.step (reversing suffix [] acc) = some (finished suffix acc) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    change Banks at k
    rcases k with (_ | (_ | ⟨a, b⟩))
    · rfl
    · rfl
    · cases a <;> cases b <;> rfl

private abbrev Step := flip Option.bind machine.step

private theorem run_reverse (suffix rawRev acc : List Bool) :
    Step^[rawRev.length + 1] (some (reversing suffix rawRev acc)) =
      some (finished suffix (rawRev.reverse ++ acc)) := by
  induction rawRev generalizing acc with
  | nil => exact step_end suffix acc
  | cons b bs ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change Step^[bs.length + 1] (machine.step (reversing suffix (b :: bs) acc)) = _
    rw [step_bit, ih]
    simp only [List.reverse_cons, List.singleton_append, List.append_assoc]

/-- The resized header in forward order, ready to reverse into the accumulator. -/
def resizedHeader (g : FiniteGraph) : List Bool :=
  delimit (Computability.encodeNat (query g).n)

/-- Exact number of steps from the prepared graph configuration. -/
noncomputable def clock (g : FiniteGraph) : ℕ :=
  ((encodeGraph (query g)).length+1) + LiftTableEval.clock (tableRows g.n)

theorem clock_eq (g : FiniteGraph) :
    clock g = (query g).n^2 + 2 * (Computability.encodeNat (query g).n).length + 3 +
      (4*(g.n+1)+3) * (6*(4*(g.n+1)+3)+4) := by
  simp only [clock, encodeGraph, List.length_append, delimit_length, adjBits_length,
    LiftTableEval.table_clock]
  omega

private theorem table_clock_le (n : ℕ) :
    LiftTableEval.clock (tableRows n) ≤ 6 * ((4*(n+1)+3)*(4*(n+1)+4)) + 1 := by
  rw [LiftTableEval.table_clock]
  calc
    _ ≤ 1 + (4*(n+1)+3) * (6*(4*(n+1)+4)) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
    _ = _ := by ring

/-- The table and reversal phase for both graphs is linear in the original
official input, excluding preparation of its header and schedule tapes. -/
theorem pair_clock_bound (g h : FiniteGraph) :
    clock g + clock h ≤ 941 * (encodeGraphPair (g,h)).length := by
  have hg := table_clock_le g.n
  have hh := table_clock_le h.n
  have hScan := LiftCellSchedule.pair_scan_clock g h
  have hSize := LiftSize.pair_length g h
  have hWords : (encodeGraph (query g)).length + (encodeGraph (query h)).length ≤
      (encodeGraphPair (query g, query h)).length := by
    simp only [encodeGraphPair, List.length_append, delimit_length]
    omega
  have hMinimum : 4 ≤ (encodeGraphPair (g,h)).length := by
    rw [encodeGraphPair_length]
    omega
  unfold clock
  omega

/-- Compute the complete encoded graph on the output stack, preserving any
unread source suffix on its original stack. -/
theorem run_graph (g : FiniteGraph) (suffix : List Bool) :
    Step^[clock g]
      (some (starting (encodeSchedules (tableRows g.n)) (adjBits g ++ suffix) (resizedHeader g).reverse)) =
      some (finished suffix (encodeGraph (query g))) := by
  have hTable := iterate_some tableContext.cfg
    (f := LiftTableEval.machine.step) (g := machine.step)
    (fun {_ _} h => tableContext.simulate_step
      (M := LiftTableEval.machine.m) (M' := machine.m) (fun _ => rfl) h) _
    (LiftTableEval.run_graph_matrix g suffix (resizedHeader g).reverse)
  rw [handoff] at hTable
  have hReverse := run_reverse suffix ((adjBits (query g)).reverse ++ (resizedHeader g).reverse) []
  have hLen : ((adjBits (query g)).reverse ++ (resizedHeader g).reverse).length =
      (encodeGraph (query g)).length := by
    simp [encodeGraph, resizedHeader, Nat.add_comm]
  rw [hLen] at hReverse
  simp only [List.reverse_append, List.reverse_reverse, List.append_nil] at hReverse
  rw [clock, Function.iterate_add_apply]
  exact (congrArg (Step^[(encodeGraph (query g)).length + 1]) hTable).trans hReverse

/-- A complete graph uses all the source bits and leaves a genuine clean halt. -/
theorem clean_graph (g : FiniteGraph) :
    Step^[clock g]
      (some (starting (encodeSchedules (tableRows g.n)) (adjBits g) (resizedHeader g).reverse)) =
      some (haltList machine (encodeGraph (query g))) := by
  simpa only [List.append_nil, finished_clean] using run_graph g []

end GraphIsoResearch.LiftFinishMatrix
