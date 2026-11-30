import TriangleInput
import StreamTransferMachine
import ConeQuery
import Encoding

namespace GraphIsoResearch.ConeMatrixMachine

open Turing Turing.TM2 Polynomial
open OMA.S_wpc_graph_isomorphism_in_p

/-- The source order is unary; the first false separates it from the matrix.
Stacks 1, 2 and 3 hold the remaining rows, width marks and spent width marks.
Stack 4 accumulates the output in reverse. -/
abbrev Code := Stmt (fun _ : Fin 5 => Bool) (Fin 6) (Option Bool)

private def go (l : Fin 6) : Code := .load (fun _ => none) (.goto (fun _ => l))
private def pop (k : Fin 5) (s : Code) : Code := .pop k (fun _ b => b) s
private def mark (k : Fin 5) (s : Code) : Code := .push k (fun _ => true) s

private def program (l : Fin 6) : Code :=
  if l = 0 then .push 4 (fun _ => false) (go 1)
  else if l = 1 then
    pop 0 (.branch (fun x => x.getD false) (mark 1 (mark 2 (mark 4 (go 1)))) (go 2))
  else if l = 2 then pop 1 (.branch Option.isSome (mark 4 (go 3)) (go 5))
  else if l = 3 then pop 2 (.branch Option.isSome
    (pop 0 (.push 4 (fun b => b.getD false) (mark 3 (go 3)))) (go 4))
  else if l = 4 then pop 3 (.branch Option.isSome (mark 2 (go 4)) (go 2))
  else pop 2 (.branch Option.isSome (go 5) (.load (fun _ => none) .halt))

def machine : FinTM2 where
  K := Fin 5
  k₀ := 0
  k₁ := 4
  Γ := fun _ => Bool
  Λ := Fin 6
  main := 0
  σ := Option Bool
  initialState := none
  m := program

/-- The local states of the row transducer have a cleared register. -/
def state (l : Option (Fin 6)) (input rows width spent buffer : List Bool) : machine.Cfg where
  l := l
  var := none
  stk := ![input, rows, width, spent, buffer]

private theorem cfgEq {a b : machine.Cfg} (hl : a.l = b.l) (hv : a.var = b.var)
    (hs : a.stk = b.stk) : a = b := by cases a; cases b; congr

private theorem init (xs : List Bool) : initList machine xs = state (some 0) xs [] [] [] [] := by
  apply cfgEq <;> try rfl
  funext k
  change Fin 5 at k
  fin_cases k <;> rfl

private theorem boot (xs : List Bool) :
    machine.step (state (some 0) xs [] [] [] []) =
      some (state (some 1) xs [] [] [] [false]) := by
  apply congrArg some
  apply cfgEq <;> try rfl
  funext k
  change Fin 5 at k
  fin_cases k <;> rfl

private theorem seedStep (xs r w out : List Bool) :
    machine.step (state (some 1) (true :: xs) r w [] out) =
      some (state (some 1) xs (true :: r) (true :: w) [] (true :: out)) := by
  apply congrArg some
  apply cfgEq <;> try rfl
  funext k
  change Fin 5 at k
  fin_cases k <;> rfl

private theorem cellStep (b : Bool) (xs r w s out : List Bool) :
    machine.step (state (some 3) (b :: xs) r (true :: w) s out) =
      some (state (some 3) xs r w (true :: s) (b :: out)) := by
  apply congrArg some
  apply cfgEq <;> try rfl
  funext k
  change Fin 5 at k
  fin_cases k <;> rfl

private theorem restoreStep (xs r w s out : List Bool) :
    machine.step (state (some 4) xs r w (true :: s) out) =
      some (state (some 4) xs r (true :: w) s out) := by
  apply congrArg some
  apply cfgEq <;> try rfl
  funext k
  change Fin 5 at k
  fin_cases k <;> rfl

private theorem clearStep (w out : List Bool) :
    machine.step (state (some 5) [] [] (true :: w) [] out) =
      some (state (some 5) [] [] w [] out) := by
  apply congrArg some
  apply cfgEq <;> try rfl
  funext k
  change Fin 5 at k
  fin_cases k <;> rfl

private theorem seedEnd (xs r w out : List Bool) :
    machine.step (state (some 1) (false :: xs) r w [] out) =
      some (state (some 2) xs r w [] out) := by
  apply congrArg some
  apply cfgEq <;> try rfl
  funext k
  change Fin 5 at k
  fin_cases k <;> rfl

private theorem rowStep (xs r w out : List Bool) :
    machine.step (state (some 2) xs (true :: r) w [] out) =
      some (state (some 3) xs r w [] (true :: out)) := by
  apply congrArg some
  apply cfgEq <;> try rfl
  funext k
  change Fin 5 at k
  fin_cases k <;> rfl

private theorem cellEnd (xs r s out : List Bool) :
    machine.step (state (some 3) xs r [] s out) =
      some (state (some 4) xs r [] s out) := by
  apply congrArg some
  apply cfgEq <;> try rfl
  funext k
  change Fin 5 at k
  fin_cases k <;> rfl

private theorem restoreEnd (xs r w out : List Bool) :
    machine.step (state (some 4) xs r w [] out) =
      some (state (some 2) xs r w [] out) := by
  apply congrArg some
  apply cfgEq <;> try rfl
  funext k
  change Fin 5 at k
  fin_cases k <;> rfl

private theorem rowEnd (w out : List Bool) :
    machine.step (state (some 2) [] [] w [] out) =
      some (state (some 5) [] [] w [] out) := by
  apply congrArg some
  apply cfgEq <;> try rfl
  funext k
  change Fin 5 at k
  fin_cases k <;> rfl

private theorem clearEnd (out : List Bool) :
    machine.step (state (some 5) [] [] [] [] out) = some (haltList machine out) := by
  apply congrArg some
  apply cfgEq <;> try rfl
  funext k
  change Fin 5 at k
  fin_cases k <;> rfl

private abbrev step := flip Option.bind machine.step
private abbrev marks (n : ℕ) := List.replicate n true

private theorem runSeed (n : ℕ) (xs r w out : List Bool) :
    step^[n+1] (some (state (some 1) (marks n ++ false :: xs) r w [] out)) =
      some (state (some 2) xs (marks n ++ r) (marks n ++ w) [] (marks n ++ out)) := by
  induction n generalizing r w out with
  | zero => exact seedEnd xs r w out
  | succ n ih =>
    rw [Nat.succ_add, Function.iterate_succ_apply]
    change step^[n+1] (machine.step (state (some 1) (true :: (marks n ++ false :: xs)) r w [] out)) = _
    rw [seedStep, ih]
    simp only [List.replicate_succ', List.append_assoc, List.singleton_append]

private theorem runCells (row xs r s out : List Bool) :
    step^[row.length+1] (some (state (some 3) (row ++ xs) r (marks row.length) s out)) =
      some (state (some 4) xs r [] (marks row.length ++ s) (row.reverse ++ out)) := by
  induction row generalizing s out with
  | nil => exact cellEnd xs r s out
  | cons b row ih =>
    rw [List.length_cons, Nat.succ_add, Function.iterate_succ_apply]
    change step^[row.length+1] (machine.step (state (some 3) (b :: (row ++ xs)) r
      (true :: marks row.length) s out)) = _
    rw [cellStep, ih]
    simp only [List.replicate_succ', List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem runRestore (n : ℕ) (xs r w out : List Bool) :
    step^[n+1] (some (state (some 4) xs r w (marks n) out)) =
      some (state (some 2) xs r (marks n ++ w) [] out) := by
  induction n generalizing w with
  | zero => exact restoreEnd xs r w out
  | succ n ih =>
    rw [Nat.succ_add, Function.iterate_succ_apply]
    change step^[n+1] (machine.step (state (some 4) xs r w (true :: marks n) out)) = _
    rw [restoreStep, ih]
    simp only [List.replicate_succ', List.append_assoc, List.singleton_append]

private theorem runClear (n : ℕ) (out : List Bool) :
    step^[n+1] (some (state (some 5) [] [] (marks n) [] out)) =
      some (haltList machine out) := by
  induction n with
  | zero => exact clearEnd out
  | succ n ih =>
    rw [Nat.succ_add, Function.iterate_succ_apply]
    change step^[n+1] (machine.step (state (some 5) [] [] (true :: marks n) [] out)) = _
    rw [clearStep, ih]

/-- A list of rows, each prefixed by its adjacency to the apex. -/
def body (rows : List (List Bool)) : List Bool := rows.flatMap (true :: ·)

private theorem runRows (n : ℕ) (rows : List (List Bool)) (out : List Bool)
    (width : ∀ row ∈ rows, row.length = n) :
    step^[rows.length*(2*n+3)] (some (state (some 2) rows.flatten
      (marks rows.length) (marks n) [] out)) =
      some (state (some 2) [] [] (marks n) [] ((body rows).reverse ++ out)) := by
  induction rows generalizing out with
  | nil => simp [body]
  | cons row rows ih =>
    have head : row.length = n := width row (by simp)
    have tail : ∀ row ∈ rows, row.length = n := fun r hr => width r (by simp [hr])
    have clock : (row :: rows).length * (2*n+3) =
        rows.length * (2*n+3) + (n+1 + (n+1 + 1)) := by
      rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    rw [clock, Function.iterate_add_apply, Function.iterate_add_apply,
      Function.iterate_add_apply]
    change step^[rows.length*(2*n+3)]
      (step^[n+1] (step^[n+1]
        (machine.step (state (some 2) (row ++ rows.flatten) (true :: marks rows.length)
          (marks n) [] out)))) = _
    rw [rowStep, ← head, runCells]
    simp only [List.append_nil]
    rw [runRestore]
    simp only [List.append_nil, head]
    rw [ih _ tail]
    simp [body, List.append_assoc]

/-- The cone matrix has one new first row and column. -/
def matrix (n : ℕ) (rows : List (List Bool)) : List Bool :=
  (false :: marks n) ++ body rows

def clock (n : ℕ) : ℕ := (n+2) + n*(2*n+3) + (n+2)

/-- Operational run for arbitrary square Boolean matrices. -/
theorem run (n : ℕ) (rows : List (List Bool)) (count : rows.length = n)
    (width : ∀ row ∈ rows, row.length = n) :
    step^[clock n] (some (initList machine (marks n ++ false :: rows.flatten))) =
      some (haltList machine (matrix n rows).reverse) := by
  rw [init, clock]
  have time : n+2 + n*(2*n+3) + (n+2) = (n+1+1) + (n*(2*n+3) + (n+1+1)) := by omega
  have seed : step^[n+1+1] (some (state (some 0)
      (marks n ++ false :: rows.flatten) [] [] [] [])) =
      some (state (some 2) rows.flatten (marks n) (marks n) [] (marks n ++ [false])) := by
    rw [Function.iterate_succ_apply]
    change step^[n+1] (machine.step (state (some 0)
      (marks n ++ false :: rows.flatten) [] [] [] [])) = _
    rw [boot, runSeed]
    simp only [List.append_nil]
  have bodyRun := runRows n rows (marks n ++ [false]) width
  rw [count] at bodyRun
  rw [time, Function.iterate_add_apply step (n+1+1) (n*(2*n+3)+(n+1+1)) _,
    Function.iterate_add_apply step (n*(2*n+3)) (n+1+1) _, seed, bodyRun,
    Function.iterate_succ_apply]
  change step^[n+1] (machine.step (state (some 2) [] [] (marks n) []
    ((body rows).reverse ++ (marks n ++ [false])))) = _
  rw [rowEnd, runClear]
  simp [matrix, List.reverse_replicate, List.append_assoc]

/-- The clock is linear in the number of input bits, including the unary order. -/
theorem clock_bound (n : ℕ) : clock n ≤ 5*(n + 1 + n*n) := by
  unfold clock
  nlinarith

abbrev coneGraph := ConeQuery.query

private theorem official (g : FiniteGraph) :
    step^[clock g.n] (some (initList machine (TriangleInput.encoding g))) =
      some (haltList machine (adjBits (coneGraph g)).reverse) := by
  rw [TriangleInput.encoding, ← ConeQuery.rows_flatten, ConeQuery.matrix_correct]
  exact run g.n (ConeQuery.rows g) (ConeQuery.rows_count g) (ConeQuery.rows_width g)

private abbrev R := StreamTransferMachine.machine Bool

noncomputable def forwardMachine : FinTM2 := MachineComposition.machine machine R (Equiv.refl Bool)

noncomputable def inputAlphabet : forwardMachine.Γ forwardMachine.k₀ ≃ Bool :=
  (Turing.MachineStacks.leftAlphabet machine R machine.k₀).symm

noncomputable def outputAlphabet : forwardMachine.Γ forwardMachine.k₁ ≃ Bool :=
  (Turing.MachineStacks.rightAlphabet machine R (Equiv.refl Bool) R.k₁).symm

noncomputable def forwardClock (g : FiniteGraph) : ℕ :=
  (adjBits (coneGraph g)).length + 1 + clock g.n

/-- Run with the standard initial stack bank and finish with only the forward matrix. -/
noncomputable def forwardRun (g : FiniteGraph) :
    TM2OutputsInTime forwardMachine ((TriangleInput.encoding g).map inputAlphabet.symm)
      (some ((adjBits (coneGraph g)).map outputAlphabet.symm)) (forwardClock g) := by
  let xs := adjBits (coneGraph g)
  let first : TM2OutputsInTime machine (TriangleInput.encoding g) (some xs.reverse) (clock g.n) :=
    { steps := clock g.n
      evals_in_steps := official g
      steps_le_m := le_rfl }
  have second :
      TM2OutputsInTime R (xs.reverse.map (Equiv.refl Bool)) (some xs) (xs.length+1) := by
    rw (config := {transparency := .default}) [show (⇑(Equiv.refl Bool)) = id from rfl, List.map_id]
    have result := StreamTransferMachine.outputs Bool xs.reverse
    rw [List.reverse_reverse, List.length_reverse] at result
    exact result
  exact MachineComposition.outputs machine R (Equiv.refl Bool) first second

theorem forwardClock_bound (g : FiniteGraph) :
    forwardClock g ≤ 10 * (TriangleInput.encoding g).length := by
  have h := clock_bound g.n
  simp only [forwardClock, TriangleInput.encoding, ConeQuery.query, adjBits_length,
    List.length_append, List.length_cons, List.length_replicate] at *
  nlinarith

/-- Compute the official cone adjacency matrix from a unary-header graph word. -/
noncomputable def compute :
    TM2ComputableInPolyTime TriangleInput.encoding (fun g => adjBits (coneGraph g)) id where
  tm := forwardMachine
  inputAlphabet := inputAlphabet
  outputAlphabet := outputAlphabet
  time := C 10 * X
  outputsFun g := by
    refine { forwardRun g with steps_le_m := ?_ }
    simpa only [eval_mul, eval_C, eval_X] using
      (forwardRun g).steps_le_m.trans (forwardClock_bound g)

end GraphIsoResearch.ConeMatrixMachine
