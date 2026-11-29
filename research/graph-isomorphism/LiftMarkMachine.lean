import LiftMarkedRow
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-! A finite stack machine for marking one position of a Boolean row. -/
namespace GraphIsoResearch.LiftMarkMachine

open Turing Turing.TM2 StateTransition Polynomial
open LiftMarkedRow (markAt markAt_length)

abbrev Cell := Option Bool

/-- The initial unary tokens cannot be confused with the data bits. -/
def encodeInput (p : ℕ × List Bool) : List Cell :=
  List.replicate p.1 none ++ p.2.map some

private abbrev Register := Option Cell × Bool
private abbrev Code := Stmt (fun _ : Fin 4 => Cell) (Fin 5) Register
private def initial : Register := (none, false)
private def save (_ : Register) (a : Option Cell) : Register := (a, false)
private def jump (label : Fin 5) : Code :=
  .load (fun _ => initial) (.goto (fun _ => label))

-- Stacks 0, 1, 2 and 3 hold input, the unary counter, reversed output and output.
private def program (label : Fin 5) : Code :=
  match label.val with
  | 0 =>
    .peek 0 save (.branch (fun v => v.1 == some none)
      (.pop 0 save (.push 1 (fun _ => none) (jump 0))) (jump 1))
  | 1 =>
    .pop 0 save (.branch (fun v => v.1.isSome)
      (.pop 1 (fun v a => (v.1, a.isNone)) (.branch Prod.snd
        (.push 2 (fun _ => none) (jump 2))
        (.push 2 (fun v => v.1.getD none) (jump 1))))
      (jump 3))
  | 2 =>
    .pop 0 save (.branch (fun v => v.1.isSome)
      (.push 2 (fun v => v.1.getD none) (jump 2)) (jump 3))
  | 3 =>
    .pop 1 save (.branch (fun v => v.1.isSome) (jump 3) (jump 4))
  | _ =>
    .pop 2 save (.branch (fun v => v.1.isSome)
      (.push 3 (fun v => v.1.getD none) (jump 4))
      (.load (fun _ => initial) .halt))

def machine : FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 3
  Γ := fun _ => Cell
  Λ := Fin 5
  main := 0
  σ := Register
  initialState := initial
  m := program

private def cfg (label : Fin 5) (input counter rev out : List Cell) : machine.Cfg where
  l := some label
  var := initial
  stk := ![input, counter, rev, out]

private abbrev unary (k : ℕ) : List Cell := List.replicate k none

private theorem cfg_eq {a b : machine.Cfg} (hl : a.l = b.l) (hv : a.var = b.var)
    (hs : a.stk = b.stk) : a = b := by
  cases a
  cases b
  congr

private theorem init_cfg (xs : List Cell) : initList machine xs = cfg 0 xs [] [] [] := by
  apply cfg_eq
  · rfl
  · rfl
  · funext i
    change Fin 4 at i
    fin_cases i <;> rfl

private theorem parse_token (xs : List Cell) (k : ℕ) :
    machine.step (cfg 0 (none :: xs) (unary k) [] []) =
      some (cfg 0 xs (unary (k+1)) [] []) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext i
    change Fin 4 at i
    fin_cases i <;> rfl

private theorem parse_data (row : List Bool) (k : ℕ) :
    machine.step (cfg 0 (row.map some) (unary k) [] []) =
      some (cfg 1 (row.map some) (unary k) [] []) := by
  cases row <;> rfl

private theorem before_token (b : Bool) (xs : List Cell) (k : ℕ) (rev : List Cell) :
    machine.step (cfg 1 (some b :: xs) (unary (k+1)) rev []) =
      some (cfg 1 xs (unary k) (some b :: rev) []) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext i
    change Fin 4 at i
    fin_cases i <;> rfl

private theorem before_mark (b : Bool) (xs rev : List Cell) :
    machine.step (cfg 1 (some b :: xs) [] rev []) =
      some (cfg 2 xs [] (none :: rev) []) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext i
    change Fin 4 at i
    fin_cases i <;> rfl

private theorem before_end (k : ℕ) (rev : List Cell) :
    machine.step (cfg 1 [] (unary k) rev []) =
      some (cfg 3 [] (unary k) rev []) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext i
    change Fin 4 at i
    fin_cases i <;> rfl

private theorem after_bit (b : Bool) (xs rev : List Cell) :
    machine.step (cfg 2 (some b :: xs) [] rev []) =
      some (cfg 2 xs [] (some b :: rev) []) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext i
    change Fin 4 at i
    fin_cases i <;> rfl

private theorem after_end (rev : List Cell) :
    machine.step (cfg 2 [] [] rev []) = some (cfg 3 [] [] rev []) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext i
    change Fin 4 at i
    fin_cases i <;> rfl

private theorem drain_token (k : ℕ) (rev : List Cell) :
    machine.step (cfg 3 [] (unary (k+1)) rev []) =
      some (cfg 3 [] (unary k) rev []) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext i
    change Fin 4 at i
    fin_cases i <;> rfl

private theorem drain_end (rev : List Cell) :
    machine.step (cfg 3 [] [] rev []) = some (cfg 4 [] [] rev []) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext i
    change Fin 4 at i
    fin_cases i <;> rfl

private theorem reverse_bit (x : Cell) (xs out : List Cell) :
    machine.step (cfg 4 [] [] (x :: xs) out) =
      some (cfg 4 [] [] xs (x :: out)) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext i
    change Fin 4 at i
    fin_cases i <;> rfl

private theorem reverse_end (out : List Cell) :
    machine.step (cfg 4 [] [] [] out) = some (haltList machine out) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext i
    change Fin 4 at i
    fin_cases i <;> rfl

private abbrev Step := flip bind machine.step

private theorem advance {a b c : machine.Cfg} {time : ℕ}
    (one : machine.step a = some b) (rest : Step^[time] (some b) = some c) :
    Step^[time+1] (some a) = some c := by
  rw [Function.iterate_succ_apply]
  change Step^[time] (machine.step a) = some c
  rw [one]
  exact rest

private theorem parse_run (k p : ℕ) (row : List Bool) :
    Step^[k+1] (some (cfg 0 (unary k ++ row.map some) (unary p) [] [])) =
      some (cfg 1 (row.map some) (unary (k+p)) [] []) := by
  induction k generalizing p with
  | zero =>
    simp only [Nat.zero_add, List.replicate_zero, List.nil_append, Function.iterate_one]
    exact parse_data row p
  | succ k ih =>
    have rest := ih (p+1)
    rw [show k + (p+1) = k+1+p by omega] at rest
    exact advance (parse_token (unary k ++ row.map some) p) rest

private theorem after_run (row : List Bool) (rev : List Cell) :
    Step^[row.length+1] (some (cfg 2 (row.map some) [] rev [])) =
      some (cfg 3 [] [] ((row.map some).reverse ++ rev) []) := by
  induction row generalizing rev with
  | nil => exact after_end rev
  | cons b bs ih =>
    simpa only [List.length_cons, List.map_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append] using
      advance (after_bit b (bs.map some) rev) (ih (some b :: rev))

private theorem before_run (k : ℕ) (row : List Bool) (rev : List Cell) :
    Step^[row.length+1] (some (cfg 1 (row.map some) (unary k) rev [])) =
      some (cfg 3 [] (unary (k-row.length)) ((markAt k row).reverse ++ rev) []) := by
  induction row generalizing k rev with
  | nil =>
    simp only [List.length_nil, Nat.zero_add, Nat.sub_zero, markAt, List.map_nil,
      List.reverse_nil, List.nil_append, Function.iterate_one]
    exact before_end k rev
  | cons b bs ih =>
    cases k with
    | zero =>
      simpa [markAt, List.append_assoc] using
        advance (before_mark b (bs.map some) rev) (after_run bs (none :: rev))
    | succ k =>
      simpa [markAt, List.append_assoc] using
        advance (before_token b (bs.map some) k rev) (ih k (some b :: rev))

private theorem drain_run (k : ℕ) (rev : List Cell) :
    Step^[k+1] (some (cfg 3 [] (unary k) rev [])) = some (cfg 4 [] [] rev []) := by
  induction k with
  | zero => exact drain_end rev
  | succ k ih => exact advance (drain_token k rev) ih

private theorem reverse_run (xs out : List Cell) :
    Step^[xs.length+1] (some (cfg 4 [] [] xs out)) =
      some (haltList machine (xs.reverse ++ out)) := by
  induction xs generalizing out with
  | nil => exact reverse_end out
  | cons x xs ih =>
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using
      advance (reverse_bit x xs out) (ih (x :: out))

/-- Complete exact trace, including draining an index beyond the row end. -/
theorem mark_trace (k : ℕ) (row : List Bool) :
    Step^[(row.length+1) + (k-row.length+1) + (row.length+1) + (k+1)]
      (some (initList machine (encodeInput (k, row)))) =
      some (haltList machine (markAt k row)) := by
  rw [init_cfg, Function.iterate_add_apply]
  rw (config := { transparency := .default })
    [show encodeInput (k, row) = unary k ++ row.map some from rfl, parse_run k 0 row]
  simp only [Nat.add_zero]
  rw (config := { transparency := .default }) [Function.iterate_add_apply, before_run]
  rw (config := { transparency := .default }) [Function.iterate_add_apply, drain_run]
  simp only [List.append_nil]
  have h := reverse_run (markAt k row).reverse []
  simpa only [List.length_reverse, markAt_length, List.reverse_reverse, List.append_nil] using h

def outputs (k : ℕ) (row : List Bool) :
    TM2OutputsInTime machine (encodeInput (k, row)) (some (markAt k row))
      (2*(encodeInput (k, row)).length+4) where
  steps := (row.length+1) + (k-row.length+1) + (row.length+1) + (k+1)
  evals_in_steps := mark_trace k row
  steps_le_m := by
    simp [encodeInput]
    omega

/-- A row and its unary diagonal position can be marked in linear time. -/
noncomputable def compute : TM2ComputableInPolyTime
    encodeInput id (fun (p : ℕ × List Bool) => markAt p.1 p.2) where
  tm := machine
  inputAlphabet := Equiv.refl Cell
  outputAlphabet := Equiv.refl Cell
  time := 2*X+4
  outputsFun p := by
    change TM2OutputsInTime machine (List.map id (encodeInput p))
      (some (List.map id (markAt p.1 p.2))) ((2*X+4 : Polynomial ℕ).eval (encodeInput p).length)
    rw (config := { transparency := .default }) [List.map_id, List.map_id]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    exact outputs p.1 p.2

end GraphIsoResearch.LiftMarkMachine
