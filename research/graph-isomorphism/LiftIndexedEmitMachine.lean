import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-! A reusable finite stack machine that emits one symbol per input symbol,
using a distinct rule at a supplied unary index. -/
namespace GraphIsoResearch.LiftIndexedEmitMachine

open Turing Turing.TM2 StateTransition Polynomial

variable {α β : Type}

/-- The two emission rules and defaults for the machine's finite registers. -/
structure Emitter (α β : Type) where
  ordinary : α → β
  marked : α → β
  defaultInput : α
  defaultOutput : β

/-- Unary index tokens are distinct from every data token. -/
def encodeInput (p : ℕ × List α) : List (Option α) :=
  List.replicate p.1 none ++ p.2.map some

/-- Apply the special emission rule at the index, if the input reaches it. -/
def result (E : Emitter α β) : ℕ → List α → List β
  | _, [] => []
  | 0, x :: xs => E.marked x :: xs.map E.ordinary
  | k+1, x :: xs => E.ordinary x :: result E k xs

theorem result_length (E : Emitter α β) (k : ℕ) (xs : List α) :
    (result E k xs).length = xs.length := by
  induction xs generalizing k with
  | nil => simp [result]
  | cons x xs ih => cases k <;> simp [result, ih]

private abbrev Stack := Bool × Bool
private abbrev inputStack : Stack := (false, false)
private abbrev countStack : Stack := (false, true)
private abbrev reversedStack : Stack := (true, false)
private abbrev outputStack : Stack := (true, true)

private def alphabet (α β : Type) : Stack → Type
  | (false, _) => Option α
  | (true, _) => β

private abbrev Register (α β : Type) := Option (Option α) × Option β × Bool
private abbrev Code (α β : Type) := Stmt (alphabet α β) (Fin 5) (Register α β)
private def initial : Register α β := (none, none, false)
private def saveInput (_ : Register α β) (a : Option (Option α)) : Register α β :=
  (a, none, false)
private def saveOutput (_ : Register α β) (b : Option β) : Register α β :=
  (none, b, false)
private def jump (label : Fin 5) : Code α β :=
  .load (fun _ => initial) (.goto (fun _ => label))

private def program (E : Emitter α β) (label : Fin 5) : Code α β :=
  let payload (v : Register α β) := (v.1.getD none).getD E.defaultInput
  match label.val with
  | 0 =>
    .peek inputStack saveInput (.branch (fun v =>
      match v.1 with | some none => true | _ => false)
      (.pop inputStack saveInput (.push countStack (fun _ => none) (jump 0))) (jump 1))
  | 1 =>
    .pop inputStack saveInput (.branch (fun v => v.1.isSome)
      (.pop countStack (fun v a => (v.1, none, a.isNone)) (.branch (fun v => v.2.2)
        (.push reversedStack (fun v => E.marked (payload v)) (jump 2))
        (.push reversedStack (fun v => E.ordinary (payload v)) (jump 1))))
      (jump 3))
  | 2 =>
    .pop inputStack saveInput (.branch (fun v => v.1.isSome)
      (.push reversedStack (fun v => E.ordinary (payload v)) (jump 2)) (jump 3))
  | 3 =>
    .pop countStack saveInput (.branch (fun v => v.1.isSome) (jump 3) (jump 4))
  | _ =>
    .pop reversedStack saveOutput (.branch (fun v => v.2.1.isSome)
      (.push outputStack (fun v => v.2.1.getD E.defaultOutput) (jump 4))
      (.load (fun _ => initial) .halt))

variable [Fintype α] [Fintype β] (E : Emitter α β)

def machine : FinTM2 where
  K := Stack
  k₀ := inputStack
  k₁ := outputStack
  Γ := alphabet α β
  Λ := Fin 5
  main := 0
  σ := Register α β
  initialState := initial
  Γk₀Fin := inferInstanceAs (Fintype (Option α))
  m := program E

private def stk (input counter : List (Option α)) (rev out : List β) :
    (s : Stack) → List (alphabet α β s)
  | (false, false) => input
  | (false, true) => counter
  | (true, false) => rev
  | (true, true) => out

private def cfg (label : Fin 5) (input counter : List (Option α))
    (rev out : List β) : (machine E).Cfg where
  l := some label
  var := initial
  stk := stk input counter rev out

private abbrev unary (k : ℕ) : List (Option α) := List.replicate k none

private theorem cfg_eq {a b : (machine E).Cfg} (hl : a.l = b.l) (hv : a.var = b.var)
    (hs : a.stk = b.stk) : a = b := by
  cases a
  cases b
  congr

private theorem init_cfg (xs : List (Option α)) : initList (machine E) xs = cfg E 0 xs [] [] [] := by
  apply cfg_eq E
  · rfl
  · rfl
  · funext i
    change Bool × Bool at i
    rcases i with ⟨a, b⟩
    cases a <;> cases b <;> rfl

private theorem parse_token (xs : List (Option α)) (k : ℕ) :
    (machine E).step (cfg E 0 (none :: xs) (unary k) [] []) =
      some (cfg E 0 xs (unary (k+1)) [] []) := by
  apply congrArg some
  apply cfg_eq E
  · rfl
  · rfl
  · funext i
    change Bool × Bool at i
    rcases i with ⟨a, b⟩
    cases a <;> cases b <;> rfl

private theorem parse_data (row : List α) (k : ℕ) :
    (machine E).step (cfg E 0 (row.map some) (unary k) [] []) =
      some (cfg E 1 (row.map some) (unary k) [] []) := by
  cases row <;> rfl

private theorem before_token (b : α) (xs : List (Option α)) (k : ℕ) (rev : List β) :
    (machine E).step (cfg E 1 (some b :: xs) (unary (k+1)) rev []) =
      some (cfg E 1 xs (unary k) (E.ordinary b :: rev) []) := by
  apply congrArg some
  apply cfg_eq E
  · rfl
  · rfl
  · funext i
    change Bool × Bool at i
    rcases i with ⟨a, b⟩
    cases a <;> cases b <;> rfl

private theorem before_mark (b : α) (xs : List (Option α)) (rev : List β) :
    (machine E).step (cfg E 1 (some b :: xs) [] rev []) =
      some (cfg E 2 xs [] (E.marked b :: rev) []) := by
  apply congrArg some
  apply cfg_eq E
  · rfl
  · rfl
  · funext i
    change Bool × Bool at i
    rcases i with ⟨a, b⟩
    cases a <;> cases b <;> rfl

private theorem before_end (k : ℕ) (rev : List β) :
    (machine E).step (cfg E 1 [] (unary k) rev []) =
      some (cfg E 3 [] (unary k) rev []) := by
  apply congrArg some
  apply cfg_eq E
  · rfl
  · rfl
  · funext i
    change Bool × Bool at i
    rcases i with ⟨a, b⟩
    cases a <;> cases b <;> rfl

private theorem after_bit (b : α) (xs : List (Option α)) (rev : List β) :
    (machine E).step (cfg E 2 (some b :: xs) [] rev []) =
      some (cfg E 2 xs [] (E.ordinary b :: rev) []) := by
  apply congrArg some
  apply cfg_eq E
  · rfl
  · rfl
  · funext i
    change Bool × Bool at i
    rcases i with ⟨a, b⟩
    cases a <;> cases b <;> rfl

private theorem after_end (rev : List β) :
    (machine E).step (cfg E 2 [] [] rev []) = some (cfg E 3 [] [] rev []) := by
  apply congrArg some
  apply cfg_eq E
  · rfl
  · rfl
  · funext i
    change Bool × Bool at i
    rcases i with ⟨a, b⟩
    cases a <;> cases b <;> rfl

private theorem drain_token (k : ℕ) (rev : List β) :
    (machine E).step (cfg E 3 [] (unary (k+1)) rev []) =
      some (cfg E 3 [] (unary k) rev []) := by
  apply congrArg some
  apply cfg_eq E
  · rfl
  · rfl
  · funext i
    change Bool × Bool at i
    rcases i with ⟨a, b⟩
    cases a <;> cases b <;> rfl

private theorem drain_end (rev : List β) :
    (machine E).step (cfg E 3 [] [] rev []) = some (cfg E 4 [] [] rev []) := by
  apply congrArg some
  apply cfg_eq E
  · rfl
  · rfl
  · funext i
    change Bool × Bool at i
    rcases i with ⟨a, b⟩
    cases a <;> cases b <;> rfl

private theorem reverse_bit (x : β) (xs out : List β) :
    (machine E).step (cfg E 4 [] [] (x :: xs) out) =
      some (cfg E 4 [] [] xs (x :: out)) := by
  apply congrArg some
  apply cfg_eq E
  · rfl
  · rfl
  · funext i
    change Bool × Bool at i
    rcases i with ⟨a, b⟩
    cases a <;> cases b <;> rfl

private theorem reverse_end (out : List β) :
    (machine E).step (cfg E 4 [] [] [] out) = some (haltList (machine E) out) := by
  apply congrArg some
  apply cfg_eq E
  · rfl
  · rfl
  · funext i
    change Bool × Bool at i
    rcases i with ⟨a, b⟩
    cases a <;> cases b <;> rfl

private abbrev Step := flip bind (machine E).step

private theorem advance {a b c : (machine E).Cfg} {time : ℕ}
    (one : (machine E).step a = some b) (rest : (Step E)^[time] (some b) = some c) :
    (Step E)^[time+1] (some a) = some c := by
  rw [Function.iterate_succ_apply]
  change (Step E)^[time] ((machine E).step a) = some c
  rw [one]
  exact rest

private theorem parse_run (k p : ℕ) (row : List α) :
    (Step E)^[k+1] (some (cfg E 0 (unary k ++ row.map some) (unary p) [] [])) =
      some (cfg E 1 (row.map some) (unary (k+p)) [] []) := by
  induction k generalizing p with
  | zero =>
    simp only [Nat.zero_add, List.replicate_zero, List.nil_append, Function.iterate_one]
    exact parse_data E row p
  | succ k ih =>
    have rest := ih (p+1)
    rw [show k + (p+1) = k+1+p by omega] at rest
    have hunary : unary (k+1) = (none : Option α) :: unary k := List.replicate_succ
    rw (config := { transparency := .default }) [hunary, List.cons_append]
    exact advance E (parse_token E (unary k ++ row.map some) p) rest

private theorem after_run (row : List α) (rev : List β) :
    (Step E)^[row.length+1] (some (cfg E 2 (row.map some) [] rev [])) =
      some (cfg E 3 [] [] ((row.map E.ordinary).reverse ++ rev) []) := by
  induction row generalizing rev with
  | nil => exact after_end E rev
  | cons b bs ih =>
    simpa only [List.length_cons, List.map_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append] using
      advance E (after_bit E b (bs.map some) rev) (ih (E.ordinary b :: rev))

private theorem before_run (k : ℕ) (row : List α) (rev : List β) :
    (Step E)^[row.length+1] (some (cfg E 1 (row.map some) (unary k) rev [])) =
      some (cfg E 3 [] (unary (k-row.length)) ((result E k row).reverse ++ rev) []) := by
  induction row generalizing k rev with
  | nil =>
    simp only [List.length_nil, Nat.zero_add, Nat.sub_zero, result, List.map_nil,
      List.reverse_nil, List.nil_append, Function.iterate_one]
    exact before_end E k rev
  | cons b bs ih =>
    cases k with
    | zero =>
      simpa [result, List.append_assoc] using
        advance E (before_mark E b (bs.map some) rev) (after_run E bs (E.marked b :: rev))
    | succ k =>
      simpa [result, List.append_assoc] using
        advance E (before_token E b (bs.map some) k rev) (ih k (E.ordinary b :: rev))

private theorem drain_run (k : ℕ) (rev : List β) :
    (Step E)^[k+1] (some (cfg E 3 [] (unary k) rev [])) = some (cfg E 4 [] [] rev []) := by
  induction k with
  | zero => exact drain_end E rev
  | succ k ih => exact advance E (drain_token E k rev) ih

private theorem reverse_run (xs out : List β) :
    (Step E)^[xs.length+1] (some (cfg E 4 [] [] xs out)) =
      some (haltList (machine E) (xs.reverse ++ out)) := by
  induction xs generalizing out with
  | nil => exact reverse_end E out
  | cons x xs ih =>
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using
      advance E (reverse_bit E x xs out) (ih (x :: out))

/-- Complete exact trace, including draining an index beyond the row end. -/
theorem mark_trace (k : ℕ) (row : List α) :
    (Step E)^[(row.length+1) + (k-row.length+1) + (row.length+1) + (k+1)]
      (some (initList (machine E) (encodeInput (k, row)))) =
      some (haltList (machine E) (result E k row)) := by
  rw [init_cfg E, Function.iterate_add_apply]
  rw (config := { transparency := .default })
    [show encodeInput (k, row) = unary k ++ row.map some from rfl, parse_run E k 0 row]
  simp only [Nat.add_zero]
  rw (config := { transparency := .default }) [Function.iterate_add_apply, before_run E]
  rw (config := { transparency := .default }) [Function.iterate_add_apply, drain_run E]
  simp only [List.append_nil]
  have h := reverse_run E (result E k row).reverse []
  rw (config := { transparency := .default })
    [List.length_reverse, result_length, List.reverse_reverse, List.append_nil] at h
  exact h

def outputs (k : ℕ) (row : List α) :
    TM2OutputsInTime (machine E) (encodeInput (k, row)) (some (result E k row))
      (2*(encodeInput (k, row)).length+4) where
  steps := (row.length+1) + (k-row.length+1) + (row.length+1) + (k+1)
  evals_in_steps := mark_trace E k row
  steps_le_m := by
    simp [encodeInput]
    omega

/-- An indexed emission rule is computable in linear time. -/
noncomputable def compute : TM2ComputableInPolyTime
    encodeInput id (fun (p : ℕ × List α) => result E p.1 p.2) where
  tm := machine E
  inputAlphabet := Equiv.refl (Option α)
  outputAlphabet := Equiv.refl β
  time := 2*X+4
  outputsFun p := by
    change TM2OutputsInTime (machine E) (List.map id (encodeInput p))
      (some (List.map id (result E p.1 p.2))) ((2*X+4 : Polynomial ℕ).eval (encodeInput p).length)
    rw (config := { transparency := .default }) [List.map_id, List.map_id]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    exact outputs E p.1 p.2

end GraphIsoResearch.LiftIndexedEmitMachine
