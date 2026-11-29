import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-! A linear-time equality test for synchronously padded words. -/
namespace GraphIsoResearch.MachineCompare

open Turing Turing.TM2 StateTransition Polynomial

abbrev Cell := Option Bool × Option Bool

/-- Align the words from the left and retain the unmatched suffix. -/
def pad : List Bool → List Bool → List Cell
  | [], ys => ys.map fun y => (none, some y)
  | x :: xs, [] => (x :: xs).map fun x => (some x, none)
  | x :: xs, y :: ys => (some x, some y) :: pad xs ys

def encodePair (p : List Bool × List Bool) : List Cell :=
  pad p.1 p.2

theorem pad_length (xs ys : List Bool) :
    (pad xs ys).length = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [pad]
  | cons x xs ih =>
    cases ys with
    | nil => simp [pad]
    | cons y ys =>
      simp only [pad, List.length_cons, ih]
      omega

theorem encodePair_length (p : List Bool × List Bool) :
    (encodePair p).length = max p.1.length p.2.length :=
  pad_length p.1 p.2

def equalWords (p : List Bool × List Bool) : Bool :=
  decide (p.1 = p.2)

private def cellEqual (c : Cell) : Bool :=
  decide (c.1 = c.2)

private theorem pad_all (xs ys : List Bool) :
    (pad xs ys).all cellEqual = decide (xs = ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [pad, cellEqual]
  | cons x xs ih =>
    cases ys with
    | nil => simp [pad, cellEqual]
    | cons y ys => simp [pad, cellEqual, ih]

private def alphabet (k : Bool) : Type :=
  if k then Bool else Cell

private def run : Stmt alphabet Unit (Bool × Bool) :=
  .pop false (fun v symbol =>
    match symbol with
    | none => (v.1, true)
    | some cell => (v.1 && cellEqual cell, false))
    (.branch Prod.snd
      (.push true Prod.fst (.load (fun _ => (true, false)) .halt))
      (.goto (fun _ => ())))

def machine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := alphabet
  Λ := Unit
  main := ()
  σ := Bool × Bool
  initialState := (true, false)
  Γk₀Fin := inferInstanceAs (Fintype Cell)
  m := fun _ => run

private def scan (xs : List Cell) (ok : Bool) : machine.Cfg where
  l := some ()
  var := (ok, false)
  stk
    | false => xs
    | true => []

private theorem cfg_eq {a b : machine.Cfg} (hl : a.l = b.l) (hv : a.var = b.var)
    (hs : a.stk = b.stk) : a = b := by
  cases a
  cases b
  congr

private theorem scan_cons (a : Cell) (as : List Cell) (ok : Bool) :
    machine.step (scan (a :: as) ok) = some (scan as (ok && cellEqual a)) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    cases k <;> rfl

private theorem scan_nil (ok : Bool) :
    machine.step (scan [] ok) = some (haltList machine [ok]) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    cases k <;> rfl

private theorem scan_init (xs : List Cell) : scan xs true = initList machine xs := by
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    cases k <;> rfl

private theorem scan_run (xs : List Cell) (ok : Bool) :
    (flip bind machine.step)^[xs.length + 1] (some (scan xs ok)) =
      some (haltList machine [ok && xs.all cellEqual]) := by
  induction xs generalizing ok with
  | nil =>
    change machine.step (scan [] ok) = some (haltList machine [ok && true])
    rw [Bool.and_true, scan_nil]
  | cons a as ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change (flip bind machine.step)^[as.length + 1] (machine.step (scan (a :: as) ok)) = _
    rw [scan_cons, ih]
    simp [Bool.and_assoc]

/-- Exactly one step per input cell, followed by the output step. -/
def outputs (xs : List Cell) :
    TM2OutputsInTime machine xs (some [xs.all cellEqual]) (xs.length + 1) where
  steps := xs.length + 1
  evals_in_steps := by
    rw [← scan_init]
    simpa using scan_run xs true
  steps_le_m := le_rfl

/-- Equality of finite Boolean lists is polynomial-time under synchronous padding. -/
noncomputable def compute : TM2ComputableInPolyTime encodePair Computability.encodeBool equalWords where
  tm := machine
  inputAlphabet := Equiv.refl Cell
  outputAlphabet := Equiv.refl Bool
  time := X + 1
  outputsFun p := by
    change TM2OutputsInTime machine ((encodePair p).map id)
      (some [equalWords p]) ((X + 1 : Polynomial ℕ).eval (encodePair p).length)
    rw (config := { transparency := .default }) [List.map_id]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    simpa only [encodePair, equalWords, pad_all] using outputs (encodePair p)

theorem polytime :
    Nonempty (TM2ComputableInPolyTime encodePair Computability.encodeBool equalWords) :=
  ⟨compute⟩

end GraphIsoResearch.MachineCompare
