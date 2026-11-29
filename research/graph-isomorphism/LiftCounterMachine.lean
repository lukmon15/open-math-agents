import MachineComposition
import StreamTransferMachine
import Mathlib.Data.Num.Lemmas

/-! A binary-to-unary TM2 with a clock linear in the decoded integer.
The clock is output-sensitive, rather than polynomial in the header length alone. -/

namespace GraphIsoResearch.LiftCounterMachine

open Turing Turing.TM2 Turing.MachineStacks
open Computability

def bit (b : Bool) : ℕ := if b then 1 else 0

/-- Evaluate a most-significant-bit-first word starting with a unary counter. -/
def value : List Bool → ℕ → ℕ
  | [], a => a
  | b :: bs, a => value bs (2 * a + bit b)

private theorem value_append (xs ys : List Bool) (a : ℕ) :
    value (xs ++ ys) a = value ys (value xs a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons b bs ih => exact ih (2 * a + bit b)

private theorem value_pos (p : PosNum) : value (encodePosNum p).reverse 0 = (p : ℕ) := by
  induction p with
  | one => rfl
  | bit0 p ih =>
    rw [encodePosNum, List.reverse_cons, value_append, ih, PosNum.cast_bit0]
    change 2 * (p : ℕ) + 0 = (p : ℕ) + p
    omega
  | bit1 p ih =>
    rw [encodePosNum, List.reverse_cons, value_append, ih, PosNum.cast_bit1]
    change 2 * (p : ℕ) + 1 = (p : ℕ) + p + 1
    omega

theorem value_encodeNat (n : ℕ) : value (encodeNat n).reverse 0 = n := by
  rw [← Num.to_of_nat n]
  unfold encodeNat
  conv_lhs => rw [Num.of_to_nat]
  cases (n : Num) with
  | zero => rfl
  | pos p => exact value_pos p

private theorem length_pos (p : PosNum) : (encodePosNum p).length ≤ (p : ℕ) := by
  induction p with
  | one => decide
  | bit0 p ih =>
    rw [encodePosNum, List.length_cons, PosNum.cast_bit0]
    have hp := PosNum.to_nat_pos p
    omega
  | bit1 p ih =>
    rw [encodePosNum, List.length_cons, PosNum.cast_bit1]
    omega

theorem length_encodeNat_le (n : ℕ) : (encodeNat n).length ≤ n := by
  rw [← Num.to_of_nat n]
  unfold encodeNat
  conv_lhs => rw [Num.of_to_nat]
  cases (n : Num) with
  | zero => decide
  | pos p => exact length_pos p

private def alphabet : Option Bool → Type
  | none => Bool
  | some _ => Unit

private abbrev Stmt' := Stmt alphabet (Option Bool) (Bool × Bool)

private def read : Stmt' :=
  .pop none (fun _ b => (b.getD false, b.isNone))
    (.branch Prod.snd (.load (fun _ => (false, false)) .halt) (.goto (fun _ => some false)))

private def double : Stmt' :=
  .pop (some false) (fun r x => (r.1, x.isNone))
    (.branch Prod.snd
      (.branch Prod.fst
        (.push (some true) (fun _ => ()) (.load (fun _ => (false, false)) (.goto (fun _ => some true))))
        (.load (fun _ => (false, false)) (.goto (fun _ => some true))))
      (.push (some true) (fun _ => ())
        (.push (some true) (fun _ => ()) (.goto (fun _ => some false)))))

private def copy : Stmt' :=
  .pop (some true) (fun _ x => (false, x.isNone))
    (.branch Prod.snd (.load (fun _ => (false, false)) (.goto (fun _ => none)))
      (.push (some false) (fun _ => ()) (.goto (fun _ => some true))))

/-- One binary input stack and two unary work stacks. -/
def msbMachine : FinTM2 where
  K := Option Bool
  k₀ := none
  k₁ := some false
  Γ := alphabet
  Λ := Option Bool
  main := none
  σ := Bool × Bool
  initialState := (false, false)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | none => read
    | some false => double
    | some true => copy

/-- A configuration with a saved input suffix and two unary counters. -/
def phase (pc : Option Bool) (savedBit : Bool) (xs : List Bool) (count scratch : ℕ) :
    msbMachine.Cfg where
  l := some pc
  var := (savedBit, false)
  stk
    | none => xs
    | some false => List.replicate count ()
    | some true => List.replicate scratch ()

private theorem cfg_eq {a b : msbMachine.Cfg} (hl : a.l = b.l) (hv : a.var = b.var)
    (hs : a.stk = b.stk) : a = b := by
  cases a
  cases b
  congr

private theorem read_cons (b : Bool) (rest : List Bool) (count : ℕ) :
    msbMachine.step (phase none false (b :: rest) count 0) =
      some (phase (some false) b rest count 0) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    rcases k with (_ | k)
    · rfl
    · cases k <;> rfl

private theorem read_nil (count : ℕ) :
    msbMachine.step (phase none false [] count 0) =
      some (haltList msbMachine (List.replicate count ())) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    rcases k with (_ | k)
    · rfl
    · cases k <;> rfl

private theorem double_cons (b : Bool) (rest : List Bool) (count scratch : ℕ) :
    msbMachine.step (phase (some false) b rest (count + 1) scratch) =
      some (phase (some false) b rest count (scratch + 2)) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    rcases k with (_ | k)
    · rfl
    · cases k <;> rfl

private theorem double_nil (b : Bool) (rest : List Bool) (scratch : ℕ) :
    msbMachine.step (phase (some false) b rest 0 scratch) =
      some (phase (some true) false rest 0 (scratch + bit b)) := by
  cases b <;> apply congrArg some <;> apply cfg_eq
  all_goals first | rfl | (funext k; cases k <;> first | rfl | (rename_i k; cases k <;> rfl))

private theorem copy_cons (rest : List Bool) (count scratch : ℕ) :
    msbMachine.step (phase (some true) false rest count (scratch + 1)) =
      some (phase (some true) false rest (count + 1) scratch) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    rcases k with (_ | k)
    · rfl
    · cases k <;> rfl

private theorem copy_nil (rest : List Bool) (count : ℕ) :
    msbMachine.step (phase (some true) false rest count 0) =
      some (phase none false rest count 0) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    rcases k with (_ | k)
    · rfl
    · cases k <;> rfl

private abbrev step := flip Option.bind msbMachine.step

/-- The doubling phase preserves the saved input suffix and accumulates twice
the original unary count, plus the saved bit, on the scratch stack. -/
theorem doubling (b : Bool) (rest : List Bool) (count scratch : ℕ) :
    step^[count + 1] (some (phase (some false) b rest count scratch)) =
      some (phase (some true) false rest 0 (scratch + 2 * count + bit b)) := by
  induction count generalizing scratch with
  | zero =>
    change msbMachine.step (phase (some false) b rest 0 scratch) = _
    simpa only [Nat.mul_zero, Nat.add_zero] using double_nil b rest scratch
  | succ count ih =>
    rw [Nat.add_succ, Function.iterate_succ_apply]
    change step^[count + 1] (msbMachine.step (phase (some false) b rest (count + 1) scratch)) = _
    rw [double_cons, ih]
    have h : (scratch + 2) + 2 * count + bit b = scratch + 2 * (count + 1) + bit b := by omega
    rw [h]

/-- Return the scratch markers to the counter, without touching the input. -/
theorem copying (rest : List Bool) (count scratch : ℕ) :
    step^[scratch + 1] (some (phase (some true) false rest count scratch)) =
      some (phase none false rest (count + scratch) 0) := by
  induction scratch generalizing count with
  | zero =>
    change msbMachine.step (phase (some true) false rest count 0) = _
    exact copy_nil rest count
  | succ scratch ih =>
    rw [Nat.add_succ, Function.iterate_succ_apply]
    change step^[scratch + 1] (msbMachine.step (phase (some true) false rest count (scratch + 1))) = _
    rw [copy_cons, ih]
    have h : count + 1 + scratch = count + (scratch + 1) := by omega
    rw [h]

/-- The exact clock for the most-significant-bit-first reader. -/
def clock : List Bool → ℕ → ℕ
  | [], _ => 1
  | b :: bs, a => clock bs (2 * a + bit b) + ((2 * a + bit b + 1) + ((a + 1) + 1))

theorem clock_bound (xs : List Bool) (a : ℕ) :
    clock xs a + 3 * a ≤ 3 * value xs a + 3 * xs.length + 1 := by
  induction xs generalizing a with
  | nil => simp [clock, value, Nat.add_comm]
  | cons b bs ih =>
    have h := ih (2 * a + bit b)
    simp only [clock, value, List.length_cons]
    omega

theorem msbRun (xs : List Bool) (a : ℕ) :
    step^[clock xs a] (some (phase none false xs a 0)) =
      some (haltList msbMachine (List.replicate (value xs a) ())) := by
  induction xs generalizing a with
  | nil => exact read_nil a
  | cons b bs ih =>
    rw [clock, value]
    rw (config := { transparency := .default })
      [Function.iterate_add_apply step (clock bs (2 * a + bit b)) _,
       Function.iterate_add_apply step (2 * a + bit b + 1) ((a + 1) + 1),
       Function.iterate_add_apply step (a + 1) 1]
    change step^[clock bs (2 * a + bit b)] (step^[2 * a + bit b + 1]
      (step^[a + 1] (msbMachine.step (phase none false (b :: bs) a 0)))) = _
    rw [read_cons, doubling, Nat.zero_add, copying, Nat.zero_add, ih]

private theorem phase_init (xs : List Bool) : phase none false xs 0 0 = initList msbMachine xs := by
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    rcases k with (_ | k)
    · rfl
    · cases k <;> rfl

def msbOutputs (xs : List Bool) :
    TM2OutputsInTime msbMachine xs (some (List.replicate (value xs 0) ())) (clock xs 0) where
  steps := clock xs 0
  evals_in_steps := by
    rw [← phase_init]
    exact msbRun xs 0
  steps_le_m := le_rfl

private abbrev reverseMachine := StreamTransferMachine.machine Bool

private def bridge : reverseMachine.Γ reverseMachine.k₁ ≃ msbMachine.Γ msbMachine.k₀ :=
  Equiv.refl Bool

/-- First reverse the canonical little-endian header, then count it in unary. -/
noncomputable def machine : FinTM2 := MachineComposition.machine reverseMachine msbMachine bridge

noncomputable def inputAlphabet : machine.Γ machine.k₀ ≃ Bool :=
  (leftAlphabet reverseMachine msbMachine reverseMachine.k₀).symm

noncomputable def outputAlphabet : machine.Γ machine.k₁ ≃ Unit :=
  (rightAlphabet reverseMachine msbMachine bridge msbMachine.k₁).symm

/-- The complete binary-to-unary run has an output-sensitive bound of
seven times the decoded value plus two. -/
noncomputable def outputs (n : ℕ) :
    TM2OutputsInTime machine ((encodeNat n).map inputAlphabet.invFun)
      (some ((List.replicate n ()).map outputAlphabet.invFun)) (7 * n + 2) := by
  have readRun : TM2OutputsInTime msbMachine ((encodeNat n).reverse.map bridge)
      (some (List.replicate n ())) (clock (encodeNat n).reverse 0) := by
    change TM2OutputsInTime msbMachine ((encodeNat n).reverse.map id)
      (some (List.replicate n ())) (clock (encodeNat n).reverse 0)
    rw (config := { transparency := .default }) [List.map_id]
    simpa only [value_encodeNat] using msbOutputs (encodeNat n).reverse
  have run := MachineComposition.outputs reverseMachine msbMachine bridge
    (StreamTransferMachine.outputs Bool (encodeNat n)) readRun
  have bound := clock_bound (encodeNat n).reverse 0
  simp only [value_encodeNat, List.length_reverse, Nat.mul_zero, Nat.add_zero] at bound
  have lengthBound := length_encodeNat_le n
  refine ⟨run.toEvalsTo, run.steps_le_m.trans ?_⟩
  omega

end GraphIsoResearch.LiftCounterMachine
