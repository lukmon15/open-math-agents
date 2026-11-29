import StreamTransferMachine
import MachineComposition
import Mathlib.Tactic

/-! A linear-time TM2 expands a stream of signs into one lifted-graph row. -/
namespace GraphIsoResearch.LiftRowMachine
open Turing Turing.TM2 Polynomial

/-- `none` marks a diagonal cell; the Boolean phase is the source layer. -/
def bits (phase : Bool) : Option Bool → List Bool
  | none => [false, false]
  | some s => if phase then [s, !s] else [!s, s]

def expand (phase : Bool) (xs : List (Option Bool)) : List Bool :=
  xs.flatMap (bits phase)

def first (phase : Bool) (x : Option Bool) : Bool :=
  match x with
  | none => false
  | some s => if phase then s else !s

def second (phase : Bool) (x : Option Bool) : Bool :=
  match x with
  | none => false
  | some s => if phase then !s else s

lemma bits_eq (phase : Bool) (x : Option Bool) : bits phase x = [first phase x, second phase x] := by
  cases phase <;> cases x <;> rfl

private def stmt (phase : Bool) :
    Stmt (fun k : Bool => if k then Bool else Option Bool) Unit (Option (Option Bool)) :=
  .pop false (fun _ x => x)
    (.branch Option.isNone .halt
      (.push true (fun r => first phase (r.getD none))
        (.push true (fun r => second phase (r.getD none)) (.goto (fun _ => ())))))

def machine (phase : Bool) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := fun k => if k then Bool else Option Bool
  Λ := Unit
  main := ()
  σ := Option (Option Bool)
  initialState := none
  Γk₀Fin := by
    dsimp
    infer_instance
  m := fun _ => stmt phase

def scanning (phase : Bool) (input : List (Option Bool)) (output : List Bool)
    (reg : Option (Option Bool)) : (machine phase).Cfg where
  l := some ()
  var := reg
  stk | false => input | true => output

private theorem cfg_eq {phase : Bool} {a b : (machine phase).Cfg}
    (hl : a.l = b.l) (hv : a.var = b.var) (hs : a.stk = b.stk) : a = b := by
  cases a; cases b; congr

private theorem scanning_init (phase : Bool) (xs : List (Option Bool)) :
    scanning phase xs [] none = initList (machine phase) xs := by
  apply cfg_eq <;> try rfl
  funext k; cases k <;> rfl

private theorem step_nil (phase : Bool) (acc : List Bool) (reg : Option (Option Bool)) :
    (machine phase).step (scanning phase [] acc reg) = some (haltList (machine phase) acc) := by
  apply congrArg some
  apply cfg_eq <;> try rfl
  funext k; cases k <;> rfl

private theorem step_cons (phase : Bool) (x : Option Bool) (xs : List (Option Bool))
    (acc : List Bool) (reg : Option (Option Bool)) :
    (machine phase).step (scanning phase (x :: xs) acc reg) =
      some (scanning phase xs (second phase x :: first phase x :: acc) (some x)) := by
  apply congrArg some
  apply cfg_eq <;> try rfl
  funext k; cases k <;> rfl

theorem run (phase : Bool) (xs : List (Option Bool)) (acc : List Bool)
    (reg : Option (Option Bool)) :
    (flip Option.bind (machine phase).step)^[xs.length + 1] (some (scanning phase xs acc reg)) =
      some (haltList (machine phase) ((expand phase xs).reverse ++ acc)) := by
  induction xs generalizing acc reg with
  | nil =>
    change (machine phase).step (scanning phase [] acc reg) = _
    simpa [expand] using step_nil phase acc reg
  | cons x xs ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change (flip Option.bind (machine phase).step)^[xs.length + 1]
      ((machine phase).step (scanning phase (x::xs) acc reg)) = _
    rw [step_cons, ih]
    simp [expand, bits_eq, List.append_assoc]

def outputs (phase : Bool) (xs : List (Option Bool)) :
    TM2OutputsInTime (machine phase) xs (some (expand phase xs).reverse) (xs.length + 1) where
  steps := xs.length + 1
  evals_in_steps := by
    rw [← scanning_init]
    change (flip Option.bind (machine phase).step)^[xs.length + 1]
      (some (scanning phase xs [] none)) = some (haltList (machine phase) (expand phase xs).reverse)
    simpa only [List.append_nil] using run phase xs [] none
  steps_le_m := le_rfl

noncomputable def bufferCompute (phase : Bool) :
    TM2ComputableInPolyTime (id : List (Option Bool) → List (Option Bool)) id
      (fun xs => (expand phase xs).reverse) where
  tm := machine phase
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := X + 1
  outputsFun xs := by
    change TM2OutputsInTime (machine phase) (xs.map id) (some ((expand phase xs).reverse.map id)) _
    rw (config := { transparency := .default }) [List.map_id, List.map_id]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    exact outputs phase xs

/-- A finite TM2 computes the forward row by composing the buffer machine and reversal. -/
noncomputable def compute (phase : Bool) :
    TM2ComputableInPolyTime (id : List (Option Bool) → List (Option Bool)) id (expand phase) := by
  let h := GraphIsoResearch.MachineComposition.compose (bufferCompute phase)
    (GraphIsoResearch.StreamTransferMachine.compute Bool)
  refine { h with outputsFun := ?_ }
  intro xs
  simpa only [Function.comp_def, List.reverse_reverse] using h.outputsFun xs

theorem expand_length (phase : Bool) (xs : List (Option Bool)) :
    (expand phase xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [expand, List.flatMap_cons, List.length_append, bits_eq, List.length_cons,
      List.length_nil] at *
    omega

theorem compute_time_le (phase : Bool) (n : ℕ) :
    (compute phase).time.eval n ≤ 4*n+4 := by
  change (((X + 1).comp (X + (X + 1) * Polynomial.C
    (GraphIsoResearch.MachineGrowth.stepBound (machine phase))) + (X + 1)) : Polynomial ℕ).eval n ≤ 4*n+4
  have h : GraphIsoResearch.MachineGrowth.stepBound (machine phase) = 2 := by
    simp [GraphIsoResearch.MachineGrowth.stepBound, machine, stmt,
      GraphIsoResearch.MachineGrowth.pushes]
    change (Finset.univ : Finset Unit).sup (fun _ => 2) = 2
    decide
  simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_one, h]
  omega

end GraphIsoResearch.LiftRowMachine
