import LiftVertexMachine
import LiftCellSchedule
import StreamTransferMachine
import MachineComposition
import Mathlib.Tactic

/-! A finite letter map constructs a source-row plan from vertex kinds. -/
namespace GraphIsoResearch.LiftPlanMachine
open Turing Turing.TM2 Polynomial
open LiftVertexMachine LiftCellSchedule

def letter : VertexType → VertexType → Option Bool
  | .padding, _ | _, .padding => some false
  | .original, .original => none
  | _, _ => some true

def rowType (n u : ℕ) : VertexType :=
  if u < 2 then .cone else if u < n+2 then .original else .padding

theorem word_plan (n u : ℕ) :
    (vertices n).map (letter (rowType n u)) = rowPlan n u := by
  by_cases hc : u < 2
  · have hn : n+2 = 2+n := by omega
    simp [vertices, rowType, rowPlan, hc, letter, hn, List.replicate_add]
  · by_cases ho : u < n+2
    · simp [vertices, rowType, rowPlan, hc, ho, letter]
    · have hn : 4*(n+1)+3 = 2+n+(3*n+5) := by omega
      simp [vertices, rowType, rowPlan, hc, ho, letter, hn, List.replicate_add]

theorem rowType_get (n u : ℕ) (hu : u < 4*(n+1)+3) :
    (vertices n)[u]? = some (rowType n u) := by
  unfold rowType
  split
  · exact vertices_cone n u (by omega)
  · split
    · exact vertices_original n u (by omega) (by omega)
    · exact vertices_padding n u (by omega) hu

private def stmt (row : VertexType) :
    Stmt (fun k : Bool => if k then Option Bool else VertexType) Unit (Option VertexType) :=
  .pop false (fun _ x => x)
    (.branch Option.isNone .halt
      (.push true (fun r => letter row (r.getD .cone)) (.goto (fun _ => ()))))

def machine (row : VertexType) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := fun k => if k then Option Bool else VertexType
  Λ := Unit
  main := ()
  σ := Option VertexType
  initialState := none
  Γk₀Fin := by dsimp; infer_instance
  m := fun _ => stmt row

def scanning (row : VertexType) (xs : List VertexType) (out : List (Option Bool))
    (reg : Option VertexType) : (machine row).Cfg where
  l := some ()
  var := reg
  stk | false => xs | true => out

private theorem cfg_eq {row : VertexType} {a b : (machine row).Cfg}
    (hl : a.l = b.l) (hv : a.var = b.var) (hs : a.stk = b.stk) : a = b := by
  cases a; cases b; congr

private theorem scan_init (row : VertexType) (xs : List VertexType) :
    scanning row xs [] none = initList (machine row) xs := by
  apply cfg_eq <;> try rfl
  funext k; cases k <;> rfl

private theorem step_nil (row : VertexType) (acc : List (Option Bool)) (reg : Option VertexType) :
    (machine row).step (scanning row [] acc reg) = some (haltList (machine row) acc) := by
  apply congrArg some
  apply cfg_eq <;> try rfl
  funext k; cases k <;> rfl

private theorem step_cons (row x : VertexType) (xs : List VertexType)
    (acc : List (Option Bool)) (reg : Option VertexType) :
    (machine row).step (scanning row (x::xs) acc reg) =
      some (scanning row xs (letter row x :: acc) (some x)) := by
  apply congrArg some
  apply cfg_eq <;> try rfl
  funext k; cases k <;> rfl

theorem run (row : VertexType) (xs : List VertexType) (acc : List (Option Bool))
    (reg : Option VertexType) :
    (flip Option.bind (machine row).step)^[xs.length+1] (some (scanning row xs acc reg)) =
      some (haltList (machine row) ((xs.map (letter row)).reverse ++ acc)) := by
  induction xs generalizing acc reg with
  | nil =>
    change (machine row).step (scanning row [] acc reg) = _
    simpa using step_nil row acc reg
  | cons x xs ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change (flip Option.bind (machine row).step)^[xs.length+1]
      ((machine row).step (scanning row (x::xs) acc reg)) = _
    rw [step_cons, ih]
    simp [List.reverse_cons, List.append_assoc]

def outputs (row : VertexType) (xs : List VertexType) :
    TM2OutputsInTime (machine row) xs (some (xs.map (letter row)).reverse) (xs.length+1) where
  steps := xs.length+1
  evals_in_steps := by
    rw [← scan_init]
    change (flip Option.bind (machine row).step)^[xs.length+1] (some (scanning row xs [] none)) =
      some (haltList (machine row) (xs.map (letter row)).reverse)
    simpa only [List.append_nil] using run row xs [] none
  steps_le_m := le_rfl

noncomputable def bufferCompute (row : VertexType) :
    TM2ComputableInPolyTime (id : List VertexType → List VertexType) id
      (fun xs => (xs.map (letter row)).reverse) where
  tm := machine row
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := X+1
  outputsFun xs := by
    change TM2OutputsInTime (machine row) (xs.map id) (some (((xs.map (letter row)).reverse).map id)) _
    rw (config := { transparency := .default }) [List.map_id, List.map_id]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    exact outputs row xs

noncomputable def compute (row : VertexType) :
    TM2ComputableInPolyTime (id : List VertexType → List VertexType) id
      (fun xs => xs.map (letter row)) := by
  let h := GraphIsoResearch.MachineComposition.compose (bufferCompute row)
    (GraphIsoResearch.StreamTransferMachine.compute (Option Bool))
  refine { h with outputsFun := ?_ }
  intro xs
  simpa only [Function.comp_def, List.reverse_reverse] using h.outputsFun xs

theorem compute_time_le (row : VertexType) (n : ℕ) :
    (compute row).time.eval n ≤ 3*n+3 := by
  change (((X+1).comp (X+(X+1)*Polynomial.C
    (GraphIsoResearch.MachineGrowth.stepBound (machine row)))+(X+1)) : Polynomial ℕ).eval n ≤ 3*n+3
  have h : GraphIsoResearch.MachineGrowth.stepBound (machine row) = 1 := by
    simp [GraphIsoResearch.MachineGrowth.stepBound, machine, stmt, GraphIsoResearch.MachineGrowth.pushes]
    change (Finset.univ : Finset Unit).sup (fun _ => 1) = 1
    decide
  simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_one, h]
  omega

end GraphIsoResearch.LiftPlanMachine
