import LiftMatrixDriver
import LiftTableEval
import Mathlib.Tactic

/-! A descending-row finite stack controller for generating marked schedules. -/
namespace GraphIsoResearch.LiftTableGen
open Turing Turing.TM2
open LiftVertexMachine LiftPlanMachine LiftCellMachine LiftCellSchedule

abbrev Token := Option Instruction
abbrev Stack := Fin 4
abbrev Label := Fin 7
abbrev Register := Option VertexType × Option VertexType

def alphabet (k : Stack) : Type := if k = 3 then Token else VertexType
private abbrev Code := Stmt alphabet Label Register
private def value (r : Register) : VertexType := r.2.getD .padding
private def owner (r : Register) : VertexType := r.1.getD .padding
private def readSecond : Register → Option VertexType → Register := fun r x => (r.1,x)
private def jump (l : Label) : Code := .goto (fun _ => l)
private def ord (r : Register) : Token := some (ordinary (letter (owner r) (value r)))
private def diag (r : Register) : Token := some (.diagonal (decide (owner r = .original)))

/-- 0 initialize, 1 next row, 2 left-to-work, 3 work-to-left,
    4 right-to-work, 5 work-to-right, 6 final drain. -/
private def program (l : Label) : Code :=
  if l = 0 then
    .pop 0 readSecond (.branch (fun r => r.2.isNone) (jump 1)
      (.push 1 value (jump 0)))
  else if l = 1 then
    .pop 1 (fun _ x => (x,none)) (.branch (fun r => r.1.isNone) (jump 6)
      (.push 3 (fun _ => none) (jump 2)))
  else if l = 2 then
    .pop 1 readSecond (.branch (fun r => r.2.isNone) (jump 3)
      (.push 2 value (jump 2)))
  else if l = 3 then
    .pop 2 readSecond (.branch (fun r => r.2.isNone) (.push 3 diag (jump 4))
      (.push 1 value (.push 3 ord (jump 3))))
  else if l = 4 then
    .pop 0 readSecond (.branch (fun r => r.2.isNone) (jump 5)
      (.push 2 value (.push 3 ord (jump 4))))
  else if l = 5 then
    .pop 2 readSecond (.branch (fun r => r.2.isNone) (.push 0 owner (jump 1))
      (.push 0 value (jump 5)))
  else
    .pop 0 (fun _ x => (none,x)) (.branch (fun r => r.2.isNone) .halt (jump 6))

def machine : FinTM2 where
  K := Stack
  k₀ := 0
  k₁ := 3
  Γ := alphabet
  Λ := Label
  main := 0
  σ := Register
  initialState := (none,none)
  Γk₀Fin := by dsimp [alphabet]; infer_instance
  m := program

def cfg (l : Label) (right left temp : List VertexType) (out : List Token) (r : Register) : machine.Cfg where
  l := some l
  var := r
  stk := Fin.cases right (Fin.cases left (Fin.cases temp (Fin.cases out (fun i => Fin.elim0 i))))

private theorem cfg_eq {a b : machine.Cfg} (hl : a.l = b.l) (hv : a.var = b.var)
    (hs : a.stk = b.stk) : a = b := by cases a; cases b; congr

private theorem step0_cons (x : VertexType) (xs left temp : List VertexType) (out : List Token) (r : Register) :
    machine.step (cfg 0 (x::xs) left temp out r) =
      some (cfg 0 xs (x::left) temp out (r.1,some x)) := by
  apply congrArg some; apply cfg_eq <;> try rfl
  funext k; change Fin 4 at k; fin_cases k <;> rfl
private theorem step0_nil (left temp : List VertexType) (out : List Token) (r : Register) :
    machine.step (cfg 0 [] left temp out r) = some (cfg 1 [] left temp out (r.1,none)) := by
  apply congrArg some; apply cfg_eq <;> try rfl
  funext k; change Fin 4 at k; fin_cases k <;> rfl
private theorem step1_cons (x : VertexType) (left right temp : List VertexType) (out : List Token) (r : Register) :
    machine.step (cfg 1 right (x::left) temp out r) =
      some (cfg 2 right left temp (none::out) (some x,none)) := by
  apply congrArg some; apply cfg_eq <;> try rfl
  funext k; change Fin 4 at k; fin_cases k <;> rfl
private theorem step1_nil (right temp : List VertexType) (out : List Token) (r : Register) :
    machine.step (cfg 1 right [] temp out r) = some (cfg 6 right [] temp out (none,none)) := by
  apply congrArg some; apply cfg_eq <;> try rfl
  funext k; change Fin 4 at k; fin_cases k <;> rfl
private theorem step2_cons (x : VertexType) (left right temp : List VertexType) (out : List Token) (r : Register) :
    machine.step (cfg 2 right (x::left) temp out r) = some (cfg 2 right left (x::temp) out (r.1,some x)) := by
  apply congrArg some; apply cfg_eq <;> try rfl
  funext k; change Fin 4 at k; fin_cases k <;> rfl
private theorem step2_nil (right temp : List VertexType) (out : List Token) (r : Register) :
    machine.step (cfg 2 right [] temp out r) = some (cfg 3 right [] temp out (r.1,none)) := by
  apply congrArg some; apply cfg_eq <;> try rfl
  funext k; change Fin 4 at k; fin_cases k <;> rfl
private theorem step3_cons (x : VertexType) (left right temp : List VertexType) (out : List Token) (r : VertexType) (v : Option VertexType) :
    machine.step (cfg 3 right left (x::temp) out (some r,v)) =
      some (cfg 3 right (x::left) temp (some (ordinary (letter r x))::out) (some r,some x)) := by
  apply congrArg some; apply cfg_eq <;> try rfl
  funext k; change Fin 4 at k; fin_cases k <;> rfl
private theorem step3_nil (left right : List VertexType) (out : List Token) (r : VertexType) (v : Option VertexType) :
    machine.step (cfg 3 right left [] out (some r,v)) =
      some (cfg 4 right left [] (some (.diagonal (decide (r=.original)))::out) (some r,none)) := by
  apply congrArg some; apply cfg_eq <;> try rfl
  funext k; change Fin 4 at k; fin_cases k <;> rfl
private theorem step4_cons (x : VertexType) (xs left temp : List VertexType) (out : List Token) (r : VertexType) (v : Option VertexType) :
    machine.step (cfg 4 (x::xs) left temp out (some r,v)) =
      some (cfg 4 xs left (x::temp) (some (ordinary (letter r x))::out) (some r,some x)) := by
  apply congrArg some; apply cfg_eq <;> try rfl
  funext k; change Fin 4 at k; fin_cases k <;> rfl
private theorem step4_nil (left temp : List VertexType) (out : List Token) (r : VertexType) (v : Option VertexType) :
    machine.step (cfg 4 [] left temp out (some r,v)) = some (cfg 5 [] left temp out (some r,none)) := by
  apply congrArg some; apply cfg_eq <;> try rfl
  funext k; change Fin 4 at k; fin_cases k <;> rfl
private theorem step5_cons (x : VertexType) (right left temp : List VertexType) (out : List Token) (r : VertexType) (v : Option VertexType) :
    machine.step (cfg 5 right left (x::temp) out (some r,v)) =
      some (cfg 5 (x::right) left temp out (some r,some x)) := by
  apply congrArg some; apply cfg_eq <;> try rfl
  funext k; change Fin 4 at k; fin_cases k <;> rfl
private theorem step5_nil (right left : List VertexType) (out : List Token) (r : VertexType) (v : Option VertexType) :
    machine.step (cfg 5 right left [] out (some r,v)) = some (cfg 1 (r::right) left [] out (some r,none)) := by
  apply congrArg some; apply cfg_eq <;> try rfl
  funext k; change Fin 4 at k; fin_cases k <;> rfl
private theorem step6_cons (x : VertexType) (xs : List VertexType) (out : List Token) (r : Register) :
    machine.step (cfg 6 (x::xs) [] [] out r) = some (cfg 6 xs [] [] out (none,some x)) := by
  apply congrArg some; apply cfg_eq <;> try rfl
  funext k; change Fin 4 at k; fin_cases k <;> rfl
private theorem step6_nil (out : List Token) (r : Register) :
    machine.step (cfg 6 [] [] [] out r) = some (haltList machine out) := by
  apply congrArg some; apply cfg_eq <;> try rfl
  funext k; change Fin 4 at k; fin_cases k <;> rfl

private abbrev Step := flip Option.bind machine.step

def ordinaryTokens (r : VertexType) (xs : List VertexType) : List Token :=
  xs.map (fun x => some (ordinary (letter r x)))

theorem run0 (xs left temp : List VertexType) (out : List Token) (r : Register) :
    Step^[xs.length+1] (some (cfg 0 xs left temp out r)) =
      some (cfg 1 [] (xs.reverse ++ left) temp out (r.1,none)) := by
  induction xs generalizing left r with
  | nil =>
    change machine.step (cfg 0 [] left temp out r) = _
    exact step0_nil left temp out r
  | cons x xs ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change Step^[xs.length+1] (machine.step (cfg 0 (x::xs) left temp out r)) = _
    rw [step0_cons, ih]
    simp [List.reverse_cons, List.append_assoc]

theorem run2 (xs right temp : List VertexType) (out : List Token) (r : Register) :
    Step^[xs.length+1] (some (cfg 2 right xs temp out r)) =
      some (cfg 3 right [] (xs.reverse ++ temp) out (r.1,none)) := by
  induction xs generalizing temp r with
  | nil =>
    change machine.step (cfg 2 right [] temp out r) = _
    exact step2_nil right temp out r
  | cons x xs ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change Step^[xs.length+1] (machine.step (cfg 2 right (x::xs) temp out r)) = _
    rw [step2_cons, ih]
    simp [List.reverse_cons, List.append_assoc]

theorem run3 (xs right left : List VertexType) (out : List Token) (r : VertexType) (reg : Option VertexType) :
    Step^[xs.length+1] (some (cfg 3 right left xs out (some r,reg))) =
      some (cfg 4 right (xs.reverse ++ left) []
        (some (.diagonal (decide (r=.original))) :: (ordinaryTokens r xs).reverse ++ out) (some r,none)) := by
  induction xs generalizing left out reg with
  | nil =>
    change machine.step (cfg 3 right left [] out (some r,reg)) = _
    exact step3_nil left right out r reg
  | cons x xs ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change Step^[xs.length+1] (machine.step (cfg 3 right left (x::xs) out (some r,reg))) = _
    rw [step3_cons, ih]
    simp [ordinaryTokens, List.reverse_cons, List.append_assoc]

theorem run4 (xs left temp : List VertexType) (out : List Token) (r : VertexType) (reg : Option VertexType) :
    Step^[xs.length+1] (some (cfg 4 xs left temp out (some r,reg))) =
      some (cfg 5 [] left (xs.reverse ++ temp) ((ordinaryTokens r xs).reverse ++ out) (some r,none)) := by
  induction xs generalizing temp out reg with
  | nil =>
    change machine.step (cfg 4 [] left temp out (some r,reg)) = _
    exact step4_nil left temp out r reg
  | cons x xs ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change Step^[xs.length+1] (machine.step (cfg 4 (x::xs) left temp out (some r,reg))) = _
    rw [step4_cons, ih]
    simp [ordinaryTokens, List.reverse_cons, List.append_assoc]

theorem run5 (xs right left : List VertexType) (out : List Token) (r : VertexType) (reg : Option VertexType) :
    Step^[xs.length+1] (some (cfg 5 right left xs out (some r,reg))) =
      some (cfg 1 (r :: xs.reverse ++ right) left [] out (some r,none)) := by
  induction xs generalizing right reg with
  | nil =>
    change machine.step (cfg 5 right left [] out (some r,reg)) = _
    exact step5_nil right left out r reg
  | cons x xs ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change Step^[xs.length+1] (machine.step (cfg 5 right left (x::xs) out (some r,reg))) = _
    rw [step5_cons, ih]
    simp [List.reverse_cons, List.append_assoc]

theorem run6 (xs : List VertexType) (out : List Token) (r : Register) :
    Step^[xs.length+1] (some (cfg 6 xs [] [] out r)) = some (haltList machine out) := by
  induction xs generalizing r with
  | nil => exact step6_nil out r
  | cons x xs ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change Step^[xs.length+1] (machine.step (cfg 6 (x::xs) [] [] out r)) = _
    rw [step6_cons, ih]

/-- Encoded row, prepended in reverse-instruction order to an existing tape. -/
def rowTape (r : VertexType) (left right : List VertexType) : List Token :=
  (ordinaryTokens r right).reverse ++
    (some (.diagonal (decide (r = .original))) :: ordinaryTokens r left ++ [none])

theorem run_row (r : VertexType) (left right : List VertexType) (out : List Token) (reg : Register) :
    Step^[2*left.length+2*right.length+5]
      (some (cfg 1 right (r::left) [] out reg)) =
    some (cfg 1 (r::right) left [] (rowTape r left right ++ out) (some r,none)) := by
  have he : 2*left.length+2*right.length+5 =
      (right.length+1)+(right.length+1)+(left.length+1)+(left.length+1)+1 := by omega
  rw [he, Function.iterate_add_apply, Function.iterate_add_apply,
    Function.iterate_add_apply, Function.iterate_add_apply]
  change Step^[right.length+1] (Step^[right.length+1] (Step^[left.length+1]
    (Step^[left.length+1] (machine.step (cfg 1 right (r::left) [] out reg))))) = _
  rw [step1_cons, run2]
  simp only [List.append_nil]
  have h3 := run3 left.reverse right [] (none::out) r none
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at h3
  rw [h3, run4]
  simp only [List.append_nil]
  have h5 := run5 right.reverse [] left
    ((ordinaryTokens r right).reverse ++
      (some (.diagonal (decide (r = .original))) :: (ordinaryTokens r left.reverse).reverse ++ none::out)) r none
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at h5
  rw [h5]
  simp [rowTape, ordinaryTokens, List.map_reverse, List.reverse_reverse, List.append_assoc]

/-- Mathematical description of the descending-row generation. -/
def generate : List VertexType → List VertexType → List Token → List Token
  | [], _, out => out
  | r::left, right, out => generate left (r::right) (rowTape r left right ++ out)

def outerClock (left right : List VertexType) : ℕ :=
  left.length * (2*(left.length+right.length)+3) + (left.length+right.length)+2

/-- The outer loop traverses every row and drains the retained layout stack. -/
theorem run_outer (left right : List VertexType) (out : List Token) (reg : Register) :
    Step^[outerClock left right] (some (cfg 1 right left [] out reg)) =
      some (haltList machine (generate left right out)) := by
  induction left generalizing right out reg with
  | nil =>
    have he : outerClock [] right = (right.length+1)+1 := by simp [outerClock]
    rw [he, Function.iterate_succ_apply]
    change Step^[right.length+1] (machine.step (cfg 1 right [] [] out reg)) = _
    rw [step1_nil, run6]
    rfl
  | cons r left ih =>
    have he : outerClock (r::left) right =
        outerClock left (r::right) + (2*left.length+2*right.length+5) := by
      simp only [outerClock, List.length_cons]
      ring_nf
    rw [he, Function.iterate_add_apply, run_row, ih]
    rfl

private theorem self_none (r : VertexType) :
    (letter r r).isNone = decide (r=.original) := by cases r <;> rfl

private theorem schedule_split (r : VertexType) (pre suffix : List VertexType) :
    schedule pre.length ((pre ++ r::suffix).map (letter r)) =
      pre.map (fun v => ordinary (letter r v)) ++
        .diagonal (decide (r=.original)) :: suffix.map (fun v => ordinary (letter r v)) := by
  induction pre with
  | nil => simp [schedule, self_none]
  | cons x xs ih =>
    simp only [List.length_cons, List.cons_append, List.map_cons, schedule, List.cons.injEq, true_and]
    exact ih

/-- One generated tape row agrees with the evaluator's reversed row encoding. -/
theorem rowTape_eq_schedule (r : VertexType) (left right : List VertexType) :
    rowTape r left right =
      (schedule left.length ((left.reverse ++ r::right).map (letter r))).reverse.map some ++ [none] := by
  have hs := schedule_split r left.reverse right
  simp only [List.length_reverse] at hs
  rw [hs]
  simp [rowTape, ordinaryTokens, List.reverse_append, List.map_append, List.map_reverse,
    List.append_assoc, Function.comp_def]

/-- Chronological schedules represented by the descending-row loop. -/
def generatedRows : List VertexType → List VertexType → List (List Instruction)
  | [], _ => []
  | r::left, right => generatedRows left (r::right) ++
      [schedule left.length ((left.reverse ++ r::right).map (letter r))]

theorem generate_eq_encoded (left right : List VertexType) (out : List Token) :
    generate left right out = LiftTableEval.encodeSchedules (generatedRows left right) ++ out := by
  induction left generalizing right out with
  | nil => simp [generate, generatedRows, LiftTableEval.encodeSchedules]
  | cons r left ih =>
    rw [generate, ih, generatedRows, LiftTableEval.encodeSchedules]
    simp [rowTape_eq_schedule, LiftTableEval.encodeSchedules, List.flatMap_append, List.append_assoc]

/-- Each output schedule is indexed against the original layout word. -/
theorem generatedRows_eq_range (left right : List VertexType) :
    generatedRows left right = (List.range left.length).map (fun u =>
      let word := left.reverse ++ right
      schedule u (word.map (letter ((word[u]?).getD .padding)))) := by
  induction left generalizing right with
  | nil => simp [generatedRows]
  | cons r left ih =>
    rw [generatedRows, ih, List.length_cons, List.range_succ, List.map_append]
    simp only [List.reverse_cons, List.append_assoc]
    simp

/-- Canonical chronological schedules for every base row. -/
def schedules (word : List VertexType) : List (List Instruction) :=
  (List.range word.length).map (fun u => schedule u
    (word.map (letter ((word[u]?).getD .padding))))

theorem generatedRows_full (word : List VertexType) :
    generatedRows word.reverse [] = schedules word := by
  rw [generatedRows_eq_range]
  simp [schedules]

theorem schedules_vertices (n : ℕ) :
    schedules (vertices n) = (List.range (4*(n+1)+3)).map
      (fun u => schedule u (rowPlan n u)) := by
  unfold schedules
  rw [vertices_length]
  apply List.map_congr_left
  intro u hu
  have hu' : u < 4*(n+1)+3 := List.mem_range.mp hu
  rw [rowType_get n u hu']
  simp only [Option.getD_some]
  rw [word_plan]

private theorem initial_cfg (word : List VertexType) :
    cfg 0 word [] [] [] (none,none) = initList machine word := by
  apply cfg_eq <;> try rfl
  funext k; change Fin 4 at k; fin_cases k <;> rfl

/-- Complete actual-machine run, including initialization and cleanup. -/
theorem run_full (word : List VertexType) :
    Step^[2*word.length^2+5*word.length+3] (some (initList machine word)) =
      some (haltList machine (LiftTableEval.encodeSchedules (schedules word))) := by
  rw [← initial_cfg]
  have he : 2*word.length^2+5*word.length+3 =
      outerClock word.reverse [] + (word.length+1) := by
    simp only [outerClock, List.length_reverse, List.length_nil, Nat.add_zero]
    ring
  rw [he, Function.iterate_add_apply, run0]
  simp only [List.append_nil]
  rw [run_outer, generate_eq_encoded, generatedRows_full]
  simp only [List.append_nil]

def outputs (word : List VertexType) :
    TM2OutputsInTime machine word (some (LiftTableEval.encodeSchedules (schedules word)))
      (2*word.length^2+5*word.length+3) where
  steps := 2*word.length^2+5*word.length+3
  evals_in_steps := by exact run_full word
  steps_le_m := le_rfl

/-- The table generator is a finite TM2 with an explicit quadratic clock. -/
noncomputable def compute :
    TM2ComputableInPolyTime (id : List VertexType → List VertexType) id
      (fun word => LiftTableEval.encodeSchedules (schedules word)) where
  tm := machine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 2 * Polynomial.X^2 + Polynomial.C 5 * Polynomial.X + 3
  outputsFun word := by
    change TM2OutputsInTime machine (word.map id)
      (some ((LiftTableEval.encodeSchedules (schedules word)).map id)) _
    rw (config := { transparency := .default }) [List.map_id, List.map_id]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow, Polynomial.eval_ofNat]
    exact outputs word

end GraphIsoResearch.LiftTableGen
