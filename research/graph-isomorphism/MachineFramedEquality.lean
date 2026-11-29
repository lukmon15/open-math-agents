import Encoding
import MachineStacks
import Mathlib.Tactic

namespace GraphIsoResearch.MachineFramedEquality
open Turing Turing.TM2 Turing.MachineStacks Polynomial
open OMA.S_wpc_graph_isomorphism_in_p (delimit delimit_length)

abbrev Stack := Fin 4
abbrev Label := Fin 3
abbrev Reg := Option Bool × Option Bool × Bool
private abbrev Code := Stmt (fun _ : Stack => Bool) Label Reg
private def initReg : Reg := (none,none,true)
private def fstPop (r : Reg) (b : Option Bool) : Reg := (b,r.2.1,r.2.2)
private def sndPop (r : Reg) (b : Option Bool) : Reg := (r.1,b,r.2.2)
private def jump (l : Label) : Code := .load (fun r => (none,none,r.2.2)) (.goto (fun _ => l))
private def program (l : Label) : Code :=
  if l = 0 then
    .pop 0 fstPop (.branch (fun r => r.1.getD false)
      (.pop 0 fstPop (.push 1 (fun r => r.1.getD false) (jump 0))) (jump 1))
  else if l = 1 then
    .pop 1 fstPop (.branch (fun r => r.1.isNone) (jump 2)
      (.push 2 (fun r => r.1.getD false) (jump 1)))
  else
    .pop 0 fstPop (.pop 2 sndPop
      (.branch (fun r => r.1.isNone && r.2.1.isNone)
        (.push 3 (fun r => r.2.2) (.load (fun _ => initReg) .halt))
        (.load (fun r => (none,none,r.2.2 && decide (r.1 = r.2.1))) (jump 2))))

def machine : FinTM2 where
  K := Stack
  k₀ := 0
  k₁ := 3
  Γ := fun _ => Bool
  Λ := Label
  main := 0
  σ := Reg
  initialState := initReg
  m := program

def state (l : Label) (input rev cmp : List Bool) (flag : Bool) : machine.Cfg where
  l := some l
  var := (none,none,flag)
  stk := ![input,rev,cmp,[]]

private theorem cfg_eq {a b : machine.Cfg} (hl : a.l = b.l) (hv : a.var = b.var)
    (hs : a.stk = b.stk) : a = b := by
  cases a; cases b; congr

private theorem state_init (xs : List Bool) : state 0 xs [] [] true = initList machine xs := by
  apply cfg_eq <;> try rfl
  funext k; change Fin 4 at k; fin_cases k <;> rfl

private theorem step_parse (b : Bool) (input rev : List Bool) (flag : Bool) :
    machine.step (state 0 (true :: b :: input) rev [] flag) =
      some (state 0 input (b :: rev) [] flag) := by
  apply congrArg some; apply cfg_eq <;> try rfl
  funext k; change Fin 4 at k; fin_cases k <;> rfl

private theorem step_parse_end (input rev : List Bool) (flag : Bool) :
    machine.step (state 0 (false :: input) rev [] flag) =
      some (state 1 input rev [] flag) := by
  apply congrArg some; apply cfg_eq <;> try rfl
  funext k; change Fin 4 at k; fin_cases k <;> rfl

private theorem step_reverse (b : Bool) (input rev cmp : List Bool) (flag : Bool) :
    machine.step (state 1 input (b::rev) cmp flag) = some (state 1 input rev (b::cmp) flag) := by
  apply congrArg some; apply cfg_eq <;> try rfl
  funext k; change Fin 4 at k; fin_cases k <;> rfl

private theorem step_reverse_end (input cmp : List Bool) (flag : Bool) :
    machine.step (state 1 input [] cmp flag) = some (state 2 input [] cmp flag) := by
  apply congrArg some; apply cfg_eq <;> try rfl
  funext k; change Fin 4 at k; fin_cases k <;> rfl

private theorem step_compare (a b : Bool) (as bs : List Bool) (flag : Bool) :
    machine.step (state 2 (a::as) [] (b::bs) flag) =
      some (state 2 as [] bs (flag && decide (a = b))) := by
  cases a <;> cases b <;> cases flag <;>
    (apply congrArg some; apply cfg_eq <;> first | rfl | (funext k; change Fin 4 at k; fin_cases k <;> rfl))

private theorem step_left (a : Bool) (as : List Bool) (flag : Bool) :
    machine.step (state 2 (a::as) [] [] flag) = some (state 2 as [] [] false) := by
  cases a <;> cases flag <;> (apply congrArg some; apply cfg_eq <;> first | rfl | (funext k; change Fin 4 at k; fin_cases k <;> rfl))

private theorem step_right (b : Bool) (bs : List Bool) (flag : Bool) :
    machine.step (state 2 [] [] (b::bs) flag) = some (state 2 [] [] bs false) := by
  cases b <;> cases flag <;> (apply congrArg some; apply cfg_eq <;> first | rfl | (funext k; change Fin 4 at k; fin_cases k <;> rfl))

private theorem step_done (flag : Bool) :
    machine.step (state 2 [] [] [] flag) = some (haltList machine [flag]) := by
  apply congrArg some; apply cfg_eq <;> try rfl
  funext k; change Fin 4 at k; fin_cases k <;> rfl

theorem run_parse (xs ys rev : List Bool) (flag : Bool) :
    (flip Option.bind machine.step)^[xs.length+1] (some (state 0 (delimit xs ++ ys) rev [] flag)) =
      some (state 1 ys (xs.reverse ++ rev) [] flag) := by
  induction xs generalizing rev with
  | nil => exact step_parse_end ys rev flag
  | cons b xs ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change (flip Option.bind machine.step)^[xs.length+1]
      (machine.step (state 0 (true::b::(delimit xs ++ ys)) rev [] flag)) = _
    rw [step_parse, ih]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

theorem run_reverse (xs ys cmp : List Bool) (flag : Bool) :
    (flip Option.bind machine.step)^[xs.length+1] (some (state 1 ys xs cmp flag)) =
      some (state 2 ys [] (xs.reverse ++ cmp) flag) := by
  induction xs generalizing cmp with
  | nil => exact step_reverse_end ys cmp flag
  | cons b xs ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change (flip Option.bind machine.step)^[xs.length+1]
      (machine.step (state 1 ys (b::xs) cmp flag)) = _
    rw [step_reverse, ih]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

theorem run_compare (xs ys : List Bool) (flag : Bool) :
    (flip Option.bind machine.step)^[max xs.length ys.length+1] (some (state 2 xs [] ys flag)) =
      some (haltList machine [flag && decide (xs = ys)]) := by
  induction xs generalizing ys flag with
  | nil =>
    induction ys generalizing flag with
    | nil =>
      change machine.step (state 2 [] [] [] flag) = some (haltList machine [flag && decide ([] = [])])
      simpa using step_done flag
    | cons b ys ih =>
      simp only [List.length_nil, List.length_cons, Nat.zero_max]
      rw [Nat.add_succ, Function.iterate_succ_apply]
      change (flip Option.bind machine.step)^[ys.length+1] (machine.step (state 2 [] [] (b::ys) flag)) = _
      rw [step_right]
      have h := ih false
      simp only [List.length_nil, Nat.zero_max] at h
      rw [h]
      simp
  | cons a xs ih =>
    cases ys with
    | nil =>
      simp only [List.length_nil, List.length_cons, Nat.max_zero]
      rw [Nat.add_succ, Function.iterate_succ_apply]
      change (flip Option.bind machine.step)^[xs.length+1] (machine.step (state 2 (a::xs) [] [] flag)) = _
      rw [step_left]
      have h := ih [] false
      simp only [List.length_nil, Nat.max_zero] at h
      rw [h]
      simp
    | cons b ys =>
      simp only [List.length_cons, Nat.succ_max_succ, Nat.add_succ]
      rw [Function.iterate_succ_apply]
      change (flip Option.bind machine.step)^[max xs.length ys.length+1]
        (machine.step (state 2 (a::xs) [] (b::ys) flag)) = _
      rw [step_compare, ih]
      cases a <;> cases b <;> simp

def outputs (xs ys : List Bool) :
    TM2OutputsInTime machine (delimit xs ++ ys) (some [decide (xs = ys)])
      (2*xs.length + max xs.length ys.length + 3) where
  steps := 2*xs.length + max xs.length ys.length + 3
  evals_in_steps := by
    rw [← state_init]
    have h₁ := run_parse xs ys [] true
    simp only [List.append_nil] at h₁
    have h₂ := run_reverse xs.reverse ys [] true
    simp only [List.reverse_reverse, List.length_reverse, List.append_nil] at h₂
    have h₃ : (flip Option.bind machine.step)^[max ys.length xs.length+1]
      (some (state 2 ys [] xs true)) = some (haltList machine [decide (xs = ys)]) := by
      simpa only [Bool.true_and, eq_comm] using run_compare ys xs true
    have he : 2*xs.length + max xs.length ys.length + 3 =
        (max ys.length xs.length+1) + ((xs.length+1) + (xs.length+1)) := by omega
    change (flip Option.bind machine.step)^[2*xs.length + max xs.length ys.length + 3]
      (some (state 0 (delimit xs ++ ys) [] [] true)) = some (haltList machine [decide (xs = ys)])
    have h₁₂ : (flip Option.bind machine.step)^[(xs.length+1)+(xs.length+1)]
      (some (state 0 (delimit xs ++ ys) [] [] true)) = some (state 2 ys [] xs true) := by
      rw [Function.iterate_add_apply, h₁, h₂]
    rw [he, Function.iterate_add_apply, h₁₂, h₃]
  steps_le_m := le_rfl

noncomputable def compute :
    TM2ComputableInPolyTime (fun p : List Bool × List Bool => delimit p.1 ++ p.2)
      (id : List Bool → List Bool) (fun p => [decide (p.1 = p.2)]) where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 2 * X + 3
  outputsFun p := by
    change TM2OutputsInTime machine ((delimit p.1 ++ p.2).map id)
      (some ([decide (p.1 = p.2)].map id)) _
    rw (config := { transparency := .default }) [List.map_id, List.map_id]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      List.length_append, delimit_length]
    exact ⟨(outputs p.1 p.2).toEvalsTo, (outputs p.1 p.2).steps_le_m.trans (by omega)⟩

end GraphIsoResearch.MachineFramedEquality
