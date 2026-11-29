import LiftFramedHeader
import Mathlib.Data.Fintype.Fin

namespace GraphIsoResearch.LiftGraphStart

open Turing Turing.TM2 OMA.S_wpc_graph_isomorphism_in_p

private abbrev Code := Stmt (fun _ : Fin 3 => Bool) (Fin 3) Bool
private def pushBit (b : Bool) (next : Code) : Code :=
  .push 2 (fun _ => true) (.push 2 (fun _ => b) next)

private def finish : Code := .push 2 (fun _ => false) (.load (fun _ => false) .halt)
private def resume (carry : Bool) : Code := .goto (fun _ => if carry then 1 else 2)

private def scanCode (carry : Bool) : Code :=
  .pop 0 (fun _ => (·.getD false))
    (.branch id
      (.pop 0 (fun _ => (·.getD false)) (.push 1 id
        (if carry then .branch id (pushBit false (resume true)) (pushBit true (resume false))
         else .push 2 (fun _ => true) (.push 2 id (resume false)))))
      (if carry then pushBit true finish else finish))

/-- The input, saved most-significant-first order, and reversed output use
three stacks. Reading the order also writes the revised self-delimited header. -/
def machine : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 2
  Γ := fun _ => Bool
  Λ := Fin 3
  main := 0
  σ := Bool
  initialState := false
  m label := match label.val with
    | 0 => pushBit false (pushBit true (pushBit true (resume true)))
    | 1 => scanCode true
    | _ => scanCode false

def cfg (label : Option (Fin 3)) (reg : Bool) (source digits output : List Bool) : machine.Cfg where
  l := label
  var := reg
  stk i := match i.val with
    | 0 => source
    | 1 => digits
    | _ => output

private theorem cfg_ext {a b : machine.Cfg} (hl : a.l = b.l) (hv : a.var = b.var)
    (hs : ∀ i, a.stk i = b.stk i) : a = b := by
  cases a; cases b
  congr
  exact funext hs

private def label (carry : Bool) : Fin 3 := if carry then 1 else 2
private theorem step_cons (carry b reg : Bool) (xs tail digits out : List Bool) :
    machine.step (cfg (some (label carry)) reg (delimit (b::xs) ++ tail) digits out) =
      some (cfg (some (label (carry && b))) b (delimit xs ++ tail) (b::digits)
        ((if carry then !b else b)::true::out)) := by
  cases carry <;> cases b <;> apply congrArg some <;>
    apply cfg_ext <;> try rfl
  all_goals intro i; change Fin 3 at i; fin_cases i <;> rfl

private theorem step_nil (carry reg : Bool) (tail digits out : List Bool) :
    machine.step (cfg (some (label carry)) reg (delimit [] ++ tail) digits out) =
      some (cfg none false tail digits (false::(if carry then true::true::out else out))) := by
  cases carry <;> apply congrArg some <;>
    apply cfg_ext <;> try rfl
  all_goals intro i; change Fin 3 at i; fin_cases i <;> rfl

private def addCarry (carry : Bool) (xs : List Bool) := if carry then LiftHeader.increment xs else xs

theorem scan (xs : List Bool) (carry reg : Bool) (tail digits out : List Bool) :
    (flip Option.bind machine.step)^[xs.length+1]
      (some (cfg (some (label carry)) reg (delimit xs ++ tail) digits out)) =
    some (cfg none false tail (xs.reverse ++ digits) ((delimit (addCarry carry xs)).reverse ++ out)) := by
  induction xs generalizing carry reg digits out with
  | nil =>
    cases carry <;> exact step_nil _ _ _ _ _
  | cons b xs ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    simp only [flip, Option.bind_some]
    rw [step_cons, ih]
    cases carry <;> cases b <;> simp [addCarry, LiftHeader.increment, delimit, List.append_assoc]

/-- One traversal of an official graph header saves its reversed input order,
builds the enlarged header on the output buffer, and exposes its matrix. -/
theorem run_graph (g : FiniteGraph) (tail digits out : List Bool) :
    (flip Option.bind machine.step)^[(Computability.encodeNat g.n).length+2]
      (some (cfg (some 0) false (encodeGraph g ++ tail) digits out)) =
    some (cfg none false (adjBits g ++ tail) ((Computability.encodeNat g.n).reverse ++ digits)
      ((delimit (Computability.encodeNat (8*g.n+14))).reverse ++ out)) := by
  let xs := Computability.encodeNat g.n
  have start : machine.step (cfg (some 0) false (encodeGraph g ++ tail) digits out) =
      some (cfg (some (label true)) false (delimit xs ++ (adjBits g ++ tail)) digits
        ([true,true,true,true,false,true] ++ out)) := by
    rw [encodeGraph, List.append_assoc]
    apply congrArg some
    apply cfg_ext <;> try rfl
    intro i; change Fin 3 at i; fin_cases i <;> rfl
  rw [show (Computability.encodeNat g.n).length+2 = (xs.length+1)+1 from rfl,
    Function.iterate_succ_apply]
  simp only [flip, Option.bind_some]
  rw [start, scan, ← LiftHeader.stream_header]
  simp [addCarry, xs, delimit, List.append_assoc]

end GraphIsoResearch.LiftGraphStart
