import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-! Unary vertex layout control for the signed complete lift. -/
namespace GraphIsoResearch.LiftVertexMachine
open Turing Turing.TM2 Polynomial

inductive VertexType
  | cone | original | padding
  deriving DecidableEq, Repr

def typeEquiv : Fin 3 ≃ VertexType where
  toFun i := if i = 0 then .cone else if i = 1 then .original else .padding
  invFun v := match v with | .cone => 0 | .original => 1 | .padding => 2
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro v; cases v <;> rfl

instance : Fintype VertexType := Fintype.ofEquiv (Fin 3) typeEquiv

def vertices (n : ℕ) : List VertexType :=
  [ .cone, .cone ] ++ List.replicate n .original ++ List.replicate (3*n+5) .padding

theorem vertices_length (n : ℕ) : (vertices n).length = 4*(n+1)+3 := by
  simp [vertices]
  omega

theorem vertices_cone (n u : ℕ) (hu : u < 2) : (vertices n)[u]? = some .cone := by
  interval_cases u <;> rfl

theorem vertices_original (n u : ℕ) (hlo : 2 ≤ u) (hhi : u < n+2) :
    (vertices n)[u]? = some .original := by
  obtain ⟨k, rfl⟩ : ∃ k, u = k + 2 := ⟨u-2, by omega⟩
  have hk : k < n := by omega
  simp only [vertices, List.cons_append, List.getElem?_cons_succ]
  rw [List.getElem?_append_left (by simpa using hk)]
  simpa using (List.getElem?_replicate_of_lt (a := VertexType.original) hk)

theorem vertices_padding (n u : ℕ) (hlo : n+2 ≤ u) (hhi : u < 4*(n+1)+3) :
    (vertices n)[u]? = some .padding := by
  obtain ⟨k, rfl⟩ : ∃ k, u = k + 2 := ⟨u-2, by omega⟩
  have hk : n ≤ k := by omega
  have hl : k - n < 3*n+5 := by omega
  simp only [vertices, List.cons_append, List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by simpa using hk)]
  simpa using (List.getElem?_replicate_of_lt (a := VertexType.padding) hl)

/-- Index 0 is input, 1 is the unary work stack, 2 is the output. -/
def Alphabet (k : Fin 3) : Type := if k = 2 then VertexType else Unit

private def pad (q : Stmt Alphabet Bool Bool) : Stmt Alphabet Bool Bool :=
  .push 2 (fun _ => .padding) q

private def writePadding : Stmt Alphabet Bool Bool :=
  .pop 0 (fun _ x => x.isSome)
    (.branch id
      (.push 1 (fun _ => ()) (pad (pad (pad (.goto (fun _ => false))))))
      (pad (pad (pad (pad (pad (.goto (fun _ => true))))))))

private def writeOriginal : Stmt Alphabet Bool Bool :=
  .pop 1 (fun _ x => x.isSome)
    (.branch id
      (.push 2 (fun _ => .original) (.goto (fun _ => true)))
      (.push 2 (fun _ => .cone) (.push 2 (fun _ => .cone) .halt)))

def machine : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 2
  Γ := Alphabet
  Λ := Bool
  main := false
  σ := Bool
  initialState := false
  Γk₀Fin := by dsimp [Alphabet]; infer_instance
  m := fun label => if label then writeOriginal else writePadding

def scan (phase : Bool) (input work : List Unit) (out : List VertexType) (reg : Bool) : machine.Cfg where
  l := some phase
  var := reg
  stk := Fin.cases input (Fin.cases work (Fin.cases out (fun i => Fin.elim0 i)))

private theorem cfg_eq {a b : machine.Cfg} (hl : a.l = b.l) (hv : a.var = b.var)
    (hs : a.stk = b.stk) : a = b := by cases a; cases b; congr

private theorem scan_init (xs : List Unit) : scan false xs [] [] false = initList machine xs := by
  apply cfg_eq <;> try rfl
  funext k; change Fin 3 at k; fin_cases k <;> rfl

private theorem step_pad_cons (x : Unit) (xs work : List Unit) (out : List VertexType) (r : Bool) :
    machine.step (scan false (x::xs) work out r) =
      some (scan false xs (()::work) (.padding::.padding::.padding::out) true) := by
  apply congrArg some
  apply cfg_eq <;> try rfl
  funext k; change Fin 3 at k; fin_cases k <;> rfl

private theorem step_pad_nil (work : List Unit) (out : List VertexType) (r : Bool) :
    machine.step (scan false [] work out r) =
      some (scan true [] work (List.replicate 5 .padding ++ out) false) := by
  apply congrArg some
  apply cfg_eq <;> try rfl
  funext k; change Fin 3 at k; fin_cases k <;> rfl

private theorem step_orig_cons (x : Unit) (work : List Unit) (out : List VertexType) (r : Bool) :
    machine.step (scan true [] (x::work) out r) =
      some (scan true [] work (.original::out) true) := by
  apply congrArg some
  apply cfg_eq <;> try rfl
  funext k; change Fin 3 at k; fin_cases k <;> rfl

private theorem step_orig_nil (out : List VertexType) (r : Bool) :
    machine.step (scan true [] [] out r) = some (haltList machine (.cone::.cone::out)) := by
  apply congrArg some
  apply cfg_eq <;> try rfl
  funext k; change Fin 3 at k; fin_cases k <;> rfl

theorem run_original (work : List Unit) (out : List VertexType) (reg : Bool) :
    (flip Option.bind machine.step)^[work.length+1] (some (scan true [] work out reg)) =
      some (haltList machine ([.cone,.cone] ++ List.replicate work.length .original ++ out)) := by
  induction work generalizing out reg with
  | nil =>
    change machine.step (scan true [] [] out reg) = some (haltList machine (.cone::.cone::out))
    exact step_orig_nil out reg
  | cons x xs ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change (flip Option.bind machine.step)^[xs.length+1]
      (machine.step (scan true [] (x::xs) out reg)) = _
    rw [step_orig_cons, ih]
    apply congrArg (fun l : List VertexType => some (haltList machine l))
    change ([.cone,.cone] ++ List.replicate xs.length .original ++ .original :: out : List VertexType) =
      ([.cone,.cone] ++ List.replicate (xs.length+1) .original ++ out : List VertexType)
    rw [List.replicate_succ']
    simp only [List.cons_append, List.nil_append]
    rw [List.append_assoc]
    rfl

theorem run_padding (xs work : List Unit) (out : List VertexType) (reg : Bool) :
    (flip Option.bind machine.step)^[2*xs.length+work.length+2]
        (some (scan false xs work out reg)) =
      some (haltList machine ([.cone,.cone] ++ List.replicate (xs.length+work.length) .original ++
        List.replicate (3*xs.length+5) .padding ++ out)) := by
  induction xs generalizing work out reg with
  | nil =>
    simp only [List.length_nil, Nat.zero_add, Nat.mul_zero] 
    have he : work.length + 2 = work.length+1+1 := by omega
    rw [he, Function.iterate_succ_apply]
    change (flip Option.bind machine.step)^[work.length+1]
      (machine.step (scan false [] work out reg)) = _
    rw [step_pad_nil, run_original]
    apply congrArg (fun l : List VertexType => some (haltList machine l))
    change ([.cone,.cone] ++ List.replicate work.length .original ++ (List.replicate 5 .padding ++ out) : List VertexType) =
      ([.cone,.cone] ++ List.replicate work.length .original ++ List.replicate 5 .padding ++ out : List VertexType)
    simp only [List.cons_append, List.nil_append]
    rw [List.append_assoc]
  | cons x xs ih =>
    have heq : 2*(x::xs).length+work.length+2 = 2*xs.length+(()::work).length+2+1 := by simp; omega
    rw [heq, Function.iterate_succ_apply]
    change (flip Option.bind machine.step)^[2*xs.length+(()::work).length+2]
      (machine.step (scan false (x::xs) work out reg)) = _
    rw [step_pad_cons, ih]
    simp only [List.length_cons]
    have heorig : xs.length + (work.length + 1) = (xs.length + work.length) + 1 := by omega
    have heorig2 : xs.length + 1 + work.length = (xs.length + work.length) + 1 := by omega
    have hepad : 3 * (xs.length + 1) + 5 = (3*xs.length+5)+3 := by omega
    rw [heorig, heorig2, hepad, List.replicate_succ', List.replicate_add]
    apply congrArg (fun l : List VertexType => some (haltList machine l))
    change ([.cone,.cone] ++ (List.replicate xs.length .original ++ List.replicate work.length .original ++
      [.original]) ++ List.replicate (3*xs.length+5) .padding ++ (.padding :: .padding :: .padding :: out) : List VertexType) =
      ([.cone,.cone] ++ (List.replicate xs.length .original ++ List.replicate work.length .original ++
      [.original]) ++ List.replicate (3*xs.length+5+3) .padding ++ out : List VertexType)
    simp only [List.cons_append, List.nil_append]
    simp [List.replicate_add, -List.replicate_append_replicate, List.append_assoc]

def outputs (xs : List Unit) :
    TM2OutputsInTime machine xs (some (vertices xs.length)) (2*xs.length+2) where
  steps := 2*xs.length+2
  evals_in_steps := by
    rw [← scan_init]
    change (flip Option.bind machine.step)^[2*xs.length+2] (some (scan false xs [] [] false)) = _
    change (flip Option.bind machine.step)^[2*xs.length+2] (some (scan false xs [] [] false)) =
      some (haltList machine (vertices xs.length))
    have hr := run_padding xs [] [] false
    simp only [List.length_nil, Nat.add_zero] at hr
    change (flip Option.bind machine.step)^[2*xs.length+2] (some (scan false xs [] [] false)) =
      some (haltList machine ([.cone,.cone] ++ List.replicate xs.length .original ++
        List.replicate (3*xs.length+5) .padding))
    change (flip Option.bind machine.step)^[2*xs.length+2] (some (scan false xs [] [] false)) =
      some (haltList machine (([.cone,.cone] ++ List.replicate xs.length .original ++
        List.replicate (3*xs.length+5) .padding ++ []) : List VertexType)) at hr
    rw [List.append_nil] at hr
    exact hr
  steps_le_m := le_rfl

noncomputable def compute :
    TM2ComputableInPolyTime (id : List Unit → List Unit) id (fun xs => vertices xs.length) where
  tm := machine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 2 * X + 2
  outputsFun xs := by
    change TM2OutputsInTime machine (xs.map id) (some ((vertices xs.length).map id)) _
    rw (config := {transparency := .default}) [List.map_id, List.map_id]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    exact outputs xs

end GraphIsoResearch.LiftVertexMachine
