import TriangleClassification
import TriangleDecisionClock
import TriangleInputPort
import TriangleStructuralRead

namespace GraphIsoResearch.TriangleController

open Turing TM2 Polynomial TriangleCounterProgram
open TriangleStructuralRead (Stack Flags flags bank)

abbrev Reg := TriangleStructuralRead.Register Flags
abbrev Label (A : Type) := Bool ⊕ (A ⊕ (Bool × Finset Stack))
abbrev Body (A : Type) := A → Stmt (fun _ : Stack => Bool) (Label A) Reg
def input : Stack := .inr 0
def size : Stack := .inl .size
def parse : Label A := .inl false
def finish : Label A := .inl true
def internal : A ↪ Label A := Function.Embedding.inl.trans Function.Embedding.inr
def clean (b : Bool) (s : Finset Stack) : Label A := .inr (.inr (b,s))
def idle : Reg := (((fun _ => false,false),none),none)
private def get (x : Option Bool) : Reg := (idle.1,x)
private def bit (r : Reg) := r.2.getD false
private def empty (r : Reg) := r.2.isNone

noncomputable def control (body : Body A) (start : Label A) :
    Label A → Stmt (fun _ : Stack => Bool) (Label A) Reg
  | .inl false => TriangleInputPort.code input size parse start get bit idle
  | .inl true => .branch (fun r => !r.1.1.2)
      (.load (fun _ => idle) (.goto (fun _ => clean true Finset.univ)))
      (.load (fun _ => idle) (.goto (fun _ => clean false Finset.univ)))
  | .inr (.inl a) => body a
  | .inr (.inr (b,s)) => TriangleCleanup.code input (clean b) get empty idle b s

noncomputable def machine [Fintype A] (body : Body A) (start : Label A) : FinTM2 where
  K := Stack
  k₀ := input
  k₁ := input
  Γ := fun _ => Bool
  Λ := Label A
  main := parse
  σ := Reg
  initialState := idle
  m := control body start

open OMA.S_wpc_graph_isomorphism_in_p
open GraphIsoResearch.MachinePairTransfer (atLabel)

private theorem cfg_eq {a b : Cfg (fun _ : Stack => Bool) (Label A) Reg}
    (hl : a.l = b.l) (hv : a.var = b.var) (hs : a.stk = b.stk) : a = b := by
  cases a; cases b; congr

private theorem beginRun [Fintype A] (body : Body A) (start : Label A) (g : FiniteGraph) :
    (flip Option.bind (machine body start).step)^[g.n+1]
      (some (initList (machine body start) (TriangleInput.encoding g))) =
      some (atLabel start (flags (initial g.n),none) (bank (adjBits g) (initial g.n))) := by
  let base := fun _ : Stack => ([] : List Bool)
  have run := TriangleInputPort.run input size parse start get bit idle (control body start) rfl
    (by decide) (fun _ => rfl) base (adjBits g) g.n 0
  have init : TriangleInputPort.state idle parse (TriangleInputPort.bank input size base
      (TriangleInput.encoding g) 0) = initList (machine body start) (TriangleInput.encoding g) := by
    apply cfg_eq <;> try rfl
    funext j
    rcases j with c|d
    · cases c <;> rfl
    · fin_cases d <;> rfl
  have endBank : TriangleInputPort.bank input size base (adjBits g) (g.n+0) =
      bank (adjBits g) (initial g.n) := by
    funext j
    rcases j with c|d
    · cases c <;> simp [TriangleInputPort.bank,input,size,bank,initial,base,Function.update]
    · fin_cases d <;> rfl
  change (flip Option.bind (step (control body start)))^[g.n+1]
    (some (TriangleInputPort.state idle parse (TriangleInputPort.bank input size base
      (TriangleInput.encoding g) 0))) = _ at run
  rw (config := {transparency := .default}) [init,endBank] at run
  exact run

private theorem toClean [Fintype A] (body : Body A) (start : Label A) (s : State) (bits : List Bool) :
    (machine body start).step (atLabel finish (flags s,none) (bank bits s)) =
      some (TriangleInputPort.state idle (clean (!s.found) Finset.univ) (bank bits s)) := by
  cases h : s.found <;> simp [machine, FinTM2.step,step,stepAux,atLabel,finish,flags,h,
    control,TriangleInputPort.state] <;> rfl

private theorem sweep [Fintype A] (body : Body A) (start : Label A) (b : Bool) (xs : Stack → List Bool) :
    (flip Option.bind (machine body start).step)^[1 + ∑ i, ((xs i).length+1)]
      (some (TriangleInputPort.state idle (clean b Finset.univ) xs)) =
      some (haltList (machine body start) [b]) := by
  have run := TriangleCleanup.run input (clean b) get empty idle b (control body start)
    (fun _ => rfl) (fun _ => rfl) Finset.univ xs
  have zero : TriangleCleanup.cleared Finset.univ xs = fun _ => [] := by
    funext j; simp [TriangleCleanup.cleared]
  rw [zero] at run
  apply run.trans
  apply congrArg some
  apply cfg_eq <;> try rfl
  funext j
  rcases j with c|d
  · cases c <;> rfl
  · fin_cases d <;> rfl


private noncomputable def budgetPoly : Polynomial ℕ :=
    C 32*X^5 + C 64*X^4 + C 39*X^3 + C 13*X^2 + C 11*X + C 3

private theorem time_to_finish (g : FiniteGraph) :
    (1 + ((run (adjBits g) program (initial g.n)).2 + (g.n+1))) ≤
      (budgetPoly + X + C 2).eval (TriangleInput.encoding g).length := by
  let L := (TriangleInput.encoding g).length
  have hn : g.n ≤ L := by simp [L,TriangleInput.encoding]
  have hm : budgetPoly.eval g.n ≤ budgetPoly.eval L := by
    simp only [Polynomial.eval_eq_sum,Polynomial.sum]
    exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn i)
  have hb : budgetPoly.eval g.n = budget g.n := by
    rw [budget_polynomial]; simp [budgetPoly]
  rw [hb] at hm
  have hc := run_cost g.n (adjBits g)
  simp only [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
  change _ ≤ budgetPoly.eval L + L + 2
  omega

/-- The driver supplies initialization, extraction of the result, and a clean
Boolean output. Its argument is the simulation of the finite scan controller. -/
noncomputable def compute [Fintype A] (body : Body A) (start : Label A)
    (scan : ∀ (bits : List Bool) (s : State),
      let result := run bits program s
      (flip Option.bind (step (control body start)))^[result.2]
        (some (atLabel start (flags s,none) (bank bits s))) =
        some (atLabel finish (flags result.1,none) (bank bits result.1))) :
    TM2ComputableInPolyTime TriangleInput.encoding Computability.encodeBool
      TriangleClassification.classify := by
  let tm := machine body start
  letI : Fintype tm.K := tm.kFin
  apply TriangleDecisionClock.package _ _ tm (Equiv.refl Bool) (Equiv.refl Bool)
    (budgetPoly + X + C 2)
  intro g
  let bits := adjBits g
  let res := run bits program (initial g.n)
  let raw := bank bits res.1
  let b := TriangleClassification.classify g
  let d : tm.Cfg := TriangleInputPort.state idle (clean b Finset.univ) raw
  have answer : (!res.1.found) = b := run_correct g.n bits
  have h := scan bits (initial g.n)
  have endrun := toClean body start res.1 bits
  rw [answer] at endrun
  refine ⟨1+(res.2+(g.n+1)), d, time_to_finish g, ?_, ?_⟩
  · change (flip Option.bind tm.step)^[1+(res.2+(g.n+1))]
      (some (initList tm ((TriangleInput.encoding g).map id))) = some d
    rw (config := {transparency := .default}) [List.map_id,Function.iterate_add_apply _ 1,
      Function.iterate_add_apply _ res.2,beginRun]
    change (flip Option.bind tm.step)^[1] ((flip Option.bind tm.step)^[res.2]
      (some (atLabel start (flags (initial g.n),none) (bank bits (initial g.n))))) = some d
    exact (congrArg ((flip Option.bind tm.step)^[1]) h).trans endrun
  · exact sweep body start b raw

end GraphIsoResearch.TriangleController
