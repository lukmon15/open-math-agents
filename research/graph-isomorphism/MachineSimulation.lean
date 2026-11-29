import Mathlib.Computability.TuringMachine.Computable

/-! Embed the instructions and each live step of a TM2 machine in another TM2 machine. -/

namespace GraphIsomorphismResearch.MachineSimulation

open Turing.TM2

variable {K K' Λ Λ' σ σ' : Type*} [DecidableEq K] [DecidableEq K']
variable {Γ : K → Type*} {Γ' : K' → Type*}

/-- A configuration embedding with coherent stack and register operations.
The stack update law preserves every target stack except the updated one. -/
structure Context (Γ : K → Type*) (Γ' : K' → Type*)
    (Λ Λ' σ σ' : Type*) where
  stack : K ↪ K'
  symbol : ∀ k, Γ k ≃ Γ' (stack k)
  label : Λ ↪ Λ'
  reg : σ → σ'
  read : σ' → σ
  write : σ' → σ → σ'
  read_reg : ∀ v, read (reg v) = v
  write_reg : ∀ v w, write (reg v) w = reg w
  embedStacks : (∀ k, List (Γ k)) → (∀ k', List (Γ' k'))
  lookup : ∀ S k, embedStacks S (stack k) = (S k).map (symbol k)
  update : ∀ S k L, embedStacks (Function.update S k L) =
    Function.update (embedStacks S) (stack k) (L.map (symbol k))
  finish : Option Λ'

namespace Context

variable (C : Context Γ Γ' Λ Λ' σ σ')

/-- Run the original instructions on the embedded state and stacks. At halt
the target can either halt or jump to the designated continuation. -/
def compile : Stmt Γ Λ σ → Stmt Γ' Λ' σ'
  | .push k f q => .push (C.stack k) (fun w => C.symbol k (f (C.read w))) (compile q)
  | .peek k f q =>
    .peek (C.stack k) (fun w a => C.write w (f (C.read w) (a.map (C.symbol k).symm))) (compile q)
  | .pop k f q =>
    .pop (C.stack k) (fun w a => C.write w (f (C.read w) (a.map (C.symbol k).symm))) (compile q)
  | .load f q => .load (fun w => C.write w (f (C.read w))) (compile q)
  | .branch f q r => .branch (fun w => f (C.read w)) (compile q) (compile r)
  | .goto f => .goto (fun w => C.label (f (C.read w)))
  | .halt =>
    match C.finish with
    | none => .halt
    | some l => .goto (fun _ => l)

/-- Transport a source configuration including its stopping point. -/
def cfg (c : Cfg Γ Λ σ) : Cfg Γ' Λ' σ' where
  l := match c.l with
    | none => C.finish
    | some l => some (C.label l)
  var := C.reg c.var
  stk := C.embedStacks c.stk

private theorem mapped_head (k : K) (L : List (Γ k)) :
    ((L.map (C.symbol k)).head?).map (C.symbol k).symm = L.head? := by
  cases L <;> simp

theorem simulateAux (q : Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    stepAux (C.compile q) (C.reg v) (C.embedStacks S) = C.cfg (stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [compile, stepAux, C.read_reg]
    rw [← ih, C.update, C.lookup, List.map_cons]
  | peek k f q ih =>
    simp only [compile, stepAux, C.read_reg, C.lookup, C.mapped_head, C.write_reg]
    exact ih _ _
  | pop k f q ih =>
    simp only [compile, stepAux, C.read_reg, C.lookup, C.mapped_head, C.write_reg]
    rw [← ih, C.update]
    cases S k <;> rfl
  | load f q ih =>
    simp only [compile, stepAux, C.read_reg, C.write_reg]
    exact ih _ _
  | branch f q r ihq ihr =>
    simp only [compile, stepAux, C.read_reg]
    cases f v
    · exact ihr _ _
    · exact ihq _ _
  | goto f => simp [compile, cfg, C.read_reg]
  | halt =>
    unfold compile
    cases hf : C.finish <;> simp [cfg, hf]

theorem simulate_step {M : Λ → Stmt Γ Λ σ} {M' : Λ' → Stmt Γ' Λ' σ'}
    (hCode : ∀ l, M' (C.label l) = C.compile (M l)) {a b : Cfg Γ Λ σ}
    (hStep : step M a = some b) : step M' (C.cfg a) = some (C.cfg b) := by
  obtain ⟨l, v, S⟩ := a
  cases l with
  | none => simp at hStep
  | some l =>
    have hb : stepAux (M l) v S = b := Option.some.inj hStep
    rw [← hb]
    change some (stepAux (M' (C.label l)) (C.reg v) (C.embedStacks S)) = _
    rw [hCode, C.simulateAux]

end Context

/-- Transport successful steps through an embedding; the original halt can
become a live target continuation. -/
theorem iterate_some {A B : Type*} {f : A → Option A} {g : B → Option B} (e : A → B)
    (h : ∀ ⦃a b⦄, f a = some b → g (e a) = some (e b)) (n : ℕ) {a b : A}
    (run : (flip bind f)^[n] (some a) = some b) :
    (flip bind g)^[n] (some (e a)) = some (e b) := by
  induction n generalizing b with
  | zero =>
    have hb : a = b := Option.some.inj run
    exact congrArg (fun c => some (e c)) hb
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at run ⊢
    cases he : (flip bind f)^[n] (some a) with
    | none =>
      rw [he] at run
      contradiction
    | some c =>
      rw [he] at run
      rw [ih he]
      exact h run

namespace Context

variable (C : Context Γ Γ' Λ Λ' σ σ')

/-- The target takes exactly the source's number of steps to reach the
embedded endpoint, even if that endpoint is a live continuation label. -/
def simulate_eval {M : Λ → Stmt Γ Λ σ} {M' : Λ' → Stmt Γ' Λ' σ'}
    (hCode : ∀ l, M' (C.label l) = C.compile (M l)) {a b : Cfg Γ Λ σ} {time : ℕ}
    (run : StateTransition.EvalsToInTime (step M) a (some b) time) :
    StateTransition.EvalsToInTime (step M') (C.cfg a) (some (C.cfg b)) time where
  steps := run.steps
  evals_in_steps := iterate_some C.cfg (fun {_ _} h => C.simulate_step hCode h) _ run.evals_in_steps
  steps_le_m := run.steps_le_m

end Context

end GraphIsomorphismResearch.MachineSimulation
