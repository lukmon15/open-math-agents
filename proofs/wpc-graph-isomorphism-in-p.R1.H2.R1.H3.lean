import OMAReductions.R_wpc_graph_isomorphism_in_p_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Computability.Encoding
import Mathlib.Computability.StateTransition
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.Num.Lemmas
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Option
import Mathlib.Tactic


/- bundled StreamTransferMachine -/


/-! A streaming stack reversal. A step moves one symbol from input to output;
the final step sees the empty input and halts with the initial control state. -/

namespace GraphIsoResearch.StreamTransferMachine

open Turing Turing.TM2 Polynomial

variable (Γ : Type) [Fintype Γ] [Inhabited Γ]

private def run : Stmt (fun _ : Bool => Γ) Unit (Option Γ) :=
  .pop false (fun _ symbol => symbol)
    (.branch Option.isNone
      .halt
      (.push true (fun symbol => symbol.getD default) (.goto (fun _ => ()))))

/-- Two stacks, with one finite register holding the symbol just popped. -/
def machine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := fun _ => Γ
  Λ := Unit
  main := ()
  σ := Option Γ
  initialState := none
  m := fun _ => run Γ

/-- A running configuration, with the remaining input and the accumulated output. -/
def scanning (input output : List Γ) : (machine Γ).Cfg where
  l := some ()
  var := none
  stk
    | false => input
    | true => output

private theorem cfg_eq {a b : (machine Γ).Cfg}
    (hl : a.l = b.l) (hv : a.var = b.var) (hs : a.stk = b.stk) : a = b := by
  cases a
  cases b
  congr

@[simp] theorem scanning_init (xs : List Γ) :
    scanning Γ xs [] = initList (machine Γ) xs := by
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    cases k <;> rfl

@[simp] theorem step_scanning_cons (x : Γ) (xs acc : List Γ) :
    (machine Γ).step (scanning Γ (x :: xs) acc) =
      some { scanning Γ xs (x :: acc) with var := some x } := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    cases k <;> rfl

/-- The register is overwritten by the next pop, so it has no effect on the transfer. -/
private theorem step_from_register (xs acc : List Γ) (reg : Option Γ) :
    (machine Γ).step { scanning Γ xs acc with var := reg } =
      (machine Γ).step (scanning Γ xs acc) := by
  rfl

@[simp] theorem step_scanning_nil (acc : List Γ) :
    (machine Γ).step (scanning Γ [] acc) = some (haltList (machine Γ) acc) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    cases k <;> rfl

/-- Transfer all of the remaining input to the top of an arbitrary output buffer.
The machine takes one step per symbol followed by a single halt step. -/
theorem run_scanning (xs acc : List Γ) (reg : Option Γ) :
    (flip Option.bind (machine Γ).step)^[xs.length + 1]
        (some { scanning Γ xs acc with var := reg }) =
      some (haltList (machine Γ) (xs.reverse ++ acc)) := by
  induction xs generalizing acc reg with
  | nil =>
    change (machine Γ).step { scanning Γ [] acc with var := reg } = _
    rw [step_from_register, step_scanning_nil]
    rfl
  | cons x xs ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change (flip Option.bind (machine Γ).step)^[xs.length + 1]
      ((machine Γ).step { scanning Γ (x :: xs) acc with var := reg }) = _
    rw [step_from_register, step_scanning_cons, ih, List.reverse_cons, List.append_assoc]
    rfl

/-- From the standard initial configuration, reverse the input in `length + 1` steps. -/
def outputs (xs : List Γ) :
    TM2OutputsInTime (machine Γ) xs (some xs.reverse) (xs.length + 1) where
  steps := xs.length + 1
  evals_in_steps := by
    rw [← scanning_init]
    change (flip Option.bind (machine Γ).step)^[xs.length + 1]
      (some { scanning Γ xs [] with var := none }) = some (haltList (machine Γ) xs.reverse)
    simpa only [List.append_nil] using run_scanning Γ xs [] none
  steps_le_m := le_rfl

/-- Word reversal with unchanged input and output alphabets is linear-time. -/
noncomputable def compute :
    TM2ComputableInPolyTime (id : List Γ → List Γ) id List.reverse where
  tm := machine Γ
  inputAlphabet := Equiv.refl Γ
  outputAlphabet := Equiv.refl Γ
  time := X + 1
  outputsFun xs := by
    change TM2OutputsInTime (machine Γ) (xs.map id)
      (some (xs.reverse.map id)) ((X + 1 : Polynomial ℕ).eval xs.length)
    rw (config := { transparency := .default }) [List.map_id, List.map_id]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    exact outputs Γ xs

end GraphIsoResearch.StreamTransferMachine


/- bundled MachineStacks -/



namespace Turing.MachineStacks

variable (M N : FinTM2)

/-- The first machine's output and second machine's input share the index `none`. -/
abbrev Index := Option ({i : M.K // i ≠ M.k₁} ⊕ {j : N.K // j ≠ N.k₀})

noncomputable instance : Fintype (Index M N) := by
  letI := M.kFin
  letI := N.kFin
  infer_instance

def Alphabet : Index M N → Type
  | none => M.Γ M.k₁
  | some (.inl i) => M.Γ i
  | some (.inr j) => N.Γ j

private def leftPlacement (i : M.K) : Σ k, M.Γ i ≃ Alphabet M N k :=
  if h : i = M.k₁ then
    ⟨none, Equiv.cast (congrArg M.Γ h)⟩
  else
    ⟨some (.inl ⟨i, h⟩), Equiv.refl _⟩

private def rightPosition (j : N.K) : Index M N :=
  if h : j = N.k₀ then none else some (.inr ⟨j, h⟩)

def leftIndex : M.K ↪ Index M N where
  toFun i := (leftPlacement M N i).1
  inj' := by
    intro i j h
    by_cases hi : i = M.k₁ <;> by_cases hj : j = M.k₁ <;> simp_all [leftPlacement]

def rightIndex : N.K ↪ Index M N where
  toFun := rightPosition M N
  inj' := by
    intro i j h
    by_cases hi : i = N.k₀ <;> by_cases hj : j = N.k₀ <;> simp_all [rightPosition]

@[simp] theorem leftIndex_shared : leftIndex M N M.k₁ = none := by
  simp [leftIndex, leftPlacement]

@[simp] theorem rightIndex_shared : rightIndex M N N.k₀ = none := by
  change rightPosition M N N.k₀ = none
  simp [rightPosition]

@[simp] theorem leftIndex_private {i : M.K} (h : i ≠ M.k₁) :
    leftIndex M N i = some (.inl ⟨i, h⟩) := by simp [leftIndex, leftPlacement, h]

@[simp] theorem rightIndex_private {j : N.K} (h : j ≠ N.k₀) :
    rightIndex M N j = some (.inr ⟨j, h⟩) := by
  change rightPosition M N j = _
  simp [rightPosition, h]

def leftAlphabet (i : M.K) : M.Γ i ≃ Alphabet M N (leftIndex M N i) :=
  (leftPlacement M N i).2

variable (bridge : M.Γ M.k₁ ≃ N.Γ N.k₀)

private def rightPlacement (j : N.K) : (k : Index M N) × (N.Γ j ≃ Alphabet M N k) :=
  if h : j = N.k₀ then
    ⟨none, (Equiv.cast (congrArg N.Γ h)).trans bridge.symm⟩
  else
    ⟨some (.inr ⟨j, h⟩), Equiv.refl _⟩

private theorem rightPlacement_index (j : N.K) :
    (rightPlacement M N bridge j).1 = rightIndex M N j := by
  change (rightPlacement M N bridge j).1 = rightPosition M N j
  by_cases h : j = N.k₀ <;> simp [rightPlacement, rightPosition, h]

def rightAlphabet (j : N.K) : N.Γ j ≃ Alphabet M N (rightIndex M N j) :=
  rightPlacement_index M N bridge j ▸ (rightPlacement M N bridge j).2

abbrev Stacks {K : Type} (A : K → Type) := ∀ k, List (A k)

def leftStacks (s : Stacks M.Γ) : Stacks (Alphabet M N)
  | none => s M.k₁
  | some (.inl i) => s i
  | some (.inr _) => []

def rightStacks (s : Stacks N.Γ) : Stacks (Alphabet M N)
  | none => (s N.k₀).map bridge.symm
  | some (.inl _) => []
  | some (.inr j) => s j

@[simp] theorem leftStacks_get (s : Stacks M.Γ) (i : M.K) :
    leftStacks M N s (leftIndex M N i) = (s i).map (leftAlphabet M N i) := by
  change leftStacks M N s (leftPlacement M N i).1 = (s i).map (leftPlacement M N i).2
  by_cases h : i = M.k₁
  · subst i
    rw [leftPlacement, dif_pos rfl]
    exact (List.map_id _).symm
  · rw [leftPlacement, dif_neg h]
    exact (List.map_id _).symm

private theorem rightStacks_get_placement (s : Stacks N.Γ) (j : N.K) :
    rightStacks M N bridge s (rightPlacement M N bridge j).1 =
      (s j).map (rightPlacement M N bridge j).2 := by
  by_cases h : j = N.k₀
  · subst j
    rw [rightPlacement, dif_pos rfl]
    rfl
  · rw [rightPlacement, dif_neg h]
    exact (List.map_id _).symm

private theorem get_transport {J V : Type} {A : J → Type} (s : Stacks A) (xs : List V)
    {j k : J} (h : j = k) (e : V ≃ A j) (hs : s j = xs.map e) :
    s k = xs.map (h ▸ e : V ≃ A k) := by
  cases h
  exact hs

@[simp] theorem rightStacks_get (s : Stacks N.Γ) (j : N.K) :
    rightStacks M N bridge s (rightIndex M N j) = (s j).map (rightAlphabet M N bridge j) :=
  get_transport (rightStacks M N bridge s) (s j) (rightPlacement_index M N bridge j)
    (rightPlacement M N bridge j).2 (rightStacks_get_placement M N bridge s j)

private theorem leftStacks_off (s : Stacks M.Γ) (k : Index M N)
    (h : k ∉ Set.range (leftIndex M N)) : leftStacks M N s k = [] := by
  cases k with
  | none => exact (h ⟨M.k₁, leftIndex_shared M N⟩).elim
  | some k =>
    cases k with
    | inl i => exact (h ⟨i, leftIndex_private M N i.2⟩).elim
    | inr j => rfl

private theorem rightStacks_off (s : Stacks N.Γ) (k : Index M N)
    (h : k ∉ Set.range (rightIndex M N)) : rightStacks M N bridge s k = [] := by
  cases k with
  | none => exact (h ⟨N.k₀, rightIndex_shared M N⟩).elim
  | some k =>
    cases k with
    | inl i => rfl
    | inr j => exact (h ⟨j, rightIndex_private M N j.2⟩).elim

private theorem embed_update {I J : Type} [DecidableEq I] [DecidableEq J]
    {A : I → Type} {B : J → Type} (idx : I ↪ J)
    (alphabet : ∀ i, A i ≃ B (idx i)) (embed : Stacks A → Stacks B)
    (get : ∀ s i, embed s (idx i) = (s i).map (alphabet i))
    (off : ∀ s j, j ∉ Set.range idx → embed s j = [])
    (s : Stacks A) (i : I) (xs : List (A i)) :
    embed (Function.update s i xs) =
      Function.update (embed s) (idx i) (xs.map (alphabet i)) := by
  funext j
  classical
  by_cases hj : j ∈ Set.range idx
  · obtain ⟨k, rfl⟩ := hj
    by_cases hki : k = i
    · subst k
      simp [get]
    · rw [get, Function.update_of_ne hki, Function.update_of_ne (fun h => hki (idx.injective h)), get]
  · rw [off _ _ hj, Function.update_of_ne (fun eq => hj ⟨i, eq.symm⟩), off _ _ hj]

theorem leftStacks_update (s : Stacks M.Γ) (i : M.K) (xs : List (M.Γ i)) :
    leftStacks M N (Function.update s i xs) =
      Function.update (leftStacks M N s) (leftIndex M N i) (xs.map (leftAlphabet M N i)) :=
  embed_update (leftIndex M N) (leftAlphabet M N) (leftStacks M N)
    (leftStacks_get M N) (leftStacks_off M N) s i xs

theorem rightStacks_update (s : Stacks N.Γ) (j : N.K) (xs : List (N.Γ j)) :
    rightStacks M N bridge (Function.update s j xs) =
      Function.update (rightStacks M N bridge s) (rightIndex M N j)
        (xs.map (rightAlphabet M N bridge j)) :=
  embed_update (rightIndex M N) (rightAlphabet M N bridge) (rightStacks M N bridge)
    (rightStacks_get M N bridge) (rightStacks_off M N bridge) s j xs

/-- Stacks with only one specified stack occupied. -/
def only {K : Type} [DecidableEq K] {A : K → Type} (i : K) (xs : List (A i)) :
    Stacks A := fun k => if h : k = i then h.symm ▸ xs else []

@[simp] theorem only_self {K : Type} [DecidableEq K] {A : K → Type}
    (i : K) (xs : List (A i)) : only i xs i = xs := by simp [only]

@[simp] theorem only_other {K : Type} [DecidableEq K] {A : K → Type}
    {i k : K} (h : k ≠ i) (xs : List (A i)) : only i xs k = [] := by simp [only, h]

theorem initList_stacks (xs : List (M.Γ M.k₀)) : (initList M xs).stk = only M.k₀ xs := by
  funext k
  by_cases h : k = M.k₀
  · subst k
    simp [initList, only]
  · simp [initList, only, h]

theorem haltList_stacks (xs : List (M.Γ M.k₁)) : (haltList M xs).stk = only M.k₁ xs := by
  funext k
  by_cases h : k = M.k₁
  · subst k
    simp [haltList, only]
  · simp [haltList, only, h]

theorem only_eq_update {K : Type} [DecidableEq K] {A : K → Type} (i : K) (xs : List (A i)) :
    only i xs = Function.update (fun k => ([] : List (A k))) i xs := by
  funext k
  by_cases h : k = i
  · subst k; simp
  · simp [h, Function.update_of_ne]

theorem leftStacks_only (i : M.K) (xs : List (M.Γ i)) :
    leftStacks M N (only i xs) = only (leftIndex M N i) (xs.map (leftAlphabet M N i)) := by
  simp only [only_eq_update, leftStacks_update]
  congr 1
  funext k
  rcases k with (_ | (i | j)) <;> rfl

theorem rightStacks_only (j : N.K) (xs : List (N.Γ j)) :
    rightStacks M N bridge (only j xs) =
      only (rightIndex M N j) (xs.map (rightAlphabet M N bridge j)) := by
  simp only [only_eq_update, rightStacks_update]
  congr 1
  funext k
  rcases k with (_ | (i | j)) <;> rfl

theorem leftStacks_init (xs : List (M.Γ M.k₀)) :
    leftStacks M N (initList M xs).stk =
      only (leftIndex M N M.k₀) (xs.map (leftAlphabet M N M.k₀)) := by
  rw [initList_stacks, leftStacks_only]

theorem rightStacks_halt (xs : List (N.Γ N.k₁)) :
    rightStacks M N bridge (haltList N xs).stk =
      only (rightIndex M N N.k₁) (xs.map (rightAlphabet M N bridge N.k₁)) := by
  rw [haltList_stacks, rightStacks_only]

theorem stacks_bridge (xs : List (M.Γ M.k₁)) :
    leftStacks M N (haltList M xs).stk =
      rightStacks M N bridge (initList N (xs.map bridge)).stk := by
  rw [haltList_stacks, initList_stacks]
  funext k
  rcases k with (_ | (i | j))
  · change only M.k₁ xs M.k₁ = (only N.k₀ (xs.map bridge) N.k₀).map bridge.symm
    simp [List.map_map, Function.comp_def]
  · change only M.k₁ xs i = []
    exact only_other i.2 xs
  · change [] = only N.k₀ (xs.map bridge) j
    exact (only_other j.2 _).symm

end Turing.MachineStacks


/- bundled MachineSimulation -/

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


/- bundled MachineGrowth -/


/-! Output-size bounds for finite stack machines. -/
namespace GraphIsoResearch.MachineGrowth
open Turing Turing.TM2

variable {K : Type} {Γ : K → Type} {Λ σ : Type} [DecidableEq K]

/-- Upper bound on pushes in a single statement, including either branch. -/
def pushes : Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushes q + 1
  | .peek _ _ q => pushes q
  | .pop _ _ q => pushes q
  | .load _ q => pushes q
  | .branch _ a b => max (pushes a) (pushes b)
  | .goto _ => 0
  | .halt => 0

lemma stepAux_stack_length (q : Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (j : K) :
    ((stepAux q v S).stk j).length ≤ (S j).length + pushes q := by
  induction q generalizing v S with
  | push k f q ih =>
    have h := ih v (Function.update S k (f v :: S k))
    by_cases hj : j = k
    · subst j
      simp [Function.update, stepAux, pushes] at h ⊢
      omega
    · simp [Function.update, stepAux, pushes, hj] at h ⊢
      omega
  | peek k f q ih => simpa [pushes] using ih (f v (S k).head?) S
  | pop k f q ih =>
    have h := ih (f v (S k).head?) (Function.update S k (S k).tail)
    by_cases hj : j = k
    · subst j
      simp [Function.update, stepAux, pushes] at h ⊢
      have ht : (S k).tail.length ≤ (S k).length := by cases (S k) <;> simp
      omega
    · simp [Function.update, stepAux, pushes, hj] at h ⊢
      exact h
  | load f q ih => simpa [pushes] using ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [stepAux, pushes]
    cases f v with
    | false => simpa using (ih₂ v S).trans (Nat.add_le_add_left (le_max_right (pushes q₁) (pushes q₂)) _)
    | true => simpa using (ih₁ v S).trans (Nat.add_le_add_left (le_max_left (pushes q₁) (pushes q₂)) _)
  | goto f => simp [stepAux, pushes]
  | halt => simp [stepAux, pushes]

noncomputable def stepBound (tm : FinTM2) : ℕ := by
  letI := tm.ΛFin
  exact Finset.univ.sup (fun l => pushes (tm.m l))

lemma step_stack_length (tm : FinTM2) (c d : tm.Cfg) (h : tm.step c = some d) (j : tm.K) :
    (d.stk j).length ≤ (c.stk j).length + stepBound tm := by
  let _ := tm.ΛFin
  cases c with
  | mk l v S =>
    cases l with
    | none => simp [FinTM2.step, step] at h
    | some l =>
      simp only [FinTM2.step, step] at h
      have hd : stepAux (tm.m l) v S = d := Option.some.inj h
      subst d
      exact (stepAux_stack_length (tm.m l) v S j).trans
        (Nat.add_le_add_left (Finset.le_sup (f := fun l => pushes (tm.m l)) (Finset.mem_univ l)) _)

lemma iterate_stack_length (tm : FinTM2) (n : ℕ) (c d : tm.Cfg) (j : tm.K)
    (h : (flip bind tm.step)^[n] (some c) = some d) :
    (d.stk j).length ≤ (c.stk j).length + n * stepBound tm := by
  induction n generalizing d with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
    subst d
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h
    change (flip bind tm.step) ((flip bind tm.step)^[n] (some c)) = some d at h
    cases he : (flip bind tm.step)^[n] (some c) with
    | none => rw [he] at h; cases h
    | some z =>
      have hz := ih z he
      rw [he] at h
      have hs : tm.step z = some d := h
      have hd := step_stack_length tm z d hs j
      simp only [Nat.succ_mul]
      omega

theorem output_length_le (tm : FinTM2) (input : List (tm.Γ tm.k₀))
    (output : List (tm.Γ tm.k₁)) (t : ℕ)
    (h : TM2OutputsInTime tm input (some output) t) :
    output.length ≤ input.length + t * stepBound tm := by
  have hb := iterate_stack_length tm h.steps (initList tm input) (haltList tm output) tm.k₁ h.evals_in_steps
  have hi : ((initList tm input).stk tm.k₁).length ≤ input.length := by
    simp only [initList]
    split
    · rename_i hEq
      have hl : ∀ {a b : Type} (e : a = b) (l : List a), (cast (congrArg List e) l).length = l.length := by
        intro a b e l; cases e; rfl
      simpa using (hl (congrArg tm.Γ hEq.symm) input).le
    · simp
  have ho : ((haltList tm output).stk tm.k₁).length = output.length := by
    simp [haltList]
  rw [ho] at hb
  have ht := h.steps_le_m
  exact hb.trans (Nat.add_le_add hi (Nat.mul_le_mul_right _ ht))

theorem poly_output_length {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (h : TM2ComputableInPolyTime ea eb f) (a : α) :
    (eb (f a)).length ≤ (ea a).length + h.time.eval (ea a).length * stepBound h.tm := by
  have hb := output_length_le h.tm _ _ _ (h.outputsFun a)
  simpa using hb

end GraphIsoResearch.MachineGrowth


/- bundled MachineComposition -/




/-! Polynomial-time composition by sharing the first output stack with the
second input stack. The last instruction of the first phase transfers control
to the second. No copies or uncounted transition steps are required. -/

namespace GraphIsoResearch.MachineComposition

open Turing Turing.MachineStacks GraphIsomorphismResearch.MachineSimulation
open StateTransition Polynomial

variable (M N : FinTM2) (bridge : M.Γ M.k₁ ≃ N.Γ N.k₀)

private def left : Context M.Γ (Alphabet M N) M.Λ (M.Λ ⊕ N.Λ) M.σ (M.σ × N.σ) where
  stack := leftIndex M N
  symbol := leftAlphabet M N
  label := Function.Embedding.inl
  reg v := (v, N.initialState)
  read := Prod.fst
  write _ v := (v, N.initialState)
  read_reg _ := rfl
  write_reg _ _ := rfl
  embedStacks := leftStacks M N
  lookup := leftStacks_get M N
  update := leftStacks_update M N
  finish := some (.inr N.main)

private def right : Context N.Γ (Alphabet M N) N.Λ (M.Λ ⊕ N.Λ) N.σ (M.σ × N.σ) where
  stack := rightIndex M N
  symbol := rightAlphabet M N bridge
  label := Function.Embedding.inr
  reg v := (M.initialState, v)
  read := Prod.snd
  write _ v := (M.initialState, v)
  read_reg _ := rfl
  write_reg _ _ := rfl
  embedStacks := rightStacks M N bridge
  lookup := rightStacks_get M N bridge
  update := rightStacks_update M N bridge
  finish := none

/-- The two compilation contexts also support calls with live private stacks. -/
abbrev leftContext := left M N
abbrev rightContext := right M N bridge

noncomputable def machine : FinTM2 where
  K := Index M N
  k₀ := leftIndex M N M.k₀
  k₁ := rightIndex M N N.k₁
  Γ := Alphabet M N
  Λ := M.Λ ⊕ N.Λ
  main := .inl M.main
  ΛFin := by
    letI := M.ΛFin
    letI := N.ΛFin
    infer_instance
  σ := M.σ × N.σ
  initialState := (M.initialState, N.initialState)
  σFin := @instFintypeProd _ _ M.σFin N.σFin
  Γk₀Fin := @Fintype.ofEquiv _ _ M.Γk₀Fin (leftAlphabet M N M.k₀)
  m := Sum.elim (fun l => (left M N).compile (M.m l))
    (fun l => (right M N bridge).compile (N.m l))

private theorem cfg_ext {K Λ σ : Type} {Γ : K → Type} {a b : TM2.Cfg Γ Λ σ}
    (hl : a.l = b.l) (hv : a.var = b.var) (hs : a.stk = b.stk) : a = b := by
  cases a; cases b; congr

private theorem start_cfg (xs : List (M.Γ M.k₀)) :
    (left M N).cfg (initList M xs) =
      initList (machine M N bridge) (xs.map (leftAlphabet M N M.k₀)) := by
  apply cfg_ext
  · rfl
  · rfl
  rw [initList_stacks (machine M N bridge)]
  exact leftStacks_init M N xs

private theorem bridge_cfg (xs : List (M.Γ M.k₁)) :
    (left M N).cfg (haltList M xs) = (right M N bridge).cfg (initList N (xs.map bridge)) := by
  exact cfg_ext rfl rfl (stacks_bridge M N bridge xs)

private theorem stop_cfg (ys : List (N.Γ N.k₁)) :
    (right M N bridge).cfg (haltList N ys) =
      haltList (machine M N bridge) (ys.map (rightAlphabet M N bridge N.k₁)) := by
  apply cfg_ext
  · rfl
  · rfl
  rw [haltList_stacks (machine M N bridge)]
  exact rightStacks_halt M N bridge ys

/-- Compose successful runs with different stack alphabets. The time bound is the
sum of the component bounds, including when either has coincident input/output stacks. -/
noncomputable def outputs {xs : List (M.Γ M.k₀)} {ys : List (M.Γ M.k₁)} {zs : List (N.Γ N.k₁)}
    {s t : ℕ} (hs : TM2OutputsInTime M xs (some ys) s)
    (ht : TM2OutputsInTime N (ys.map bridge) (some zs) t) :
    TM2OutputsInTime (machine M N bridge) (xs.map (leftAlphabet M N M.k₀))
      (some (zs.map (rightAlphabet M N bridge N.k₁))) (t + s) := by
  let T := machine M N bridge
  have first := (left M N).simulate_eval (M' := T.m) (M := M.m) (fun _ => rfl)
    (a := initList M xs) (b := haltList M ys) hs
  have second := (right M N bridge).simulate_eval (M' := T.m) (M := N.m) (fun _ => rfl)
    (a := initList N (ys.map bridge)) (b := haltList N zs) ht
  rw [start_cfg M N bridge, bridge_cfg M N bridge] at first
  rw [stop_cfg M N bridge] at second
  exact EvalsToInTime.trans T.step s t _ _ _ first second

private theorem eval_mono (p : Polynomial ℕ) {n m : ℕ} (h : n ≤ m) : p.eval n ≤ p.eval m := by
  simp only [eval_eq_sum, sum]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

/-- Polynomial-time closure for encoded functions on the same intermediate alphabet.
This proves the assertion recorded as a proof request in the pinned Mathlib. -/
noncomputable def compose {α β γ A B C : Type}
    {ea : α → List A} {eb : β → List B} {ec : γ → List C}
    {f : α → β} {g : β → γ}
    (h₁ : TM2ComputableInPolyTime ea eb f) (h₂ : TM2ComputableInPolyTime eb ec g) :
    TM2ComputableInPolyTime ea ec (g ∘ f) := by
  let M := h₁.tm
  let N := h₂.tm
  let bridge : M.Γ M.k₁ ≃ N.Γ N.k₀ := h₁.outputAlphabet.trans h₂.inputAlphabet.symm
  let inEquiv := (leftAlphabet M N M.k₀).symm.trans h₁.inputAlphabet
  let outEquiv := (rightAlphabet M N bridge N.k₁).symm.trans h₂.outputAlphabet
  let size : Polynomial ℕ := X + h₁.time * Polynomial.C (MachineGrowth.stepBound M)
  refine { tm := machine M N bridge, inputAlphabet := inEquiv, outputAlphabet := outEquiv,
           time := h₂.time.comp size + h₁.time, outputsFun := ?_ }
  intro a
  let xs := (ea a).map h₁.inputAlphabet.invFun
  let ys := (eb (f a)).map h₁.outputAlphabet.invFun
  let zs := (ec (g (f a))).map h₂.outputAlphabet.invFun
  have hx : (ea a).map inEquiv.invFun = xs.map (leftAlphabet M N M.k₀) := by
    rw [List.map_map]
    rfl
  have hy : ys.map bridge = (eb (f a)).map h₂.inputAlphabet.invFun := by
    simp [ys, bridge, List.map_map, Function.comp_def]
  have hz : (ec (g (f a))).map outEquiv.invFun = zs.map (rightAlphabet M N bridge N.k₁) := by
    rw [List.map_map]
    rfl
  have ht : TM2OutputsInTime N (ys.map bridge) (some zs) (h₂.time.eval (eb (f a)).length) := by
    rw [hy]
    exact h₂.outputsFun (f a)
  have h := outputs M N bridge (xs := xs) (ys := ys) (zs := zs) (h₁.outputsFun a) ht
  have hsize : (eb (f a)).length ≤ size.eval (ea a).length := by
    simpa [size] using MachineGrowth.poly_output_length h₁ a
  change TM2OutputsInTime (machine M N bridge) ((ea a).map inEquiv.invFun)
    (some ((ec (g (f a))).map outEquiv.invFun)) _
  erw [hx, hz]
  refine ⟨h.toEvalsTo, h.steps_le_m.trans ?_⟩
  rw [eval_add, eval_comp]
  exact Nat.add_le_add_right (eval_mono _ hsize) _

end GraphIsoResearch.MachineComposition


/- bundled LiftRowMachine -/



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


/- bundled LiftCellMachine -/

/-! Evaluate a cell schedule in one scan of its instruction stack and the
original adjacency suffix. Each cell writes both lifted row pairs. -/

namespace GraphIsoResearch.LiftCellMachine

open Turing Turing.TM2

/-- A diagonal cell may discard an original bit. An off-diagonal cell either
uses a constant sign or consumes its sign from the original matrix. -/
inductive Instruction
  | diagonal (consume : Bool)
  | constant (sign : Bool)
  | read
  deriving DecidableEq, Fintype

def Instruction.readsSource : Instruction → Bool
  | .diagonal consume => consume
  | .constant _ => false
  | .read => true

private def Instruction.sign : Instruction → Option Bool → Option Bool
  | .diagonal _, _ => none
  | .constant sign, _ => some sign
  | .read, b => some (b.getD false)

/-- The marked sign and unread source after one instruction. On source
exhaustion a read uses `false`, and the empty source remains empty. -/
def cell (i : Instruction) (source : List Bool) : Option Bool × List Bool :=
  if i.readsSource then (i.sign source.head?, source.tail) else (i.sign none, source)

/-- Evaluate a cell schedule from left to right, retaining the unread suffix. -/
def evaluate : List Instruction → List Bool → List (Option Bool) × List Bool
  | [], source => ([], source)
  | i :: rest, source =>
    let c := cell i source
    let out := evaluate rest c.2
    (c.1 :: out.1, out.2)

@[simp] theorem cell_diagonal_skip (source : List Bool) :
    cell (.diagonal false) source = (none, source) := rfl

@[simp] theorem cell_diagonal_consume (source : List Bool) :
    cell (.diagonal true) source = (none, source.tail) := rfl

@[simp] theorem cell_constant (sign : Bool) (source : List Bool) :
    cell (.constant sign) source = (some sign, source) := rfl

@[simp] theorem cell_read_cons (b : Bool) (source : List Bool) :
    cell .read (b :: source) = (some b, source) := rfl

@[simp] theorem cell_read_nil : cell .read [] = (some false, []) := rfl

private abbrev Stack := Bool × Bool
private abbrev scheduleStack : Stack := (false, false)
private abbrev sourceStack : Stack := (false, true)
private abbrev lowStack : Stack := (true, false)
private abbrev highStack : Stack := (true, true)

private def alphabet : Stack → Type
  | (false, false) => Instruction
  | _ => Bool

private abbrev Register := Option Instruction × Option Bool
private abbrev Code := Stmt alphabet Unit Register

private def emit : Code :=
  .push lowStack (fun r => LiftRowMachine.first false r.2)
    (.push lowStack (fun r => LiftRowMachine.second false r.2)
      (.push highStack (fun r => LiftRowMachine.first true r.2)
        (.push highStack (fun r => LiftRowMachine.second true r.2)
          (.load (fun _ => (none, none)) (.goto (fun _ => ()))))))

private def program : Code :=
  .pop scheduleStack (fun _ i => (i, none))
    (.branch (fun r => r.1.isNone) .halt
      (.branch (fun r => (r.1.getD (.diagonal false)).readsSource)
        (.pop sourceStack (fun r b => (r.1, (r.1.getD (.diagonal false)).sign b)) emit)
        (.load (fun r => (r.1, (r.1.getD (.diagonal false)).sign none)) emit)))

/-- One schedule stack, one source stack, and two reversed output buffers. -/
def machine : FinTM2 where
  K := Stack
  k₀ := scheduleStack
  k₁ := lowStack
  Γ := alphabet
  Λ := Unit
  main := ()
  σ := Register
  initialState := (none, none)
  Γk₀Fin := inferInstanceAs (Fintype Instruction)
  m := fun _ => program

private def configuration (label : Option Unit) (is : List Instruction)
    (source low high : List Bool) : machine.Cfg where
  l := label
  var := (none, none)
  stk
    | (false, false) => is
    | (false, true) => source
    | (true, false) => low
    | (true, true) => high

/-- Start or resume processing an instruction schedule. -/
def scanning (is : List Instruction) (source low high : List Bool) : machine.Cfg :=
  configuration (some ()) is source low high

/-- The schedule is exhausted; the source and both buffers are retained. -/
def stopped (source low high : List Bool) : machine.Cfg :=
  configuration none [] source low high

private theorem cfg_eq {a b : machine.Cfg} (hl : a.l = b.l) (hv : a.var = b.var)
    (hs : a.stk = b.stk) : a = b := by
  cases a
  cases b
  congr

/-- One machine step consumes exactly one instruction and performs its two writes. -/
theorem step_cell (i : Instruction) (is : List Instruction) (source low high : List Bool) :
    machine.step (scanning (i :: is) source low high) =
      some (scanning is (cell i source).2
        (LiftRowMachine.second false (cell i source).1 ::
          LiftRowMachine.first false (cell i source).1 :: low)
        (LiftRowMachine.second true (cell i source).1 ::
          LiftRowMachine.first true (cell i source).1 :: high)) := by
  cases i
  case' diagonal consume => cases consume
  all_goals
    cases source
  all_goals
    apply congrArg some
    apply cfg_eq
    · rfl
    · rfl
    · funext k
      obtain ⟨a, b⟩ := k
      cases a <;> cases b <;> rfl

theorem step_done (source low high : List Bool) :
    machine.step (scanning [] source low high) = some (stopped source low high) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    obtain ⟨a, b⟩ := k
    cases a <;> cases b <;> rfl

/-- Exactly one step per cell. The machine is still running with an empty
schedule, with both buffers and the original unread suffix exposed. -/
theorem run_cells (is : List Instruction) (source low high : List Bool) :
    (flip Option.bind machine.step)^[is.length] (some (scanning is source low high)) =
      some (scanning [] (evaluate is source).2
        ((LiftRowMachine.expand false (evaluate is source).1).reverse ++ low)
        ((LiftRowMachine.expand true (evaluate is source).1).reverse ++ high)) := by
  induction is generalizing source low high with
  | nil => rfl
  | cons i is ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip Option.bind machine.step)^[is.length]
      (machine.step (scanning (i :: is) source low high)) = _
    rw [step_cell, ih]
    simp only [evaluate, LiftRowMachine.expand, List.flatMap_cons, LiftRowMachine.bits_eq,
      List.reverse_cons, List.append_assoc,
      List.cons_append, List.nil_append]

/-- Taking the final halt step preserves both buffers and the unread suffix. -/
theorem run_scanning (is : List Instruction) (source low high : List Bool) :
    (flip Option.bind machine.step)^[is.length + 1] (some (scanning is source low high)) =
      some (stopped (evaluate is source).2
        ((LiftRowMachine.expand false (evaluate is source).1).reverse ++ low)
        ((LiftRowMachine.expand true (evaluate is source).1).reverse ++ high)) := by
  rw [Function.iterate_succ_apply', run_cells]
  exact step_done _ _ _

end GraphIsoResearch.LiftCellMachine


/- bundled Encoding -/

/-!
# Properties of the graph-isomorphism statement's input encoding

The framing recovers each component, and the adjacency bits recover the graph on its
fixed vertex set. The exact input length includes both adjacency matrices and their framing.
-/

namespace OMA.S_wpc_graph_isomorphism_in_p

theorem delimit_length (bits : List Bool) : (delimit bits).length = 2 * bits.length + 1 := by
  induction bits with
  | nil => rfl
  | cons bit bits ih => simp only [delimit, List.length_cons, ih]; omega

private theorem delimit_append_injective {first second rest suffix : List Bool}
    (h : delimit first ++ rest = delimit second ++ suffix) :
    first = second ∧ rest = suffix := by
  induction first generalizing second with
  | nil =>
    cases second with
    | nil => exact ⟨rfl, (List.cons.inj h).2⟩
    | cons bit bits => simp [delimit] at h
  | cons bit bits ih =>
    cases second with
    | nil => simp [delimit] at h
    | cons bit' bits' =>
      have h' : true :: bit :: (delimit bits ++ rest) =
          true :: bit' :: (delimit bits' ++ suffix) := h
      obtain ⟨rfl, ht⟩ := List.cons.inj (List.cons.inj h').2
      obtain ⟨rfl, rfl⟩ := ih ht
      exact ⟨rfl, rfl⟩

private theorem length_flatMap_of_constant_length {α β : Type}
    (rows : List α) (f : α → List β) (width : ℕ) (hf : ∀ x, (f x).length = width) :
    (rows.flatMap f).length = rows.length * width := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    simp [List.flatMap_cons, hf, ih, Nat.succ_mul, Nat.add_comm]

theorem adjBits_length (G : FiniteGraph) : (adjBits G).length = G.n ^ 2 := by
  unfold adjBits
  rw [length_flatMap_of_constant_length (width := G.n)]
  · simp [pow_two]
  · simp

theorem encodeGraphPair_length (p : FiniteGraph × FiniteGraph) :
    (encodeGraphPair p).length =
      2 * p.1.n ^ 2 + p.2.n ^ 2 +
        4 * (Computability.encodeNat p.1.n).length +
        2 * (Computability.encodeNat p.2.n).length + 4 := by
  simp only [encodeGraphPair, encodeGraph, List.length_append, delimit_length, adjBits_length]
  omega

private theorem flatMap_eq_rows {α β : Type} {f g : α → List β} {rows : List α}
    (hl : ∀ x, (f x).length = (g x).length) (h : rows.flatMap f = rows.flatMap g) :
    ∀ x ∈ rows, f x = g x := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    obtain ⟨hrow, hrows⟩ := List.append_inj
      (by simpa only [List.flatMap_cons] using h) (hl row)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hrow
    · exact ih hrows x hx

theorem encodeGraph_injective : Function.Injective encodeGraph := by
  classical
  rintro ⟨n, G⟩ ⟨m, H⟩ h
  obtain ⟨hc, ha⟩ := delimit_append_injective h
  have hn : n = m := by
    simpa only [Computability.decode_encodeNat] using congrArg Computability.decodeNat hc
  subst m
  change (List.finRange n).flatMap (fun u => (List.finRange n).map
    (fun v => decide (G.Adj u v))) = (List.finRange n).flatMap
    (fun u => (List.finRange n).map (fun v => decide (H.Adj u v))) at ha
  have hg : G = H := by
    ext u v
    have hrow := flatMap_eq_rows (fun _ => by simp) ha u (List.mem_finRange u)
    have hbit := List.map_inj_left.mp hrow v (List.mem_finRange v)
    simpa using hbit
  rw [hg]

theorem encodeGraphPair_injective : Function.Injective encodeGraphPair := by
  intro p q h
  obtain ⟨h₁, h₂⟩ := delimit_append_injective h
  exact Prod.ext (encodeGraph_injective h₁) (encodeGraph_injective h₂)

end OMA.S_wpc_graph_isomorphism_in_p


/- bundled LiftOverlap -/


/-! Common-neighbor counts recover the two sheets of a complete-graph lift
when the graph of sign-changing edges has sufficiently small maximum degree. -/

namespace GraphIsoResearch.LiftOverlap

variable {N : ℕ}

/-- The signed complete-graph lift. A sign edge crosses sheets and every
other distinct pair in the base stays within each sheet. -/
def lift (G : SimpleGraph (Fin N)) : SimpleGraph (Fin N × Bool) where
  Adj u v := u.1 ≠ v.1 ∧ (u.2 ≠ v.2 ↔ G.Adj u.1 v.1)
  symm.symm := by
    intro u v h
    exact ⟨h.1.symm, (ne_comm.trans h.2).trans (G.adj_comm u.1 v.1)⟩
  loopless.irrefl := fun _ h => h.1 rfl

instance (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] : DecidableRel (lift G).Adj :=
  fun u v => inferInstanceAs (Decidable (u.1 ≠ v.1 ∧ (u.2 ≠ v.2 ↔ G.Adj u.1 v.1)))

/-- The common neighbors of two vertices, as a finset. -/
def overlap {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] (u v : V) :
    Finset V := Finset.univ.filter fun w => H.Adj u w ∧ H.Adj v w

@[simp] theorem mem_overlap {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {u v w : V} : w ∈ overlap H u v ↔ H.Adj u w ∧ H.Adj v w := by
  simp [overlap]

theorem overlap_card_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (u v : V) :
    (overlap H (e u) (e v)).card = (overlap G u v).card := by
  have h : (overlap G u v).map e.toEquiv.toEmbedding = overlap H (e u) (e v) := by
    ext w
    constructor
    · intro hw
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hw
      change e x ∈ overlap H (e u) (e v)
      simpa only [mem_overlap, e.map_rel_iff] using hx
    · intro hw
      refine Finset.mem_map.mpr ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      have hx : e.symm w ∈ overlap G u v ↔ e (e.symm w) ∈ overlap H (e u) (e v) := by
        simp only [mem_overlap, e.map_rel_iff]
      exact hx.mpr (by simpa using hw)
  rw [← h, Finset.card_map]

theorem opposite_sheet_bound (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] {d : ℕ}
    (bound : ∀ w, G.degree w ≤ d) (u v : Fin N) {a b : Bool} (distinct : a ≠ b) :
    (overlap (lift G) (u, a) (v, b)).card ≤ 2 * d := by
  let A := (G.neighborFinset v).image (fun j => (j, a))
  let B := (G.neighborFinset u).image (fun j => (j, b))
  have sub : overlap (lift G) (u, a) (v, b) ⊆ A ∪ B := by
    rintro ⟨j, c⟩ hw
    obtain ⟨hu, hv⟩ := (mem_overlap _).1 hw
    change u ≠ j ∧ (a ≠ c ↔ G.Adj u j) at hu
    change v ≠ j ∧ (b ≠ c ↔ G.Adj v j) at hv
    by_cases h : c = a
    · subst c
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, by simpa using hv.2.mp distinct.symm, rfl⟩)
    · have he : c = b := by
        cases a <;> cases b <;> cases c <;> simp_all
      subst c
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, by simpa using hu.2.mp distinct, rfl⟩)
  have ha : A.card ≤ d := Finset.card_image_le.trans (by simpa using bound v)
  have hb : B.card ≤ d := Finset.card_image_le.trans (by simpa using bound u)
  have hc := (Finset.card_le_card sub).trans (Finset.card_union_le A B)
  omega

theorem same_sheet_bound (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] {d : ℕ}
    (bound : ∀ w, G.degree w ≤ d) (u v : Fin N) (a : Bool) :
    N ≤ (overlap (lift G) (u, a) (v, a)).card + 2 * d + 2 := by
  let bad : Finset (Fin N) := ({u, v} ∪ G.neighborFinset u) ∪ G.neighborFinset v
  let clean := Finset.univ \ bad
  have endpoints : ({u, v} : Finset (Fin N)).card ≤ 2 := by
    exact Finset.card_insert_le _ _ |>.trans (by simp)
  have bad_bound : bad.card ≤ 2 * d + 2 := by
    have first := Finset.card_union_le ({u, v} : Finset (Fin N)) (G.neighborFinset u)
    have second := Finset.card_union_le ({u, v} ∪ G.neighborFinset u) (G.neighborFinset v)
    have hu : (G.neighborFinset u).card ≤ d := by simpa using bound u
    have hv : (G.neighborFinset v).card ≤ d := by simpa using bound v
    change (({u, v} ∪ G.neighborFinset u) ∪ G.neighborFinset v).card ≤ 2 * d + 2
    omega
  have sub : clean.image (fun j => (j, a)) ⊆ overlap (lift G) (u, a) (v, a) := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
    have h : j ≠ u ∧ j ≠ v ∧ ¬G.Adj u j ∧ ¬G.Adj v j := by
      simpa [clean, bad, not_or, and_assoc] using hj
    apply (mem_overlap _).2
    change (u ≠ j ∧ (a ≠ a ↔ G.Adj u j)) ∧ (v ≠ j ∧ (a ≠ a ↔ G.Adj v j))
    simp [h.1.symm, h.2.1.symm, h.2.2.1, h.2.2.2]
  have image_card : (clean.image (fun j => (j, a))).card = clean.card :=
    Finset.card_image_of_injective _ (fun x y h => congrArg Prod.fst h)
  have hc := Finset.card_le_card sub
  rw [image_card] at hc
  have eq : clean.card + bad.card = N := by
    simpa [clean] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ bad)
  omega

/-- Equality of the two sheet bits can be read from the uncolored lift. -/
theorem same_sheet_iff (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] {d : ℕ}
    (bound : ∀ w, G.degree w ≤ d) (large : 4 * d + 2 < N) (u v : Fin N × Bool) :
    u.2 = v.2 ↔ u = v ∨ 2 * d < (overlap (lift G) u v).card := by
  obtain ⟨u, a⟩ := u
  obtain ⟨v, b⟩ := v
  change a = b ↔ (u, a) = (v, b) ∨ 2 * d < (overlap (lift G) (u, a) (v, b)).card
  constructor
  · rintro rfl
    have h := same_sheet_bound G bound u v a
    exact Or.inr (by omega)
  · rintro (h | h)
    · exact congrArg Prod.snd h
    · by_contra ne
      have h' := opposite_sheet_bound G bound u v ne
      omega

end GraphIsoResearch.LiftOverlap


/- bundled LiftAlignment -/

/-! Recover an isomorphism of the sign graphs from an uncolored isomorphism of
their lifts. The isomorphism need not preserve the covering projection. -/

namespace GraphIsoResearch.LiftOverlap

variable {N : ℕ} {G H : SimpleGraph (Fin N)}

def liftIso (f : G ≃g H) : lift G ≃g lift H where
  toEquiv := f.toEquiv.prodCongr (Equiv.refl Bool)
  map_rel_iff' := by
    intro x y
    change (f x.1 ≠ f y.1 ∧ (x.2 ≠ y.2 ↔ H.Adj (f x.1) (f y.1))) ↔ _
    simp [lift, f.injective.eq_iff, f.map_rel_iff]

variable [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem lift_iso_iff {d : ℕ} (gBound : ∀ u, G.degree u ≤ d)
    (hBound : ∀ u, H.degree u ≤ d) (large : 4 * d + 2 < N) :
    Nonempty (lift G ≃g lift H) ↔ Nonempty (G ≃g H) := by
  refine ⟨?_, fun ⟨f⟩ => ⟨liftIso f⟩⟩
  rintro ⟨f⟩
  let p (i : Fin N) := (f (i, false)).1
  have sheet (i j : Fin N) : (f (i, false)).2 = (f (j, false)).2 := by
    apply (same_sheet_iff H hBound large _ _).2
    rw [overlap_card_congr f, f.injective.eq_iff]
    exact (same_sheet_iff G gBound large (i, false) (j, false)).1 rfl
  have inj : Function.Injective p := by
    intro i j h
    exact congrArg Prod.fst (f.injective (Prod.ext h (sheet i j)))
  let e := Equiv.ofBijective p (Finite.injective_iff_bijective.mp inj)
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro i j
  change H.Adj (p i) (p j) ↔ G.Adj i j
  by_cases hij : i = j
  · subst j
    simp
  have hp : p i ≠ p j := fun h => hij (inj h)
  have h := f.map_rel_iff (a := (i, false)) (b := (j, false))
  change (p i ≠ p j ∧ ((f (i, false)).2 ≠ (f (j, false)).2 ↔ H.Adj (p i) (p j))) ↔
    (i ≠ j ∧ (false ≠ false ↔ G.Adj i j)) at h
  exact not_iff_not.mp (by simpa [hp, hij, sheet i j] using h)

end GraphIsoResearch.LiftOverlap


/- bundled Cone -/



/-! Adding a universal vertex produces a connected graph. -/
namespace GraphCone

variable {α β : Type*}

def cone (G : SimpleGraph α) : SimpleGraph (Option α) where
  Adj a b := match a, b with
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some x, some y => G.Adj x y
  symm.symm := by
    intro a b
    cases a <;> cases b <;> simp_all [SimpleGraph.adj_comm]
  loopless.irrefl := by
    intro a
    cases a <;> simp

@[simp] theorem cone_some (G : SimpleGraph α) (x y : α) :
    (cone G).Adj (some x) (some y) ↔ G.Adj x y := Iff.rfl

theorem cone_universal (G : SimpleGraph α) : (cone G).IsUniversal none := by
  intro w h
  cases w with
  | none => exact (h rfl).elim
  | some x => trivial

theorem cone_connected (G : SimpleGraph α) : (cone G).Connected :=
  SimpleGraph.Connected.of_isUniversal (cone_universal G)

def coneIso {G : SimpleGraph α} {H : SimpleGraph β} (f : G ≃g H) : cone G ≃g cone H where
  toEquiv := f.toEquiv.optionCongr
  map_rel_iff' := by
    intro a b
    cases a <;> cases b <;> simp [cone, f.map_rel_iff]

lemma universal_image {G : SimpleGraph α} {H : SimpleGraph β} (f : G ≃g H)
    {x : α} (hx : G.IsUniversal x) : H.IsUniversal (f x) := by
  intro y h
  have hn : x ≠ f.symm y := by
    intro he
    apply h
    simp [he]
  simpa using (f.map_rel_iff).2 (hx hn)

noncomputable def unconeIso {G : SimpleGraph α} {H : SimpleGraph β} (f : cone G ≃g cone H) : G ≃g H where
  toEquiv := f.toEquiv.removeNone
  map_rel_iff' := by
    intro x y
    by_cases heq : x = y
    · subst y; simp
    · have huv : (cone H).IsUniversal (f none) := universal_image f (cone_universal G)
      have huinv : (cone G).IsUniversal (f.symm none) := universal_image f.symm (cone_universal H)
      cases hx : f (some x) with
      | none =>
        have hxf : f.symm none = some x := by simpa using (congrArg f.symm hx).symm
        have hxG : G.IsUniversal x := by
          intro z hz
          have := huinv (show f.symm none ≠ some z by simp [hxf, hz])
          rw [hxf] at this
          exact this
        have hm : some (f.toEquiv.removeNone x) = f none := Equiv.removeNone_none _ hx
        have hH : H.Adj (f.toEquiv.removeNone x) (f.toEquiv.removeNone y) := by
          have hne : f none ≠ some (f.toEquiv.removeNone y) := by
            rw [← hm]
            intro h
            exact heq (f.toEquiv.removeNone.injective (Option.some.inj h))
          have hh := huv hne
          rw [← hm] at hh
          exact hh
        exact iff_of_true hH (hxG heq)
      | some a =>
        cases hy : f (some y) with
        | none =>
          have hyf : f.symm none = some y := by simpa using (congrArg f.symm hy).symm
          have hyG : G.IsUniversal y := by
            intro z hz
            have := huinv (show f.symm none ≠ some z by simp [hyf, hz])
            rw [hyf] at this
            exact this
          have hm : some (f.toEquiv.removeNone y) = f none := Equiv.removeNone_none _ hy
          have hH : H.Adj (f.toEquiv.removeNone x) (f.toEquiv.removeNone y) := by
            have hne : f none ≠ some (f.toEquiv.removeNone x) := by
              rw [← hm]
              intro h
              exact heq ((f.toEquiv.removeNone.injective (Option.some.inj h)).symm)
            have hh := huv hne
            rw [← hm] at hh
            exact H.adj_symm hh
          exact iff_of_true hH (G.adj_symm (hyG (Ne.symm heq)))
        | some b =>
          have hmx : some (f.toEquiv.removeNone x) = f (some x) := Equiv.removeNone_some _ ⟨a, hx⟩
          have hmy : some (f.toEquiv.removeNone y) = f (some y) := Equiv.removeNone_some _ ⟨b, hy⟩
          have h := f.map_rel_iff (a := some x) (b := some y)
          rw [← hmx, ← hmy] at h
          exact h

 theorem cone_iso_iff (G : SimpleGraph α) (H : SimpleGraph β) :
    Nonempty (cone G ≃g cone H) ↔ Nonempty (G ≃g H) :=
  ⟨fun ⟨f⟩ => ⟨unconeIso f⟩, fun ⟨f⟩ => ⟨coneIso f⟩⟩

end GraphCone


/- bundled LiftCancellation -/





/-! Cancel isolated padding from a cone over a nonempty graph. -/
namespace GraphIsoResearch.LiftCancellation

variable {V W : Type*}

def paddedCone (G : SimpleGraph V) (m : ℕ) : SimpleGraph (Option V ⊕ Fin m) :=
  GraphCone.cone G ⊕g (⊥ : SimpleGraph (Fin m))

lemma cone_has_neighbor [Nonempty V] (G : SimpleGraph V) (v : Option V) :
    ∃ w, (GraphCone.cone G).Adj v w := by
  cases v with
  | none =>
    obtain ⟨x⟩ := ‹Nonempty V›
    exact ⟨some x, trivial⟩
  | some x => exact ⟨none, trivial⟩

private lemma image_cone [Nonempty V] {G : SimpleGraph V} {H : SimpleGraph W} {m k : ℕ}
    (f : paddedCone G m ≃g paddedCone H k) (v : Option V) :
    ∃ w : Option W, f (.inl v) = .inl w := by
  obtain ⟨u, hu⟩ := cone_has_neighbor G v
  have ha : (paddedCone H k).Adj (f (.inl v)) (f (.inl u)) := f.map_rel_iff.mpr hu
  cases hv : f (.inl v) with
  | inl w => exact ⟨w, rfl⟩
  | inr w =>
    rw [hv] at ha
    cases hfu : f (.inl u) <;> rw [hfu] at ha <;> cases ha

noncomputable def restrictCone [Nonempty V] [Nonempty W] {G : SimpleGraph V} {H : SimpleGraph W}
    {m k : ℕ} (f : paddedCone G m ≃g paddedCone H k) : GraphCone.cone G ≃g GraphCone.cone H where
  toEquiv := {
    toFun := fun v => (image_cone f v).choose
    invFun := fun w => (image_cone f.symm w).choose
    left_inv := by
      intro v
      apply Sum.inl.inj (β := Fin m)
      rw [← (image_cone f.symm _).choose_spec, ← (image_cone f v).choose_spec]
      simp
    right_inv := by
      intro w
      apply Sum.inl.inj (β := Fin k)
      rw [← (image_cone f _).choose_spec, ← (image_cone f.symm w).choose_spec]
      simp }
  map_rel_iff' := by
    intro x y
    have hx := (image_cone f x).choose_spec
    have hy := (image_cone f y).choose_spec
    have h := f.map_rel_iff (a := .inl x) (b := .inl y)
    rw [hx, hy] at h
    exact h

theorem cancel [Nonempty V] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W) (m k : ℕ) :
    Nonempty (paddedCone G m ≃g paddedCone H k) → Nonempty (G ≃g H) := by
  rintro ⟨f⟩
  exact ⟨GraphCone.unconeIso (restrictCone f)⟩

theorem iso_iff [Nonempty V] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W) (m : ℕ) :
    Nonempty (paddedCone G m ≃g paddedCone H m) ↔ Nonempty (G ≃g H) := by
  constructor
  · exact cancel G H m m
  · rintro ⟨f⟩
    exact ⟨SimpleGraph.Iso.sumCongr (GraphCone.coneIso f) (show (⊥ : SimpleGraph (Fin m)) ≃g ⊥ from SimpleGraph.Iso.refl)⟩

def indexEquiv (n : ℕ) : Option (Fin (n+1)) ⊕ Fin (3*(n+1)+2) ≃ Fin (4*(n+1)+3) :=
  (((finSuccEquiv (n+1)).symm.sumCongr (Equiv.refl _)).trans finSumFinEquiv).trans
    (Equiv.cast (congrArg Fin (by omega)))

def signGraph {n : ℕ} (G : SimpleGraph (Fin (n+1))) : SimpleGraph (Fin (4*(n+1)+3)) :=
  (paddedCone G (3*(n+1)+2)).comap (indexEquiv n).symm

def signIso {n : ℕ} (G : SimpleGraph (Fin (n+1))) :
    signGraph G ≃g paddedCone G (3*(n+1)+2) :=
  SimpleGraph.Iso.comap (indexEquiv n).symm _

theorem sign_iso_iff {n : ℕ} (G H : SimpleGraph (Fin (n+1))) :
    Nonempty (signGraph G ≃g signGraph H) ↔ Nonempty (G ≃g H) := by
  constructor
  · rintro ⟨f⟩
    apply cancel G H (3*(n+1)+2) (3*(n+1)+2)
    exact ⟨(signIso G).symm.trans (f.trans (signIso H))⟩
  · rintro ⟨f⟩
    obtain ⟨g⟩ := (iso_iff G H (3*(n+1)+2)).mpr ⟨f⟩
    exact ⟨(signIso G).trans (g.trans (signIso H).symm)⟩

theorem sign_has_edge {n : ℕ} (G : SimpleGraph (Fin (n+1))) :
    ∃ x y, (signGraph G).Adj x y := by
  let e := signIso G
  refine ⟨e.symm (.inl none), e.symm (.inl (some 0)), ?_⟩
  apply e.symm.map_rel_iff.mpr
  trivial

open scoped Classical in
lemma iso_degree {A B : Type*} [Fintype A] [Fintype B]
    (G : SimpleGraph A) (H : SimpleGraph B) (f : G ≃g H) (x : A) :
    G.degree x = H.degree (f x) := by
  classical
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  apply Fintype.card_congr
  exact f.toEquiv.subtypeEquiv (fun y => f.map_rel_iff.symm)

open scoped Classical in
lemma padded_degree_le {n : ℕ} (G : SimpleGraph (Fin (n+1))) (m : ℕ)
    (v : Option (Fin (n+1)) ⊕ Fin m) : (paddedCone G m).degree v ≤ n+1 := by
  classical
  cases v with
  | inr x =>
    have hi : (paddedCone G m).IsIsolated (.inr x) := by
      intro y
      cases y <;> simp [paddedCone]
    simp [hi]
  | inl x =>
    let j : (GraphCone.cone G).neighborSet x → (paddedCone G m).neighborSet (.inl x) :=
      fun v => ⟨.inl v.1, v.2⟩
    have hj : Function.Surjective j := by
      rintro ⟨y, hy⟩
      cases y with
      | inl y => exact ⟨⟨y,hy⟩, rfl⟩
      | inr y => cases hy
    have hc := Fintype.card_le_of_surjective j hj
    rw [SimpleGraph.card_neighborSet_eq_degree, SimpleGraph.card_neighborSet_eq_degree] at hc
    have hlt := (GraphCone.cone G).degree_lt_card_verts x
    simp only [Fintype.card_option, Fintype.card_fin] at hlt
    omega

open scoped Classical in
theorem sign_degree_le {n : ℕ} (G : SimpleGraph (Fin (n+1)))
    (v : Fin (4*(n+1)+3)) : (signGraph G).degree v ≤ n+1 := by
  classical
  rw [iso_degree (signGraph G) (paddedCone G _) (signIso G) v]
  exact padded_degree_le G _ _

instance coneAdjDecidable {A : Type*} (G : SimpleGraph A) [DecidableRel G.Adj] :
    DecidableRel (GraphCone.cone G).Adj := by
  intro x y
  cases x <;> cases y <;> simp [GraphCone.cone] <;> infer_instance

instance paddedConeAdjDecidable (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    DecidableRel (paddedCone G m).Adj := by
  intro x y
  cases x <;> cases y <;> simp [paddedCone] <;> infer_instance

instance signGraphAdjDecidable {n : ℕ} (G : SimpleGraph (Fin (n+1))) [DecidableRel G.Adj] :
    DecidableRel (signGraph G).Adj := by
  intro x y
  exact inferInstanceAs (Decidable ((paddedCone G (3*(n+1)+2)).Adj ((indexEquiv n).symm x) ((indexEquiv n).symm y)))

end GraphIsoResearch.LiftCancellation


/- bundled LiftGeometry -/


/-! The signed complete-graph lift is regular and, under the overlap
hypotheses and with a sign edge, connected. -/

namespace GraphIsoResearch.LiftGeometry

open LiftOverlap

variable {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]

private theorem bool_eq_of_ne_iff {a b c : Bool} (h : (a ≠ b) ↔ (a ≠ c)) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- A lift vertex has exactly one neighbor over each different base vertex. -/
theorem lift_degree (u : Fin N × Bool) : (lift G).degree u = N - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  calc
    ((lift G).neighborFinset u).card =
        ((Finset.univ : Finset (Fin N)).erase u.1).card := by
      apply Finset.card_bij (fun w _ => w.1)
      · intro w hw
        have h := (SimpleGraph.mem_neighborFinset (lift G) u w).mp hw
        change u.1 ≠ w.1 ∧ _ at h
        simp [h.1.symm]
      · intro a ha b hb he
        have h₁ := (SimpleGraph.mem_neighborFinset (lift G) u a).mp ha
        have h₂ := (SimpleGraph.mem_neighborFinset (lift G) u b).mp hb
        change _ ∧ (u.2 ≠ a.2 ↔ G.Adj u.1 a.1) at h₁
        change _ ∧ (u.2 ≠ b.2 ↔ G.Adj u.1 b.1) at h₂
        rw [← he] at h₂
        exact Prod.ext he (bool_eq_of_ne_iff (h₁.2.trans h₂.2.symm))
      · intro w hw
        have hne : w ≠ u.1 := (Finset.mem_erase.mp hw).1
        refine ⟨(w, if G.Adj u.1 w then !u.2 else u.2), ?_, rfl⟩
        apply (SimpleGraph.mem_neighborFinset (lift G) u _).mpr
        change u.1 ≠ w ∧ (u.2 ≠ (if G.Adj u.1 w then !u.2 else u.2) ↔ G.Adj u.1 w)
        refine ⟨hne.symm, ?_⟩
        by_cases he : G.Adj u.1 w <;> cases u.2 <;> simp [he]
    _ = N - 1 := by simp

/-- Sufficient overlap gives a two-edge walk between each pair in one sheet. -/
theorem same_sheet_walk_length_two {d : ℕ} (bound : ∀ u, G.degree u ≤ d)
    (large : 2 * d + 2 < N) (u v : Fin N) (a : Bool) :
    ∃ p : (lift G).Walk (u, a) (v, a), p.length = 2 := by
  have h := same_sheet_bound G bound u v a
  have hp : 0 < (overlap (lift G) (u, a) (v, a)).card := by omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hp
  obtain ⟨hu, hv⟩ := (mem_overlap _).mp hw
  exact ⟨.cons hu hv.symm.toWalk, rfl⟩

theorem same_sheet_reachable {d : ℕ} (bound : ∀ u, G.degree u ≤ d)
    (large : 2 * d + 2 < N) (u v : Fin N) (a : Bool) :
    (lift G).Reachable (u, a) (v, a) := by
  obtain ⟨p, _⟩ := same_sheet_walk_length_two G bound large u v a
  exact ⟨p⟩

/-- Overlap within sheets and one sign edge give a walk of length at most three
between every pair of lift vertices. -/
theorem lift_walk_length_le_three {d : ℕ} (bound : ∀ u, G.degree u ≤ d)
    (large : 2 * d + 2 < N) {x y : Fin N} (edge : G.Adj x y)
    (u v : Fin N × Bool) : ∃ p : (lift G).Walk u v, p.length ≤ 3 := by
  obtain ⟨u, a⟩ := u
  obtain ⟨v, b⟩ := v
  by_cases hab : a = b
  · subst b
    obtain ⟨p, hp⟩ := same_sheet_walk_length_two G bound large u v a
    exact ⟨p, by omega⟩
  by_cases hv : ∃ w, G.Adj v w
  · obtain ⟨w, hw⟩ := hv
    obtain ⟨p, hp⟩ := same_sheet_walk_length_two G bound large u w a
    have hcross : (lift G).Adj (w, a) (v, b) := ⟨hw.ne', ⟨fun _ => hw.symm, fun _ => hab⟩⟩
    exact ⟨p.concat hcross, by rw [SimpleGraph.Walk.length_concat, hp]⟩
  by_cases hu : ∃ w, G.Adj u w
  · obtain ⟨w, hw⟩ := hu
    obtain ⟨p, hp⟩ := same_sheet_walk_length_two G bound large w v b
    have hcross : (lift G).Adj (u, a) (w, b) := ⟨hw.ne, ⟨fun _ => hw, fun _ => hab⟩⟩
    exact ⟨.cons hcross p, by rw [SimpleGraph.Walk.length_cons, hp]⟩
  have hux : u ≠ x := by
    intro h
    subst u
    exact hu ⟨y, edge⟩
  have hyv : y ≠ v := by
    intro h
    subst v
    exact hv ⟨x, edge.symm⟩
  have hu' : (lift G).Adj (u, a) (x, a) :=
    ⟨hux, ⟨fun h => (h rfl).elim, fun h => (hu ⟨x, h⟩).elim⟩⟩
  have hv' : (lift G).Adj (y, b) (v, b) :=
    ⟨hyv, ⟨fun h => (h rfl).elim, fun h => (hv ⟨y, h.symm⟩).elim⟩⟩
  have hxy : (lift G).Adj (x, a) (y, b) :=
    ⟨edge.ne, ⟨fun _ => edge, fun _ => hab⟩⟩
  exact ⟨.cons hu' (.cons hxy hv'.toWalk), le_rfl⟩

omit [DecidableRel G.Adj] in
/-- Opposite copies of the same base vertex have no common neighbor. -/
theorem mates_no_common_neighbor (u : Fin N) {a b : Bool} (hne : a ≠ b)
    (w : Fin N × Bool) : ¬ ((lift G).Adj (u, a) w ∧ (lift G).Adj (u, b) w) := by
  intro h
  have he : (a ≠ w.2) ↔ (b ≠ w.2) := h.1.2.trans h.2.2.symm
  exact hne (bool_eq_of_ne_iff (ne_comm.trans (he.trans ne_comm)))

omit [DecidableRel G.Adj] in
/-- Every walk between opposite copies of a base vertex has at least three edges. -/
theorem mates_walk_length_ge_three (u : Fin N) {a b : Bool} (hne : a ≠ b)
    (p : (lift G).Walk (u, a) (u, b)) : 3 ≤ p.length := by
  by_contra h
  have hshort : p.length = 0 ∨ p.length = 1 ∨ p.length = 2 := by omega
  rcases hshort with hzero | hone | htwo
  · exact hne (congrArg Prod.snd (p.eq_of_length_eq_zero hzero))
  · exact (p.adj_of_length_eq_one hone).1 rfl
  · have hfirst := p.adj_getVert_succ (i := 0) (by omega)
    have hsecond := p.adj_getVert_succ (i := 1) (by omega)
    change (lift G).Adj (p.getVert 1) (p.getVert 2) at hsecond
    rw [← htwo, p.getVert_length] at hsecond
    exact mates_no_common_neighbor G u hne (p.getVert 1)
      ⟨by simpa only [SimpleGraph.Walk.getVert_zero] using hfirst, hsecond.symm⟩

/-- A sign edge connects the two otherwise internally reachable sheets. -/
theorem lift_connected {d : ℕ} (bound : ∀ u, G.degree u ≤ d)
    (large : 2 * d + 2 < N) {x y : Fin N} (edge : G.Adj x y) :
    (lift G).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨(x, false), ?_⟩
  rintro ⟨w, b⟩
  cases b with
  | false => exact same_sheet_reachable G bound large x w false
  | true =>
    have hc : (lift G).Adj (x, false) (y, true) := ⟨edge.ne, by simp [edge]⟩
    exact hc.reachable.trans (same_sheet_reachable G bound large y w true)

end GraphIsoResearch.LiftGeometry


/- bundled LiftParity -/


/-! Once a proposed quotient alignment is fixed, checking all triangles through
one root exactly determines whether its signs can be matched by flipping fibers. -/

namespace GraphIsoResearch.LiftParity

variable {V W : Type*}

/-- The sign sum of a triangle through the root. For undirected signs the
last edge is written in the same orientation as the first. -/
def triangle (sign : V → V → Bool) (root u v : V) : Bool :=
  (sign root u ^^ sign u v) ^^ sign root v

/-- Difference of two edge signs after applying the proposed quotient alignment. -/
def difference (s : V → V → Bool) (t : W → W → Bool) (p : V ≃ W) (u v : V) : Bool :=
  s u v ^^ t (p u) (p v)

private theorem triangle_cancel :
    ∀ a b c a' b' c' : Bool, ((a ^^ b) ^^ c) = ((a' ^^ b') ^^ c') ↔
      (b ^^ b') = ((a ^^ a') ^^ (c ^^ c')) := by decide

private theorem flip_cancel :
    ∀ r u v : Bool, ((r ^^ u) ^^ (r ^^ v)) = (u ^^ v) := by decide

/-- Compare the two signatures on each triangle through the given root.
Repeated vertices are harmless for graph signs, whose diagonal bits are zero.
The forward implication constructs the flip at a vertex from the sign difference
between the root and that vertex. -/
theorem rooted_parity_iff_flip (s : V → V → Bool) (t : W → W → Bool)
    (p : V ≃ W) (root : V) :
    (∀ u v, triangle s root u v = triangle t (p root) (p u) (p v)) ↔
      ∃ flip : V → Bool, ∀ u v, difference s t p u v = (flip u ^^ flip v) := by
  have h (u v : V) :
      triangle s root u v = triangle t (p root) (p u) (p v) ↔
        difference s t p u v = (difference s t p root u ^^ difference s t p root v) :=
    triangle_cancel _ _ _ _ _ _
  constructor
  · intro ht
    exact ⟨difference s t p root, fun u v => (h u v).1 (ht u v)⟩
  · rintro ⟨flip, hf⟩ u v
    apply (h u v).2
    rw [hf u v, hf root u, hf root v, flip_cancel]

/-- The list of pairs tested by the rooted triangle check. -/
def rootPairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).product (List.finRange n)

theorem rootPairs_length (n : ℕ) : (rootPairs n).length = n ^ 2 := by
  calc
    (rootPairs n).length = (List.finRange n).length * (List.finRange n).length :=
      List.length_product _ _
    _ = n ^ 2 := by simp [Nat.pow_succ]

/-- The checker tests at most one triangle parity comparison for each listed pair. -/
def check {n : ℕ} (s t : Fin n → Fin n → Bool) (p : Equiv.Perm (Fin n)) (root : Fin n) : Bool :=
  (rootPairs n).all (fun pair =>
    triangle s root pair.1 pair.2 == triangle t (p root) (p pair.1) (p pair.2))

theorem check_eq_true_iff {n : ℕ} (s t : Fin n → Fin n → Bool)
    (p : Equiv.Perm (Fin n)) (root : Fin n) :
    check s t p root = true ↔ ∃ flip : Fin n → Bool,
      ∀ u v, difference s t p u v = (flip u ^^ flip v) := by
  rw [← rooted_parity_iff_flip s t p root, check, List.all_eq_true]
  constructor
  · intro h u v
    simpa using h (u, v) (List.mem_product.mpr ⟨List.mem_finRange u, List.mem_finRange v⟩)
  · rintro h ⟨u, v⟩ _
    simpa using h u v

end GraphIsoResearch.LiftParity


/- bundled LiftParityIso -/


/-! The rooted parity checker decides whether a specified base permutation lifts
to a graph isomorphism. -/

namespace GraphIsoResearch.LiftParity

open GraphIsoResearch.LiftOverlap

variable {n : ℕ}

private theorem edge_iff_difference :
    ∀ a b x y c d : Bool,
      (((a ^^ x) ≠ (b ^^ y) ↔ d = true) ↔ (a ≠ b ↔ c = true)) ↔
        (c ^^ d) = (x ^^ y) := by decide

private def alignedEquiv (p : Equiv.Perm (Fin n)) (flip : Fin n → Bool) :
    (Fin n × Bool) ≃ (Fin n × Bool) where
  toFun v := (p v.1, v.2 ^^ flip v.1)
  invFun v := (p.symm v.1, v.2 ^^ flip (p.symm v.1))
  left_inv := by rintro ⟨v, b⟩; simp
  right_inv := by rintro ⟨v, b⟩; simp

theorem fiber_xor {G H : SimpleGraph (Fin n)} (p : Equiv.Perm (Fin n))
    (f : lift G ≃g lift H) (covers : ∀ v, (f v).1 = p v.1) (v : Fin n) (b : Bool) :
    (f (v, b)).2 = (b ^^ (f (v, false)).2) := by
  have hne : (f (v, false)).2 ≠ (f (v, true)).2 := by
    intro h
    have eq : f (v, false) = f (v, true) :=
      Prod.ext ((covers (v, false)).trans (covers (v, true)).symm) h
    exact Bool.false_ne_true (congrArg Prod.snd (f.injective eq))
  cases b with
  | false => simp
  | true => cases h₀ : (f (v, false)).2 <;> cases h₁ : (f (v, true)).2 <;> simp_all

/-- Decide whether a proposed permutation of the complete quotient lifts.
The isomorphism may swap the two vertices of each fiber independently. -/
theorem check_eq_true_iff_lift_iso (G H : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel H.Adj] (p : Equiv.Perm (Fin n)) (root : Fin n) :
    check (fun u v => decide (G.Adj u v)) (fun u v => decide (H.Adj u v)) p root = true ↔
      ∃ f : lift G ≃g lift H, ∀ v, (f v).1 = p v.1 := by
  rw [check_eq_true_iff]
  constructor
  · rintro ⟨flip, hf⟩
    refine ⟨{ toEquiv := alignedEquiv p flip, map_rel_iff' := ?_ }, fun _ => rfl⟩
    rintro ⟨u, a⟩ ⟨v, b⟩
    change (p u ≠ p v ∧ ((a ^^ flip u) ≠ (b ^^ flip v) ↔ H.Adj (p u) (p v))) ↔
      (u ≠ v ∧ (a ≠ b ↔ G.Adj u v))
    have h := (edge_iff_difference a b (flip u) (flip v)
      (decide (G.Adj u v)) (decide (H.Adj (p u) (p v)))).2 (hf u v)
    exact and_congr p.injective.ne_iff (by simpa only [decide_eq_true_eq] using h)
  · rintro ⟨f, covers⟩
    let flip v := (f (v, false)).2
    refine ⟨flip, fun u v => ?_⟩
    by_cases huv : u = v
    · subst v
      simp [difference, SimpleGraph.irrefl]
    · have hp : p u ≠ p v := p.injective.ne_iff.2 huv
      have h := f.map_rel_iff (a := (u, false)) (b := (v, false))
      change ((f (u, false)).1 ≠ (f (v, false)).1 ∧
        ((f (u, false)).2 ≠ (f (v, false)).2 ↔ H.Adj (f (u, false)).1 (f (v, false)).1)) ↔
        (u ≠ v ∧ (false ≠ false ↔ G.Adj u v)) at h
      rw [covers (u, false), covers (v, false), fiber_xor p f covers u false,
        fiber_xor p f covers v false] at h
      have hh : (((false ^^ flip u) ≠ (false ^^ flip v) ↔ H.Adj (p u) (p v)) ↔
          (false ≠ false ↔ G.Adj u v)) :=
        ⟨fun adj => (h.mp ⟨hp, adj⟩).2, fun adj => (h.mpr ⟨huv, adj⟩).2⟩
      apply (edge_iff_difference false false (flip u) (flip v)
        (decide (G.Adj u v)) (decide (H.Adj (p u) (p v)))).1
      simpa only [decide_eq_true_eq] using hh

end GraphIsoResearch.LiftParity


/- bundled CompleteLift -/





/-! Arbitrary nonempty graphs embed into uncolored connected regular two-sheet
lifts of complete graphs. The number of lift vertices is linear in the input order. -/

namespace GraphIsoResearch.CompleteLift

open LiftCancellation LiftOverlap LiftGeometry
open scoped Classical

def encode {n : ℕ} (G : SimpleGraph (Fin (n+1))) := lift (signGraph G)

theorem encode_order (n : ℕ) :
    Fintype.card (Fin (4*(n+1)+3) × Bool) = 8*(n+1)+6 := by
  simp
  omega

private theorem signBound {n : ℕ} (G : SimpleGraph (Fin (n+1))) [DecidableRel (signGraph G).Adj]
    (u : Fin (4*(n+1)+3)) : (signGraph G).degree u ≤ n+1 := by
  convert! sign_degree_le G u using 1
  congr 1
  apply Subsingleton.elim

theorem encode_iso_iff {n m : ℕ} (G : SimpleGraph (Fin (n+1))) (H : SimpleGraph (Fin (m+1))) :
    Nonempty (encode G ≃g encode H) ↔ Nonempty (G ≃g H) := by
  by_cases h : n = m
  · subst m
    classical
    exact (lift_iso_iff (signBound G) (signBound H) (by omega)).trans
      (sign_iso_iff G H)
  · constructor
    · rintro ⟨f⟩
      have hc := Fintype.card_congr f.toEquiv
      rw [encode_order, encode_order] at hc
      omega
    · rintro ⟨f⟩
      have hc := Fintype.card_congr f.toEquiv
      simp at hc
      contradiction

theorem encode_connected {n : ℕ} (G : SimpleGraph (Fin (n+1))) : (encode G).Connected := by
  classical
  obtain ⟨x, y, edge⟩ := sign_has_edge G
  exact lift_connected _ (signBound G) (by omega) edge

theorem encode_degree {n : ℕ} (G : SimpleGraph (Fin (n+1))) (u : Fin (4*(n+1)+3) × Bool) :
    (encode G).degree u = 4*(n+1)+2 := by
  classical
  unfold encode
  convert! lift_degree (signGraph G) u using 1
  congr 1
  apply Subsingleton.elim

theorem encode_walk_length {n : ℕ} (G : SimpleGraph (Fin (n+1))) (u v : Fin (4*(n+1)+3) × Bool) :
    ∃ p : (encode G).Walk u v, p.length ≤ 3 := by
  classical
  obtain ⟨x, y, edge⟩ := sign_has_edge G
  exact lift_walk_length_le_three _ (signBound G) (by omega) edge u v

/-- A polynomial number of parity checks verifies each proposed permutation.
Finding a permutation that passes is equivalent to the original graph question. -/
theorem iso_iff_passing_alignment {n : ℕ} (G H : SimpleGraph (Fin (n+1)))
    [DecidableRel G.Adj] [DecidableRel H.Adj] (root : Fin (4*(n+1)+3)) :
    Nonempty (G ≃g H) ↔ ∃ p, LiftParity.check
      (fun i j => decide ((signGraph G).Adj i j))
      (fun i j => decide ((signGraph H).Adj i j)) p root = true := by
  constructor
  · intro h
    obtain ⟨e⟩ := (sign_iso_iff G H).2 h
    refine ⟨e.toEquiv, (LiftParity.check_eq_true_iff_lift_iso _ _ _ _).2 ?_⟩
    exact ⟨liftIso e, fun _ => rfl⟩
  · rintro ⟨p, hp⟩
    obtain ⟨f, _⟩ := (LiftParity.check_eq_true_iff_lift_iso _ _ _ _).1 hp
    exact (encode_iso_iff G H).1 ⟨f⟩

/-- One extra cone gives a uniform embedding including order zero. -/
def inputCone {n : ℕ} (G : SimpleGraph (Fin n)) : SimpleGraph (Fin (n+1)) :=
  (GraphCone.cone G).comap (finSuccEquiv n)

def embed {n : ℕ} (G : SimpleGraph (Fin n)) := encode (inputCone G)

theorem embed_iso_iff {n m : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)) :
    Nonempty (embed G ≃g embed H) ↔ Nonempty (G ≃g H) := by
  let g : inputCone G ≃g GraphCone.cone G := SimpleGraph.Iso.comap _ _
  let h : inputCone H ≃g GraphCone.cone H := SimpleGraph.Iso.comap _ _
  rw [embed, embed, encode_iso_iff, ← GraphCone.cone_iso_iff G H]
  exact ⟨fun ⟨f⟩ => ⟨g.symm.trans (f.trans h)⟩, fun ⟨f⟩ => ⟨g.trans (f.trans h.symm)⟩⟩

open OMA.S_wpc_graph_isomorphism_in_p

/-- Flatten the two sheets into the exact vertex type expected by the decision problem. -/
def enumerate (n : ℕ) : Fin (4*(n+1)+3) × Bool ≃ Fin ((4*(n+1)+3)*2) :=
  ((Equiv.refl _).prodCongr finTwoEquiv.symm).trans finProdFinEquiv

def query (G : FiniteGraph) : FiniteGraph :=
  ⟨(4*(G.n+1)+3)*2, (embed G.graph).comap (enumerate G.n).symm⟩

theorem query_correct (G H : FiniteGraph) :
    isIsomorphic (query G, query H) = isIsomorphic (G, H) := by
  let g : (query G).graph ≃g embed G.graph := SimpleGraph.Iso.comap _ _
  let h : (query H).graph ≃g embed H.graph := SimpleGraph.Iso.comap _ _
  have eqv : Nonempty ((query G).graph ≃g (query H).graph) ↔ Nonempty (G.graph ≃g H.graph) :=
    (show Nonempty ((query G).graph ≃g (query H).graph) ↔ Nonempty (embed G.graph ≃g embed H.graph)
      from ⟨fun ⟨f⟩ => ⟨g.symm.trans (f.trans h)⟩, fun ⟨f⟩ => ⟨g.trans (f.trans h.symm)⟩⟩).trans
      (embed_iso_iff _ _)
  simpa only [isIsomorphic] using decide_eq_decide.mpr eqv

end GraphIsoResearch.CompleteLift


/- bundled LiftBitLayout -/


/-! The bitstream formula for the two-cone signed complete lift. -/
namespace GraphIsoResearch.LiftBitLayout

open GraphIsoResearch.CompleteLift LiftCancellation LiftOverlap
open OMA.S_wpc_graph_isomorphism_in_p
open scoped Classical

private theorem ofFn_row_major {n : ℕ} (f : Fin n → Fin n → Bool) :
    List.ofFn (fun k : Fin (n*n) =>
      f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) =
      (List.finRange n).flatMap (fun i => (List.finRange n).map (f i)) := by
  rw [List.ofFn_mul, List.flatMap_def]
  simp only [List.finRange, List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have h : (⟨(i : ℕ) * n + (j : ℕ), by
      calc
        (i : ℕ) * n + (j : ℕ) < ((i : ℕ) + 1) * n := by
          rw [Nat.add_mul, Nat.one_mul]
          exact Nat.add_lt_add_left j.isLt _
        _ ≤ n * n := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)⟩ : Fin (n*n)) =
      finProdFinEquiv (i, j) := by
    apply Fin.ext
    change (i : ℕ) * n + (j : ℕ) = (j : ℕ) + n * (i : ℕ)
    ac_rfl
  simp only [h, Equiv.symm_apply_apply, Function.comp_apply]

/-- Reading a valid row-major bit offset gives the corresponding adjacency. -/
theorem source_bit (g : FiniteGraph) (i j : Fin g.n) :
    (adjBits g)[(i : ℕ) * g.n + (j : ℕ)]? = some (decide (g.graph.Adj i j)) := by
  classical
  unfold adjBits
  rw [← ofFn_row_major, List.getElem?_ofFn]
  have h : (i : ℕ) * g.n + (j : ℕ) = (finProdFinEquiv (i, j) : Fin (g.n*g.n)).val := by
    change _ = (j : ℕ) + g.n * (i : ℕ)
    ac_rfl
  rw [h, dif_pos (finProdFinEquiv (i, j) : Fin (g.n*g.n)).isLt]
  simp only [Fin.eta, Equiv.symm_apply_apply]

/-- Sign on the base index pair: first the two cone vertices, then the source
vertices, followed by isolated padding. -/
def signBit (n : ℕ) (bits : List Bool) (u v : ℕ) : Bool :=
  if n + 2 ≤ u ∨ n + 2 ≤ v then false
  else if u < 2 ∨ v < 2 then decide (u ≠ v)
  else (bits[(u - 2) * n + (v - 2)]?).getD false

/-- A bit of the output adjacency matrix in flattened numeric order. -/
def liftBit (n : ℕ) (bits : List Bool) (r c : ℕ) : Bool :=
  decide (r / 2 ≠ c / 2) &&
    (decide (r % 2 ≠ c % 2) == signBit n bits (r / 2) (c / 2))

private abbrev Base (n : ℕ) := Fin (4*(n+1)+3)
private abbrev CorePadding (n : ℕ) := Option (Fin (n+1)) ⊕ Fin (3*(n+1)+2)

private def outer (n : ℕ) : Base n := indexEquiv n (.inl none)
private def inner (n : ℕ) : Base n := indexEquiv n (.inl (some ((finSuccEquiv n).symm none)))
private def old {n : ℕ} (i : Fin n) : Base n :=
  indexEquiv n (.inl (some ((finSuccEquiv n).symm (some i))))
private def padding {n : ℕ} (j : Fin (3*(n+1)+2)) : Base n := indexEquiv n (.inr j)

private theorem cast_fin_val {a b : ℕ} (h : a = b) (i : Fin a) :
    (cast (congrArg Fin h) i).val = i.val := by
  subst b
  rfl

private theorem left_val (n : ℕ) (v : Option (Fin (n+1))) :
    (indexEquiv n (.inl v)).val = ((finSuccEquiv (n+1)).symm v).val := by
  have h : n + 1 + 1 + (3*(n+1)+2) = 4*(n+1)+3 := by omega
  simpa [indexEquiv] using
    cast_fin_val h (Fin.castAdd (3*(n+1)+2) ((finSuccEquiv (n+1)).symm v))

private theorem outer_val (n : ℕ) : (outer n).val = 0 := by
  simp [outer, left_val]

private theorem inner_val (n : ℕ) : (inner n).val = 1 := by
  simp [inner, left_val]

private theorem old_val {n : ℕ} (i : Fin n) : (old i).val = i.val + 2 := by
  simp [old, left_val, Nat.add_assoc]

private theorem padding_val {n : ℕ} (i : Fin (3*(n+1)+2)) :
    (padding i).val = n + 2 + i.val := by
  have h : n + 1 + 1 + (3*(n+1)+2) = 4*(n+1)+3 := by omega
  simpa [padding, indexEquiv, Nat.add_assoc] using
    cast_fin_val h (Fin.natAdd (n+1+1) i)

private theorem all_base {n : ℕ} {P : Base n → Prop}
    (h₀ : P (outer n)) (h₁ : P (inner n)) (hOld : ∀ i, P (old i))
    (hPad : ∀ i, P (padding i)) (u : Base n) : P u := by
  obtain ⟨v, rfl⟩ := (indexEquiv n).surjective u
  rcases v with (a | j)
  · cases a with
    | none => exact h₀
    | some i =>
      obtain ⟨op, rfl⟩ := (finSuccEquiv n).symm.surjective i
      rcases op with (_ | v)
      · exact h₁
      · exact hOld v
  · exact hPad j

private theorem sign_comap (g : FiniteGraph) (u v : CorePadding g.n) :
    (signGraph (inputCone g.graph)).Adj (indexEquiv g.n u) (indexEquiv g.n v) ↔
      (paddedCone (inputCone g.graph) (3*(g.n+1)+2)).Adj u v := by
  simp [signGraph, SimpleGraph.comap_adj]

theorem sign_bit (g : FiniteGraph) (u v : Base g.n) :
    signBit g.n (adjBits g) u.val v.val =
      decide ((signGraph (inputCone g.graph)).Adj u v) := by
  classical
  have old_lt : ∀ i : Fin g.n, ¬ g.n ≤ i.val := fun i => Nat.not_le.mpr i.isLt
  induction u using all_base <;> induction v using all_base <;>
    simp only [outer_val, inner_val, old_val, padding_val] <;>
    simp only [outer, inner, old, padding, sign_comap] <;>
    simp [signBit, source_bit, paddedCone, inputCone, GraphCone.cone, old_lt]

private theorem enumerate_val (n : ℕ) (u : Base n) (b : Bool) :
    ((enumerate n) (u, b)).val = 2 * u.val + b.toNat := by
  cases b <;> simp [enumerate, finProdFinEquiv, finTwoEquiv, Nat.add_comm]

private theorem enumerate_div (n : ℕ) (u : Base n) (b : Bool) :
    ((enumerate n) (u, b)).val / 2 = u.val := by
  rw [enumerate_val]
  cases b with
  | false =>
    change (2 * u.val + 0) / 2 = u.val
    omega
  | true =>
    change (2 * u.val + 1) / 2 = u.val
    omega

private theorem enumerate_mod (n : ℕ) (u : Base n) (b : Bool) :
    ((enumerate n) (u, b)).val % 2 = b.toNat := by
  rw [enumerate_val]
  cases b <;> simp

/-- The numeric formula computes the adjacency bit of the checked lift. -/
theorem query_bit (g : FiniteGraph) (r c : Fin (query g).n) :
    liftBit g.n (adjBits g) r.val c.val = decide ((query g).graph.Adj r c) := by
  classical
  obtain ⟨⟨u, b⟩, rfl⟩ := (enumerate g.n).surjective r
  obtain ⟨⟨v, e⟩, rfl⟩ := (enumerate g.n).surjective c
  unfold liftBit
  rw [enumerate_div, enumerate_div, enumerate_mod, enumerate_mod, sign_bit]
  have he : (query g).graph.Adj (enumerate g.n (u, b)) (enumerate g.n (v, e)) ↔
      u ≠ v ∧ (b ≠ e ↔ (signGraph (inputCone g.graph)).Adj u v) := by
    simp [query, embed, encode, lift, SimpleGraph.comap_adj]
  have hb : decide ((query g).graph.Adj (enumerate g.n (u, b)) (enumerate g.n (v, e))) =
      decide (u ≠ v ∧ (b ≠ e ↔ (signGraph (inputCone g.graph)).Adj u v)) :=
    decide_eq_decide.mpr he
  rw [hb, Bool.decide_and]
  have hne : decide (u.val ≠ v.val) = decide (u ≠ v) :=
    decide_eq_decide.mpr (not_congr Fin.val_inj)
  rw [hne]
  cases b <;> cases e <;> simp

/-- At order zero the only sign edge joins the two cone vertices. -/
theorem zero_signBit (bits : List Bool) (u v : ℕ) :
    signBit 0 bits u v = decide (u < 2 ∧ v < 2 ∧ u ≠ v) := by
  by_cases hu : u < 2 <;> by_cases hv : v < 2 <;>
    simp [signBit, hu, hv, not_le.mpr, le_of_not_gt]

theorem zero_query_order (g : FiniteGraph) (h : g.n = 0) : (query g).n = 14 := by
  simp [query, h]

end GraphIsoResearch.LiftBitLayout


/- bundled LiftMarkedRow -/

/-! Streaming preparation of one row of the signed base graph. -/
namespace GraphIsoResearch.LiftMarkedRow

open GraphIsoResearch.LiftBitLayout
open OMA.S_wpc_graph_isomorphism_in_p
open scoped Classical

/-- Read a source row from the original matrix when the base row is original. -/
def sourceRow (n : ℕ) (bits : List Bool) (u : ℕ) : List Bool :=
  (bits.drop ((u - 2) * n)).take n

private theorem sourceRow_end_le {n u : ℕ} (hu : u < n + 2) :
    (u - 2) * n + n ≤ n * n := by
  by_cases hz : n = 0
  · simp [hz]
  · have h : u - 2 + 1 ≤ n := by omega
    simpa [Nat.add_mul] using Nat.mul_le_mul_right n h

theorem sourceRow_length (n : ℕ) (bits : List Bool) (u : ℕ)
    (hbits : bits.length = n*n) (hu : u < n + 2) :
    (sourceRow n bits u).length = n := by
  unfold sourceRow
  apply List.length_take_of_le
  rw [List.length_drop, hbits]
  have := sourceRow_end_le hu
  omega

theorem original_sourceRow_get (g : FiniteGraph) (i j : Fin g.n) :
    (sourceRow g.n (adjBits g) (i.val + 2))[j.val]? =
      some (decide (g.graph.Adj i j)) := by
  classical
  rw [sourceRow, List.getElem?_take_of_lt j.isLt, List.getElem?_drop]
  simpa using source_bit g i j

private def rawRow (n u : ℕ) (row : List Bool) : List Bool :=
  if u < 2 then
    List.replicate (n + 2) true ++ List.replicate (3*n + 5) false
  else if u < n + 2 then
    (List.replicate 2 true ++ row) ++ List.replicate (3*n + 5) false
  else
    List.replicate (4*(n+1)+3) false

/-- Emit an absent sign at exactly the diagonal position. -/
def markAt : ℕ → List Bool → List (Option Bool)
  | _, [] => []
  | 0, _ :: xs => none :: xs.map some
  | k+1, x :: xs => some x :: markAt k xs

theorem markAt_length (u : ℕ) (xs : List Bool) :
    (markAt u xs).length = xs.length := by
  induction xs generalizing u with
  | nil => simp [markAt]
  | cons x xs ih => cases u <;> simp [markAt, ih]

theorem markAt_get (u v : ℕ) (xs : List Bool) :
    (markAt u xs)[v]? = (xs[v]?).map (fun s => if u = v then none else some s) := by
  induction xs generalizing u v with
  | nil => simp [markAt]
  | cons x xs ih => cases u <;> cases v <;> simp [markAt, ih]

/-- Make one marked row from a supplied original row.
Cone and padding rows do not use the supplied bits. -/
def markedRow (n u : ℕ) (row : List Bool) : List (Option Bool) :=
  markAt u (rawRow n u row)

theorem markedRow_cone (n u : ℕ) (row : List Bool) (hu : u < 2) :
    markedRow n u row =
      markAt u (List.replicate (n + 2) true ++ List.replicate (3*n + 5) false) := by
  simp [markedRow, rawRow, hu]

theorem markedRow_source (n u : ℕ) (row : List Bool) (hu : 2 ≤ u) (hcore : u < n + 2) :
    markedRow n u row =
      markAt u ((List.replicate 2 true ++ row) ++ List.replicate (3*n + 5) false) := by
  simp [markedRow, rawRow, Nat.not_lt.mpr hu, hcore]

theorem markedRow_padding (n u : ℕ) (row : List Bool) (hu : n + 2 ≤ u) :
    markedRow n u row = markAt u (List.replicate (4*(n+1)+3) false) := by
  have h : ¬ u < 2 := by omega
  simp [markedRow, rawRow, h, Nat.not_lt.mpr hu]

private theorem rawRow_length (n u : ℕ) (row : List Bool)
    (hrow : 2 ≤ u → u < n + 2 → row.length = n) :
    (rawRow n u row).length = 4*(n+1)+3 := by
  unfold rawRow
  split
  · simp
    omega
  · rename_i hspecial
    split
    · rename_i hu
      simp [hrow (by omega) hu]
      omega
    · simp

/-- The emitted row has the full padded width. Only original rows need source bits. -/
theorem markedRow_length (n u : ℕ) (row : List Bool)
    (hrow : 2 ≤ u → u < n + 2 → row.length = n) :
    (markedRow n u row).length = 4*(n+1)+3 := by
  rw [markedRow, markAt_length, rawRow_length n u row hrow]

private theorem appendPadding_get (n u v : ℕ) (bits core : List Bool)
    (hlen : core.length = n + 2) (hv : v < 4*(n+1)+3)
    (hcore : v < n + 2 → core[v]? = some (signBit n bits u v)) :
    (core ++ List.replicate (3*n + 5) false)[v]? = some (signBit n bits u v) := by
  by_cases hvcore : v < n + 2
  · rw [List.getElem?_append_left (by rwa [hlen])]
    exact hcore hvcore
  · rw [List.getElem?_append_right (by rw [hlen]; omega), hlen]
    rw [List.getElem?_replicate_of_lt (by omega)]
    simp [signBit, show n + 2 ≤ v by omega]

private theorem rawRow_get_ne (n u v : ℕ) (bits : List Bool)
    (hbits : bits.length = n*n) (hv : v < 4*(n+1)+3) (hne : u ≠ v) :
    (rawRow n u (sourceRow n bits u))[v]? = some (signBit n bits u v) := by
  unfold rawRow
  split
  · rename_i hu
    apply appendPadding_get n u v bits _ (by simp) hv
    intro hvcore
    rw [List.getElem?_replicate_of_lt hvcore]
    simp [signBit, hu, hne, Nat.not_le.mpr hvcore, show ¬ n + 2 ≤ u by omega]
  · rename_i hu
    split
    · rename_i hucore
      have hrow := sourceRow_length n bits u hbits hucore
      apply appendPadding_get n u v bits _ (by
        simp only [List.length_append, List.length_replicate, hrow]
        omega) hv
      intro hvcore
      by_cases hspecial : v < 2
      · rw [List.getElem?_append_left (by simpa using hspecial),
          List.getElem?_replicate_of_lt hspecial]
        simp [signBit, Nat.not_le.mpr hucore, Nat.not_le.mpr hvcore, hspecial, hne]
      · rw [List.getElem?_append_right (by simp; omega), List.length_replicate]
        have hj : v - 2 < n := by omega
        rw [sourceRow, List.getElem?_take_of_lt hj, List.getElem?_drop]
        have hidx : (u - 2) * n + (v - 2) < bits.length := by
          rw [hbits]
          exact (Nat.add_lt_add_left hj _).trans_le (sourceRow_end_le hucore)
        rw [List.getElem?_eq_getElem hidx]
        simp [signBit, Nat.not_le.mpr hucore, Nat.not_le.mpr hvcore, hu, hspecial, hidx]
    · rename_i hucore
      rw [List.getElem?_replicate_of_lt hv]
      simp [signBit, Nat.le_of_not_gt hucore]

/-- The diagonal is absent. Every other entry is precisely the sign bit used
by the checked numeric lift. -/
theorem markedRow_get (n u v : ℕ) (bits : List Bool) (hbits : bits.length = n*n)
    (hv : v < 4*(n+1)+3) :
    (markedRow n u (sourceRow n bits u))[v]? =
      some (if u = v then none else some (signBit n bits u v)) := by
  rw [markedRow, markAt_get]
  by_cases h : u = v
  · rw [if_pos h, List.getElem?_eq_getElem (by
      rw [rawRow_length n u _ (fun _ hu => sourceRow_length n bits u hbits hu)]
      exact hv)]
    simp [h]
  · rw [rawRow_get_ne n u v bits hbits hv h]
    rfl

theorem markedRow_eq (n u : ℕ) (bits : List Bool) (hbits : bits.length = n*n) :
    markedRow n u (sourceRow n bits u) =
      (List.range (4*(n+1)+3)).map (fun v =>
        if u = v then none else some (signBit n bits u v)) := by
  apply List.ext_getElem?
  intro v
  rw [List.getElem?_map]
  by_cases hv : v < 4*(n+1)+3
  · rw [markedRow_get n u v bits hbits hv, List.getElem?_range hv]
    rfl
  · rw [List.getElem?_eq_none (by
      rw [markedRow_length n u _ (fun _ hu => sourceRow_length n bits u hbits hu)]
      exact Nat.le_of_not_gt hv)]
    rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hv)]
    rfl

theorem graph_markedRow_get (g : FiniteGraph) (u v : ℕ) (hv : v < 4*(g.n+1)+3) :
    (markedRow g.n u (sourceRow g.n (adjBits g) u))[v]? =
      some (if u = v then none else some (signBit g.n (adjBits g) u v)) :=
  markedRow_get g.n u v (adjBits g) (by simpa [pow_two] using adjBits_length g) hv

/-- At order zero no source row is read, even if arbitrary bits are supplied. -/
theorem markedRow_zero_no_source (u : ℕ) (row : List Bool) :
    markedRow 0 u row = markedRow 0 u [] := by
  unfold markedRow rawRow
  by_cases hu : u < 2 <;> simp [hu]

end GraphIsoResearch.LiftMarkedRow


/- bundled LiftCellSchedule -/


namespace GraphIsoResearch.LiftCellSchedule

open LiftCellMachine LiftMarkedRow

/-- An absent entry reads the next source bit. A present entry supplies a fixed sign. -/
def rowPlan (n u : ℕ) : List (Option Bool) :=
  if u < 2 then
    (List.replicate (n+2) (some true)) ++ List.replicate (3*n+5) (some false)
  else if u < n+2 then
    [some true, some true] ++ List.replicate n none ++ List.replicate (3*n+5) (some false)
  else List.replicate (4*(n+1)+3) (some false)

def ordinary : Option Bool → Instruction
  | none => .read
  | some b => .constant b

/-- Marking a diagonal read preserves consumption of the original diagonal bit. -/
def schedule : ℕ → List (Option Bool) → List Instruction
  | _, [] => []
  | 0, x::xs => .diagonal x.isNone :: xs.map ordinary
  | k+1, x::xs => ordinary x :: schedule k xs

private def fill : List (Option Bool) → List Bool → List Bool × List Bool
  | [], rest => ([], rest)
  | x::xs, rest =>
    let bit := x.getD (rest.headD false)
    let more := fill xs (if x.isNone then rest.tail else rest)
    (bit::more.1, more.2)

private theorem ordinary_run (plan : List (Option Bool)) (rest : List Bool) :
    evaluate (plan.map ordinary) rest = ((fill plan rest).1.map some, (fill plan rest).2) := by
  induction plan generalizing rest with
  | nil => rfl
  | cons x xs ih => cases x <;> cases rest <;> simp [evaluate, ordinary, fill, ih]

private theorem schedule_run (k : ℕ) (plan : List (Option Bool)) (rest : List Bool) :
    evaluate (schedule k plan) rest = (markAt k (fill plan rest).1, (fill plan rest).2) := by
  induction plan generalizing k rest with
  | nil => cases k <;> rfl
  | cons x xs ih =>
    cases k <;> cases x <;> cases rest <;>
      simp [schedule, evaluate, ordinary, fill, markAt, ordinary_run, ih]

private theorem fill_known (xs : List Bool) (tail : List (Option Bool)) (rest : List Bool) :
    fill (xs.map some ++ tail) rest = (xs ++ (fill tail rest).1, (fill tail rest).2) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [fill, ih]

private theorem fill_read (xs : List Bool) (tail : List (Option Bool)) (rest : List Bool) :
    fill (List.replicate xs.length none ++ tail) (xs ++ rest) =
      (xs ++ (fill tail rest).1, (fill tail rest).2) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.replicate_succ, fill, ih]

private theorem fill_rep (k : ℕ) (b : Bool) (tail : List (Option Bool)) (rest : List Bool) :
    fill (List.replicate k (some b) ++ tail) rest =
      (List.replicate k b ++ (fill tail rest).1, (fill tail rest).2) := by
  simpa using fill_known (List.replicate k b) tail rest

/-- The row instructions run on the unmodified source bits and leave precisely
the suffix after the row. Cone and padding rows consume no input. -/
theorem row_run (n u : ℕ) (row rest : List Bool)
    (width : 2 ≤ u → u < n+2 → row.length = n) :
    evaluate (schedule u (rowPlan n u)) (if 2 ≤ u ∧ u < n+2 then row ++ rest else rest) =
      (markedRow n u row, rest) := by
  rw [schedule_run]
  have rep (k : ℕ) (b : Bool) : fill (List.replicate k (some b)) rest =
      (List.replicate k b, rest) := by simpa [fill] using fill_rep k b [] rest
  by_cases cone : u < 2
  · have out : ¬(2 ≤ u ∧ u < n+2) := by omega
    simp [rowPlan, cone, out, fill_rep, rep, markedRow_cone n u row cone]
  · have lo : 2 ≤ u := by omega
    by_cases core : u < n+2
    · have hr := fill_read row (List.replicate (3*n+5) (some false)) rest
      rw [width lo core] at hr
      simp [rowPlan, cone, lo, core, fill, hr, rep, markedRow_source n u row lo core]
    · simp [rowPlan, cone, core, rep, markedRow_padding n u row (by omega)]

theorem schedule_length (k : ℕ) (plan : List (Option Bool)) :
    (schedule k plan).length = plan.length := by
  induction plan generalizing k with
  | nil => cases k <;> rfl
  | cons x xs ih => cases k <;> simp [schedule, ih]

theorem rowPlan_length (n u : ℕ) : (rowPlan n u).length = 4*(n+1)+3 := by
  unfold rowPlan
  split
  · simp; omega
  · split
    · simp; omega
    · simp

/-- One entire base row runs in the cell machine with one transition per
column and a final halt. Both layer outputs and the unread suffix are exact. -/
theorem machine_row (n u : ℕ) (row rest low high : List Bool)
    (width : 2 ≤ u → u < n+2 → row.length = n) :
    (flip Option.bind machine.step)^[4*(n+1)+4]
      (some (scanning (schedule u (rowPlan n u))
        (if 2 ≤ u ∧ u < n+2 then row ++ rest else rest) low high)) =
      some (stopped rest
        ((LiftRowMachine.expand false (markedRow n u row)).reverse ++ low)
        ((LiftRowMachine.expand true (markedRow n u row)).reverse ++ high)) := by
  simpa only [row_run n u row rest width, schedule_length, rowPlan_length,
    Nat.add_assoc, Nat.reduceAdd] using run_scanning (schedule u (rowPlan n u))
      (if 2 ≤ u ∧ u < n+2 then row ++ rest else rest) low high

/-- Total transition count of the cell evaluator over every row of both
graphs. The bound concerns these scans, excluding scheduling and framing. -/
theorem pair_scan_clock (g h : OMA.S_wpc_graph_isomorphism_in_p.FiniteGraph) :
    (4*(g.n+1)+3)*(4*(g.n+1)+4) + (4*(h.n+1)+3)*(4*(h.n+1)+4) ≤
      76 * (OMA.S_wpc_graph_isomorphism_in_p.encodeGraphPair (g,h)).length := by
  have cost (n : ℕ) : (4*(n+1)+3)*(4*(n+1)+4) ≤ 76*n^2+56 := by
    cases n with
    | zero => decide
    | succ n => ring_nf; omega
  have := cost g.n
  have := cost h.n
  simp only [OMA.S_wpc_graph_isomorphism_in_p.encodeGraphPair_length]
  omega

end GraphIsoResearch.LiftCellSchedule


/- bundled LiftCellWorkspace -/


namespace GraphIsoResearch.LiftCellWorkspace

open GraphIsomorphismResearch.MachineSimulation
open Turing.TM2 LiftCellMachine LiftCellSchedule

/-- Local stacks are included as the left summand. Right-summand stacks hold
live row counters, input framing state, and the accumulated output. -/
def Alphabet {K E : Type} (A : K → Type) (B : E → Type) : K ⊕ E → Type
  | .inl k => A k
  | .inr e => B e

def pack {K E : Type} {A : K → Type} {B : E → Type}
    (localStacks : ∀ k, List (A k)) (saved : ∀ e, List (B e)) :
    ∀ k, List (Alphabet A B k)
  | .inl k => localStacks k
  | .inr e => saved e

/-- Compile a subroutine with a live return label. Its instructions never
touch the saved stacks. -/
def frame {K E L R S : Type} [DecidableEq K] [DecidableEq E] {A : K → Type}
    (B : E → Type) (saved : ∀ e, List (B e)) (ret : R) :
    Context A (Alphabet A B) L (L ⊕ R) S S where
  stack := Function.Embedding.inl
  symbol := fun _ => Equiv.refl _
  label := Function.Embedding.inl
  reg := id
  read := id
  write := fun _ s => s
  read_reg := fun _ => rfl
  write_reg := fun _ _ => rfl
  embedStacks := fun localStacks => pack localStacks saved
  lookup := by
    intro s k
    change s k = (s k).map id
    rw (config := {transparency := .default}) [List.map_id]
  update := by
    intro s k xs
    change pack (Function.update s k xs) saved = Function.update (pack s saved) (Sum.inl k) (xs.map id)
    rw (config := {transparency := .default}) [List.map_id]
    funext j
    cases j with
    | inl k' =>
      by_cases h : k' = k
      · subst k'; simp [Function.update, pack]; rfl
      · simp [Function.update, pack, h]; rfl
    | inr e => simp [Function.update, pack]; rfl
  finish := some (.inr ret)

/-- Caller data do not occur in the executable instructions. -/
theorem compile_independent {K E L R S : Type} [DecidableEq K] [DecidableEq E]
    {A : K → Type} {B : E → Type} (s t : ∀ e, List (B e)) (r : R) (q : Stmt A L S) :
    (frame B s r).compile q = (frame B t r).compile q := by
  induction q <;> simp_all [Context.compile, frame] <;> rfl

/-- Execute the row evaluator inside a larger finite controller. The embedded
halt jumps to the caller's return label with both layer buffers filled, and
the saved stacks retain their original contents for the next phase. -/
theorem call_row {E R : Type} [DecidableEq E] (B : E → Type)
    (saved : ∀ e, List (B e)) (ret : R)
    (caller : machine.Λ ⊕ R → Stmt (Alphabet machine.Γ B) (machine.Λ ⊕ R) machine.σ)
    (code : ∀ l, caller (.inl l) = (frame B (fun _ => []) ret).compile (machine.m l))
    (n u : ℕ) (row rest low high : List Bool)
    (width : 2 ≤ u → u < n+2 → row.length = n) :
    let c : Context machine.Γ (Alphabet machine.Γ B) machine.Λ (machine.Λ ⊕ R)
        machine.σ machine.σ := frame B saved ret
    (flip Option.bind (step caller))^[4*(n+1)+4]
      (some (c.cfg (scanning (schedule u (rowPlan n u))
        (if 2 ≤ u ∧ u < n+2 then row ++ rest else rest) low high))) =
      some (c.cfg (stopped rest
        ((LiftRowMachine.expand false (LiftMarkedRow.markedRow n u row)).reverse ++ low)
        ((LiftRowMachine.expand true (LiftMarkedRow.markedRow n u row)).reverse ++ high))) := by
  dsimp only
  let c : Context machine.Γ (Alphabet machine.Γ B) machine.Λ (machine.Λ ⊕ R)
        machine.σ machine.σ := frame B saved ret
  have hc (l) : caller (c.label l) = c.compile (machine.m l) :=
    (code l).trans (compile_independent _ _ _ _)
  exact iterate_some c.cfg (fun {_ _} h => c.simulate_step hc h) _
    (machine_row n u row rest low high width)

end GraphIsoResearch.LiftCellWorkspace


/- bundled MachinePairMap -/


/-! A pair driver uses two label copies of a given word transformer. Both
copies operate on the same local stacks. The caller's saved input and output
buffers remain live throughout each call. -/

namespace GraphIsoResearch.MachinePairMap

open Turing Turing.TM2 StateTransition
open GraphIsomorphismResearch.MachineSimulation
open GraphIsoResearch.LiftCellWorkspace (Alphabet pack)

variable {E R : Type} [DecidableEq E]

/-- Double the local labels so the two calls can return to different places. -/
abbrev Label (M : FinTM2) (R : Type) := (Bool × M.Λ) ⊕ R

/-- The second component is available to the caller between calls. -/
abbrev Reg (M : FinTM2) := M.σ × Option Bool

variable (M : FinTM2) (B : E → Type)

private def label (pass : Bool) : M.Λ ↪ Label M R where
  toFun l := .inl (pass, l)
  inj' := fun _ _ h => congrArg Prod.snd (Sum.inl.inj h)

/-- A call uses the left stack bank and leaves each right stack intact. -/
def context (saved : ∀ e, List (B e)) (pass : Bool) (ret : R) :
    Context M.Γ (Alphabet M.Γ B) M.Λ (Label M R) M.σ (Reg M) where
  stack := Function.Embedding.inl
  symbol := fun _ => Equiv.refl _
  label := label M pass
  reg := fun s => (s, none)
  read := Prod.fst
  write := fun _ s => (s, none)
  read_reg := fun _ => rfl
  write_reg := fun _ _ => rfl
  embedStacks := fun s => pack s saved
  lookup := (GraphIsoResearch.LiftCellWorkspace.frame (L := M.Λ) (S := M.σ) B saved ret).lookup
  update := (GraphIsoResearch.LiftCellWorkspace.frame (L := M.Λ) (S := M.σ) B saved ret).update
  finish := some (.inr ret)

theorem compile_independent (s t : ∀ e, List (B e)) (pass : Bool) (ret : R) (q : M.Stmt) :
    (context M B s pass ret).compile q = (context M B t pass ret).compile q := by
  induction q <;> simp_all [Context.compile, context] <;> rfl

/-- The caller supplies code only at its own control labels. Both executable
copies of the callee are independent of the saved stacks. -/
def program (ret : Bool → R) (caller : R → Stmt (Alphabet M.Γ B) (Label M R) (Reg M)) :
    Label M R → Stmt (Alphabet M.Γ B) (Label M R) (Reg M)
  | .inl (pass, l) => (context M B (fun _ => []) pass (ret pass)).compile (M.m l)
  | .inr l => caller l

/-- Enter a call with its input on the standard local input stack. -/
def entering (saved : ∀ e, List (B e)) (pass : Bool) (ret : R) (xs : List (M.Γ M.k₀)) :
    Cfg (Alphabet M.Γ B) (Label M R) (Reg M) :=
  (context M B saved pass ret).cfg (initList M xs)

/-- The callee halts, then control belongs to the caller at the return label. -/
def returned (saved : ∀ e, List (B e)) (pass : Bool) (ret : R) (ys : List (M.Γ M.k₁)) :
    Cfg (Alphabet M.Γ B) (Label M R) (Reg M) :=
  (context M B saved pass ret).cfg (haltList M ys)

@[simp] theorem entering_saved (saved : ∀ e, List (B e)) (pass : Bool) (ret : R)
    (xs : List (M.Γ M.k₀)) (e : E) :
    (entering M B saved pass ret xs).stk (.inr e) = saved e := rfl

@[simp] theorem returned_saved (saved : ∀ e, List (B e)) (pass : Bool) (ret : R)
    (ys : List (M.Γ M.k₁)) (e : E) :
    (returned M B saved pass ret ys).stk (.inr e) = saved e := rfl

/-- A callee run takes the same steps when embedded between live caller phases. -/
def call (ret : Bool → R) (caller : R → Stmt (Alphabet M.Γ B) (Label M R) (Reg M))
    (saved : ∀ e, List (B e)) (pass : Bool) {xs : List (M.Γ M.k₀)} {ys : List (M.Γ M.k₁)}
    {t : ℕ} (run : TM2OutputsInTime M xs (some ys) t) :
    EvalsToInTime (step (program M B ret caller)) (entering M B saved pass (ret pass) xs)
      (some (returned M B saved pass (ret pass) ys)) t :=
  let c := context M B saved pass (ret pass)
  c.simulate_eval (fun l => compile_independent M B _ _ pass (ret pass) (M.m l)) run

/-- Glue the two verified calls through a caller-side rearrangement. The caller
may change its saved stacks between calls, but the calls themselves do not. -/
def call_pair (ret : Bool → R) (caller : R → Stmt (Alphabet M.Γ B) (Label M R) (Reg M))
    (saved₁ saved₂ : ∀ e, List (B e))
    {xs₁ xs₂ : List (M.Γ M.k₀)} {ys₁ ys₂ : List (M.Γ M.k₁)} {t₁ tc t₂ : ℕ}
    (first : TM2OutputsInTime M xs₁ (some ys₁) t₁)
    (rearrange : EvalsToInTime (step (program M B ret caller))
      (returned M B saved₁ false (ret false) ys₁)
      (some (entering M B saved₂ true (ret true) xs₂)) tc)
    (second : TM2OutputsInTime M xs₂ (some ys₂) t₂) :
    EvalsToInTime (step (program M B ret caller)) (entering M B saved₁ false (ret false) xs₁)
      (some (returned M B saved₂ true (ret true) ys₂)) (t₂ + (tc + t₁)) :=
  EvalsToInTime.trans _ _ _ _ _ _
    (EvalsToInTime.trans _ _ _ _ _ _ (call M B ret caller saved₁ false first) rearrange)
    (call M B ret caller saved₂ true second)

end GraphIsoResearch.MachinePairMap


/- bundled MachinePairTransfer -/


/-! Caller-side stack transfer for the framed-pair controller. -/

namespace GraphIsoResearch.MachinePairTransfer

open Turing.TM2 Function

variable {K L S : Type} [DecidableEq K] {A : K → Type}

/-- Update two selected bank, leaving the caller's remaining stacks intact. -/
def place (src dst : K) (base : ∀ k, List (A k)) (xs : List (A src)) (ys : List (A dst)) :
    ∀ k, List (A k) :=
  update (update base src xs) dst ys

private theorem placed_src {src dst : K} (hne : src ≠ dst) (base : ∀ k, List (A k))
    (xs : List (A src)) (ys : List (A dst)) : place src dst base xs ys src = xs := by
  rw [place, update_of_ne hne, update_self]

private theorem placed_dst (src dst : K) (base : ∀ k, List (A k))
    (xs : List (A src)) (ys : List (A dst)) : place src dst base xs ys dst = ys :=
  update_self _ _ _

private theorem place_src {src dst : K} (hne : src ≠ dst) (base : ∀ k, List (A k))
    (xs xs' : List (A src)) (ys : List (A dst)) :
    update (place src dst base xs ys) src xs' = place src dst base xs' ys := by
  rw [place, place, ← update_comm hne, update_idem]

private theorem place_dst (src dst : K) (base : ∀ k, List (A k))
    (xs : List (A src)) (ys ys' : List (A dst)) :
    update (place src dst base xs ys) dst ys' = place src dst base xs ys' :=
  update_idem _ _ _

/-- The caller register is preserved, and the scratch bit register is empty
at every loop boundary. -/
def atLabel (label : L) (caller : S) (bank : ∀ k, List (A k)) : Cfg A L (S × Option Bool) :=
  ⟨some label, (caller, none), bank⟩

/-- A transfer can prefix each converted bit with one extra symbol, for example
to insert the `true` flag in a delimiter frame. -/
def word {dst : K} (encode : Bool → A dst) (flag : Option (A dst)) (b : Bool) : List (A dst) :=
  match flag with
  | none => [encode b]
  | some x => [x, encode b]

private def returnTo (label : L) : Stmt A L (S × Option Bool) :=
  .load (fun r => (r.1, none)) (.goto (fun _ => label))

private def emit (dst : K) (encode : Bool → A dst) (flag : Option (A dst))
    (loop : L) : Stmt A L (S × Option Bool) :=
  .push dst (fun r => encode (r.2.getD false))
    (match flag with
    | none => returnTo loop
    | some x => .push dst (fun _ => x) (returnTo loop))

/-- Move one symbol per step until the selected source stack is empty. -/
def code (src dst : K) (decode : A src → Bool) (encode : Bool → A dst) (flag : Option (A dst))
    (loop next : L) : Stmt A L (S × Option Bool) :=
  .pop src (fun r a => (r.1, a.map decode))
    (.branch (fun r => r.2.isNone) (.goto (fun _ => next)) (emit dst encode flag loop))

section Run

variable {src dst : K} (hne : src ≠ dst) (decode : A src → Bool) (encode : Bool → A dst)
variable (flag : Option (A dst)) (loop next : L) (program : L → Stmt A L (S × Option Bool))
variable (instruction : program loop = code src dst decode encode flag loop next)
include hne instruction

private theorem step_cons (caller : S) (base : ∀ k, List (A k)) (x : A src)
    (xs : List (A src)) (ys : List (A dst)) :
    step program (atLabel loop caller (place src dst base (x :: xs) ys)) =
      some (atLabel loop caller (place src dst base xs (word encode flag (decode x) ++ ys))) := by
  change some (stepAux (program loop) (caller, none) (place src dst base (x :: xs) ys)) = _
  rw [instruction]
  cases flag <;> simp [code, emit, returnTo, atLabel, word, stepAux,
    placed_src hne, placed_dst, place_src hne, place_dst]

private theorem step_nil (caller : S) (base : ∀ k, List (A k)) (ys : List (A dst)) :
    step program (atLabel loop caller (place src dst base [] ys)) =
      some (atLabel next caller (place src dst base [] ys)) := by
  change some (stepAux (program loop) (caller, none) (place src dst base [] ys)) = _
  rw [instruction]
  simp [code, atLabel, stepAux, placed_src hne, place_src hne]

/-- The caller's transfer uses one step per source symbol and one return step.
Every stack except source and destination, and the caller's register, is preserved. -/
theorem run (caller : S) (base : ∀ k, List (A k)) (xs : List (A src)) (ys : List (A dst)) :
    (flip Option.bind (step program))^[xs.length + 1]
        (some (atLabel loop caller (place src dst base xs ys))) =
      some (atLabel next caller (place src dst base []
        (xs.reverse.flatMap (fun a => word encode flag (decode a)) ++ ys))) := by
  induction xs generalizing ys with
  | nil =>
    change step program (atLabel loop caller (place src dst base [] ys)) = _
    exact step_nil hne decode encode flag loop next program instruction caller base ys
  | cons x xs ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change (flip Option.bind (step program))^[xs.length + 1]
      (step program (atLabel loop caller (place src dst base (x :: xs) ys))) = _
    rw [step_cons hne decode encode flag loop next program instruction, ih]
    simp [List.reverse_cons, List.append_assoc]

end Run

open OMA.S_wpc_graph_isomorphism_in_p (delimit)

/-- Decode one framed field into a caller-selected stack. A false marker
returns immediately, preserving the unexamined source suffix. -/
def unframeCode (src dst : K) (decode : A src ≃ Bool) (encode : Bool → A dst)
    (loop next : L) : Stmt A L (S × Option Bool) :=
  .pop src (fun r a => (r.1, a.map decode))
    (.branch (fun r => r.2.getD false)
      (.pop src (fun r a => (r.1, a.map decode)) (emit dst encode none loop))
      (returnTo next))

section Frame

variable {src dst : K} (hne : src ≠ dst) (decode : A src ≃ Bool) (encode : Bool → A dst)
variable (loop next : L) (program : L → Stmt A L (S × Option Bool))
variable (instruction : program loop = unframeCode src dst decode encode loop next)

include hne instruction

private theorem unframe_cons (caller : S) (base : ∀ k, List (A k)) (b : Bool)
    (xs : List (A src)) (ys : List (A dst)) :
    step program (atLabel loop caller (place src dst base (decode.symm true :: decode.symm b :: xs) ys)) =
      some (atLabel loop caller (place src dst base xs (encode b :: ys))) := by
  change some (stepAux (program loop) (caller, none)
    (place src dst base (decode.symm true :: decode.symm b :: xs) ys)) = _
  rw [instruction]
  simp [unframeCode, emit, returnTo, atLabel, stepAux, placed_src hne, placed_dst, place_src hne, place_dst]

private theorem unframe_nil (caller : S) (base : ∀ k, List (A k))
    (xs : List (A src)) (ys : List (A dst)) :
    step program (atLabel loop caller (place src dst base (decode.symm false :: xs) ys)) =
      some (atLabel next caller (place src dst base xs ys)) := by
  change some (stepAux (program loop) (caller, none)
    (place src dst base (decode.symm false :: xs) ys)) = _
  rw [instruction]
  simp [unframeCode, returnTo, atLabel, stepAux, placed_src hne, place_src hne]

/-- A framed field costs one step per payload bit and one step for its
terminator. No element of the saved source suffix is inspected. -/
theorem run_unframe (caller : S) (base : ∀ k, List (A k))
    (field : List Bool) (suffix : List (A src)) (ys : List (A dst)) :
    (flip Option.bind (step program))^[field.length + 1]
      (some (atLabel loop caller (place src dst base ((delimit field).map decode.symm ++ suffix) ys))) =
      some (atLabel next caller (place src dst base suffix (field.reverse.map encode ++ ys))) := by
  induction field generalizing ys with
  | nil =>
    change step program (atLabel loop caller (place src dst base (decode.symm false :: suffix) ys)) = _
    exact unframe_nil hne decode encode loop next program instruction caller base suffix ys
  | cons b field ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change (flip Option.bind (step program))^[field.length + 1]
      (step program (atLabel loop caller (place src dst base
        (decode.symm true :: decode.symm b :: ((delimit field).map decode.symm ++ suffix)) ys))) = _
    rw [unframe_cons hne decode encode loop next program instruction, ih]
    simp [List.reverse_cons, List.append_assoc]

end Frame

end GraphIsoResearch.MachinePairTransfer


/- bundled MachineDuplicate -/

namespace GraphIsoResearch.MachineDuplicate

open Turing.TM2 Function MachinePairTransfer

variable {K L S : Type} [DecidableEq K] {A : K → Type}

/-- Three distinguished stacks in a caller-owned bank. -/
def place3 (src left right : K) (base : ∀ k, List (A k))
    (xs : List (A src)) (ys : List (A left)) (zs : List (A right)) : ∀ k, List (A k) :=
  update (update (update base src xs) left ys) right zs

def code (src left right : K) (decode : A src → Bool)
    (encL : Bool → A left) (encR : Bool → A right) (loop next : L) : Stmt A L (S × Option Bool) :=
  .pop src (fun r x => (r.1, x.map decode))
    (.branch (fun r => r.2.isNone) (.goto (fun _ => next))
      (.push left (fun r => encL (r.2.getD false))
        (.push right (fun r => encR (r.2.getD false))
          (.load (fun r => (r.1,none)) (.goto (fun _ => loop))))))

variable {src left right : K}
variable (sl : src ≠ left) (sr : src ≠ right) (lr : left ≠ right)
variable (decode : A src → Bool) (encL : Bool → A left) (encR : Bool → A right)
variable (loop next : L) (program : L → Stmt A L (S × Option Bool))
variable (instruction : program loop = code src left right decode encL encR loop next)
include sl sr lr instruction

private theorem step_cons (caller : S) (base : ∀ k, List (A k)) (x : A src)
    (xs : List (A src)) (ys : List (A left)) (zs : List (A right)) :
    step program (atLabel loop caller (place3 src left right base (x::xs) ys zs)) =
      some (atLabel loop caller (place3 src left right base xs (encL (decode x)::ys)
        (encR (decode x)::zs))) := by
  change some (stepAux (program loop) _ _) = _
  rw [instruction]
  simp [code, stepAux, atLabel, place3, update_of_ne sl, update_of_ne sr, update_of_ne lr,
    update_of_ne sl.symm, update_of_ne lr.symm, ← update_comm sr,
    ← update_comm sl, ← update_comm lr, update_idem]

omit lr in
private theorem step_nil (caller : S) (base : ∀ k, List (A k))
    (ys : List (A left)) (zs : List (A right)) :
    step program (atLabel loop caller (place3 src left right base [] ys zs)) =
      some (atLabel next caller (place3 src left right base [] ys zs)) := by
  change some (stepAux (program loop) _ _) = _
  rw [instruction]
  simp [code, stepAux, atLabel, place3, update_of_ne sl, update_of_ne sr, ← update_comm sr,
    ← update_comm sl, update_idem]

theorem run (caller : S) (base : ∀ k, List (A k))
    (xs : List (A src)) (ys : List (A left)) (zs : List (A right)) :
    (flip Option.bind (step program))^[xs.length+1]
      (some (atLabel loop caller (place3 src left right base xs ys zs))) =
      some (atLabel next caller (place3 src left right base []
        (xs.reverse.map (encL ∘ decode) ++ ys) (xs.reverse.map (encR ∘ decode) ++ zs))) := by
  induction xs generalizing ys zs with
  | nil =>
    exact step_nil sl sr decode encL encR loop next program instruction caller base ys zs
  | cons x xs ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change (flip Option.bind (step program))^[xs.length+1] (step program (atLabel loop caller (place3 src left right base (x::xs) ys zs))) = _
    rw [step_cons sl sr lr decode encL encR loop next program instruction, ih]
    simp [List.reverse_cons]

omit sl sr lr instruction in
/-- Reverse the raw word once, then install two forward-order copies in disjoint
callee ports. All other stacks, including scratch, are empty upon return. -/
theorem install {raw tmp l r : K} (ht : raw ≠ tmp) (hl : tmp ≠ l) (hr : tmp ≠ r)
    (hd : l ≠ r) (readRaw : A raw ≃ Bool) (readTmp : A tmp ≃ Bool)
    (writeL : Bool → A l) (writeR : Bool → A r)
    (start copy doneLabel : L) (p : L → Stmt A L (S × Option Bool))
    (hstart : p start = MachinePairTransfer.code raw tmp readRaw readTmp.symm none start copy)
    (hcopy : p copy = code tmp l r readTmp writeL writeR copy doneLabel)
    (caller : S) (xs : List Bool) :
    (flip Option.bind (step p))^[(xs.length+1)+(xs.length+1)]
      (some (atLabel start caller (update (fun k => ([] : List (A k))) raw (xs.map readRaw.symm)))) =
      some (atLabel doneLabel caller
        (update (update (fun k => ([] : List (A k))) l (xs.map writeL)) r (xs.map writeR))) := by
  let empty : ∀ k, List (A k) := fun _ => []
  have first := MachinePairTransfer.run ht (⇑readRaw) (⇑readTmp.symm) none start copy p hstart
    caller empty (xs.map readRaw.symm) []
  have second := run hl hr hd (⇑readTmp) writeL writeR copy doneLabel p hcopy
    caller empty (xs.reverse.map readTmp.symm) [] []
  have hstartBank : place raw tmp empty (xs.map readRaw.symm) [] =
      update empty raw (xs.map readRaw.symm) := by
    unfold place
    rw [update_comm ht]
    change update (update empty tmp (empty tmp)) raw _ = _
    rw [update_eq_self]
  have mid : place raw tmp empty [] (xs.reverse.map readTmp.symm) =
      place3 tmp l r empty (xs.reverse.map readTmp.symm) [] [] := by
    unfold place place3
    change update (update empty raw (empty raw)) tmp _ = _
    rw [update_eq_self, update_comm hl, update_comm hr]
    change _ = update (update (update empty l (empty l)) r (empty r)) tmp _
    rw [update_eq_self, update_eq_self]
  have finish : ∀ ys zs, place3 tmp l r empty [] ys zs = update (update empty l ys) r zs := by
    intro ys zs
    unfold place3
    change update (update (update empty tmp (empty tmp)) l _) r _ = _
    rw [update_eq_self]
  have rev : (xs.map readRaw.symm).reverse.flatMap
      (fun a => word (⇑readTmp.symm) none (readRaw a)) = xs.reverse.map readTmp.symm := by
    calc
      _ = (xs.map readRaw.symm).reverse.map (fun v => readTmp.symm (readRaw v)) :=
        List.flatMap_pure_eq_map _ _
      _ = _ := by rw [← List.map_reverse, List.map_map]; simp [Function.comp_def]
  rw [List.length_map, hstartBank, rev, List.append_nil, mid] at first
  simp only [List.length_map,List.length_reverse,← List.map_reverse,List.reverse_reverse,List.map_map,
    List.append_nil] at second
  rw [finish] at second
  rw [Function.iterate_add_apply, first]
  simpa [Function.comp_def] using second

end GraphIsoResearch.MachineDuplicate


/- bundled TriangleCounterCompile -/


/-! Physical unary counter primitives for the triangle controller. -/
namespace GraphIsoResearch.TriangleCounterCompile

open Turing.TM2 Function
open GraphIsoResearch.MachinePairTransfer (atLabel)

variable {K L S : Type} [DecidableEq K]
abbrev Bank (K : Type) := K → List Bool
abbrev Program (K L S : Type) := L → Stmt (fun _ : K => Bool) L (S × Option Bool)

/-- Increment one Bool-marker counter in a single physical transition. -/
def incCode (counter : K) (next : L) : Stmt (fun _ : K => Bool) L (S × Option Bool) :=
  .push counter (fun _ => true) (.goto (fun _ => next))

theorem inc_step (p : Program K L S) (counter : K) (loop next : L)
    (instruction : p loop = incCode counter next) (caller : S) (bank : Bank K) :
    step p (atLabel loop caller bank) =
      some (atLabel next caller (update bank counter (true :: bank counter))) := by
  change some (stepAux (p loop) _ _) = _
  rw [instruction]
  simp [incCode, stepAux, atLabel]

/-- Pop one marker, or take the zero exit. The temporary bit is cleared. -/
def decCode (counter : K) (zero nonzero : L) : Stmt (fun _ : K => Bool) L (S × Option Bool) :=
  .pop counter (fun r b => (r.1,b))
    (.branch (fun r => r.2.isNone) (.goto (fun _ => zero))
      (.load (fun r => (r.1,none)) (.goto (fun _ => nonzero))))

theorem dec_zero (p : Program K L S) (counter : K) (loop zero nonzero : L)
    (instruction : p loop = decCode counter zero nonzero) (caller : S) (bank : Bank K)
    (h : bank counter = []) :
    step p (atLabel loop caller bank) = some (atLabel zero caller bank) := by
  change some (stepAux (p loop) _ _) = _
  rw [instruction]
  simp [decCode, stepAux, atLabel, h]

theorem dec_succ (p : Program K L S) (counter : K) (loop zero nonzero : L)
    (instruction : p loop = decCode counter zero nonzero) (caller : S) (bank : Bank K)
    (b : Bool) (rest : List Bool) (h : bank counter = b :: rest) :
    step p (atLabel loop caller bank) = some (atLabel nonzero caller (update bank counter rest)) := by
  change some (stepAux (p loop) _ _) = _
  rw [instruction]
  simp [decCode, stepAux, atLabel, h]

/-- Test a unary counter without changing it. -/
def testCode (counter : K) (zero nonzero : L) : Stmt (fun _ : K => Bool) L (S × Option Bool) :=
  .pop counter (fun r b => (r.1,b))
    (.branch (fun r => r.2.isNone) (.goto (fun _ => zero))
      (.push counter (fun r => r.2.getD false)
        (.load (fun r => (r.1,none)) (.goto (fun _ => nonzero)))))

theorem test_zero (p : Program K L S) (counter : K) (loop zero nonzero : L)
    (instruction : p loop = testCode counter zero nonzero) (caller : S) (bank : Bank K)
    (h : bank counter = []) :
    step p (atLabel loop caller bank) = some (atLabel zero caller bank) := by
  change some (stepAux (p loop) _ _) = _
  rw [instruction]
  simp [testCode, stepAux, atLabel, h]

theorem test_nonzero (p : Program K L S) (counter : K) (loop zero nonzero : L)
    (instruction : p loop = testCode counter zero nonzero) (caller : S) (bank : Bank K)
    (b : Bool) (rest : List Bool) (h : bank counter = b :: rest) :
    step p (atLabel loop caller bank) = some (atLabel nonzero caller bank) := by
  change some (stepAux (p loop) _ _) = _
  rw [instruction]
  simp [testCode, stepAux, atLabel, h, update_idem]

/-- Update the finite caller register without touching stacks. -/
def registerCode (f : S → S) (next : L) : Stmt (fun _ : K => Bool) L (S × Option Bool) :=
  .load (fun r => (f r.1, none)) (.goto (fun _ => next))

theorem register_step (p : Program K L S) (f : S → S) (loop next : L)
    (instruction : p loop = registerCode f next) (caller : S) (bank : Bank K) :
    step p (atLabel loop caller bank) = some (atLabel next (f caller) bank) := by
  change some (stepAux (p loop) _ _) = _
  rw [instruction]
  rfl

/-- Clear a counter by repeatedly taking its nonzero exit. -/
def clearCode (counter : K) (loop next : L) : Stmt (fun _ : K => Bool) L (S × Option Bool) :=
  decCode counter next loop

theorem clear_run (p : Program K L S) (counter : K) (loop next : L)
    (instruction : p loop = clearCode counter loop next) (caller : S) (bank : Bank K)
    (xs : List Bool) :
    (flip Option.bind (step p))^[xs.length+1]
      (some (atLabel loop caller (update bank counter xs))) =
      some (atLabel next caller (update bank counter [])) := by
  induction xs with
  | nil =>
    change step p (atLabel loop caller (update bank counter [])) = _
    apply dec_zero p counter loop next loop instruction
    simp
  | cons b xs ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change (flip Option.bind (step p))^[xs.length+1]
      (step p (atLabel loop caller (update bank counter (b::xs)))) = _
    rw [dec_succ p counter loop next loop instruction caller (update bank counter (b::xs)) b xs (by simp)]
    rw [update_idem]
    exact ih

/-- Add a preserved source counter into a distinct destination. `scratch` is
empty on entry and exit. -/
def copyCode (src scratch dst : K) (copy restore next : L) (phase : Bool) :
    Stmt (fun _ : K => Bool) L (S × Option Bool) :=
  if phase then
    GraphIsoResearch.MachinePairTransfer.code scratch src id id none restore next
  else
    GraphIsoResearch.MachineDuplicate.code src scratch dst id id id copy restore

theorem addCopy_run (p : Program K L S) {src scratch dst : K}
    (h₁ : src ≠ scratch) (h₂ : src ≠ dst) (h₃ : scratch ≠ dst)
    (copy restore next : L)
    (hcopy : p copy = copyCode src scratch dst copy restore next false)
    (hrestore : p restore = copyCode src scratch dst copy restore next true)
    (caller : S) (base : Bank K) (n : ℕ) (ys : List Bool) :
    (flip Option.bind (step p))^[(n+1)+(n+1)]
      (some (atLabel copy caller (GraphIsoResearch.MachineDuplicate.place3 src scratch dst base
        (List.replicate n true) [] ys))) =
      some (atLabel next caller (GraphIsoResearch.MachineDuplicate.place3 src scratch dst base
        (List.replicate n true) [] (List.replicate n true ++ ys))) := by
  let xs := List.replicate n true
  have rev : xs.reverse = xs := by simp [xs]
  have first := GraphIsoResearch.MachineDuplicate.run h₁ h₂ h₃ id id id copy restore p
    (by simpa [copyCode] using hcopy) caller base xs [] ys
  have second := GraphIsoResearch.MachinePairTransfer.run h₁.symm id id none restore next p
    (by simpa [copyCode] using hrestore) caller (update base dst (xs.reverse ++ ys)) xs.reverse []
  have middle : GraphIsoResearch.MachineDuplicate.place3 src scratch dst base [] xs.reverse (xs.reverse ++ ys) =
      GraphIsoResearch.MachinePairTransfer.place scratch src (update base dst (xs.reverse ++ ys)) xs.reverse [] := by
    funext k
    by_cases a : k = src <;> by_cases b : k = scratch <;> by_cases c : k = dst <;>
      simp_all [GraphIsoResearch.MachineDuplicate.place3, GraphIsoResearch.MachinePairTransfer.place,
        Function.update]
  have final : GraphIsoResearch.MachinePairTransfer.place scratch src (update base dst (xs.reverse ++ ys))
      [] (xs.reverse.reverse) = GraphIsoResearch.MachineDuplicate.place3 src scratch dst base
        xs [] (xs ++ ys) := by
    funext k
    by_cases a : k = src <;> by_cases b : k = scratch <;> by_cases c : k = dst <;>
      simp_all [GraphIsoResearch.MachineDuplicate.place3, GraphIsoResearch.MachinePairTransfer.place,
        Function.update]
  simp [rev] at first
  simp [rev, GraphIsoResearch.MachinePairTransfer.word] at second
  have first' : (flip Option.bind (step p))^[n+1]
    (some (atLabel copy caller (GraphIsoResearch.MachineDuplicate.place3 src scratch dst base xs [] ys))) =
    some (atLabel restore caller (GraphIsoResearch.MachineDuplicate.place3 src scratch dst base [] xs (xs ++ ys))) := by
    simpa [xs] using first
  have second' : (flip Option.bind (step p))^[n+1]
    (some (atLabel restore caller (GraphIsoResearch.MachinePairTransfer.place scratch src (update base dst (xs ++ ys)) xs []))) =
    some (atLabel next caller (GraphIsoResearch.MachinePairTransfer.place scratch src (update base dst (xs ++ ys)) [] xs)) := by
    simpa [xs] using second
  change _ = some (atLabel _ _ (GraphIsoResearch.MachineDuplicate.place3 src scratch dst base xs [] (xs ++ ys)))
  rw [Function.iterate_add_apply, first']
  have hm : GraphIsoResearch.MachineDuplicate.place3 src scratch dst base [] xs (xs ++ ys) =
      GraphIsoResearch.MachinePairTransfer.place scratch src (update base dst (xs ++ ys)) xs [] := by
    simpa [xs] using middle
  rw [hm]
  simp only [rev] at final
  rw [← final]
  exact second'

/-- The physical bank for an abstract vector of unary counters. -/
def unary (values : K → ℕ) : Bank K := fun r => List.replicate (values r) true

theorem unary_update (values : K → ℕ) (r : K) (n : ℕ) :
    unary (update values r n) = update (unary values) r (List.replicate n true) := by
  funext k
  by_cases h : k = r
  · subst k; simp [unary]
  · simp [unary, Function.update, h]

theorem inc_unary (p : Program K L S) (r : K) (loop next : L)
    (instruction : p loop = incCode r next) (caller : S) (values : K → ℕ) :
    step p (atLabel loop caller (unary values)) =
      some (atLabel next caller (unary (update values r (values r + 1)))) := by
  rw [unary_update, inc_step p r loop next instruction]
  simp [unary, List.replicate_succ]

theorem dec_unary_zero (p : Program K L S) (r : K) (loop zero nonzero : L)
    (instruction : p loop = decCode r zero nonzero) (caller : S) (values : K → ℕ)
    (h : values r = 0) :
    step p (atLabel loop caller (unary values)) = some (atLabel zero caller (unary values)) :=
  dec_zero p r loop zero nonzero instruction caller (unary values) (by simp [unary, h])

theorem dec_unary_succ (p : Program K L S) (r : K) (loop zero nonzero : L)
    (instruction : p loop = decCode r zero nonzero) (caller : S) (values : K → ℕ) (n : ℕ)
    (h : values r = n+1) :
    step p (atLabel loop caller (unary values)) =
      some (atLabel nonzero caller (unary (update values r n))) := by
  rw [unary_update]
  exact dec_succ p r loop zero nonzero instruction caller (unary values) true
    (List.replicate n true) (by simp [unary, h, List.replicate_succ])

theorem clear_unary (p : Program K L S) (r : K) (loop next : L)
    (instruction : p loop = clearCode r loop next) (caller : S) (values : K → ℕ) :
    (flip Option.bind (step p))^[values r+1] (some (atLabel loop caller (unary values))) =
      some (atLabel next caller (unary (update values r 0))) := by
  have h := clear_run p r loop next instruction caller (unary values) (List.replicate (values r) true)
  simp only [List.length_replicate] at h
  have he : List.replicate (values r) true = (unary values) r := rfl
  rw [he, update_eq_self] at h
  simpa only [unary_update, List.replicate_zero] using h

end GraphIsoResearch.TriangleCounterCompile


/- bundled TriangleMatrixScan -/


/-! Triangle classification on the official row-major adjacency payload. -/
namespace GraphIsoResearch.TriangleMatrixScan

open OMA.S_wpc_graph_isomorphism_in_p

/-- Read a bit with a single forward scan from the start of the payload. -/
def atOffset : List Bool → ℕ → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, k+1 => atOffset bs k

private theorem atOffset_eq (bits : List Bool) (k : ℕ) :
    atOffset bits k = (bits[k]?).getD false := by
  induction bits generalizing k with
  | nil => simp [atOffset]
  | cons b bs ih => cases k <;> simp [atOffset, ih]

def free (n : ℕ) (bits : List Bool) : Bool :=
  let vertices := List.finRange n
  let edge := fun (u v : Fin n) => atOffset bits (u.val*n+v.val)
  !(vertices.any fun u => vertices.any fun v => vertices.any fun w =>
    edge u v && edge u w && edge v w)

theorem correct (g : FiniteGraph) : free g.n (adjBits g) = true ↔ g.graph.CliqueFree 3 := by
  classical
  have bit (u v : Fin g.n) : atOffset (adjBits g) (u.val*g.n+v.val) =
      decide (g.graph.Adj u v) := by
    rw [atOffset_eq, LiftBitLayout.source_bit]; rfl
  simp only [free, bit, Bool.not_eq_true', List.any_eq_false, List.any_eq_true,
    List.mem_finRange, forall_const, true_and, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro no s hs
    obtain ⟨u,v,w,huv,huw,hvw,-⟩ := g.graph.is3Clique_iff.mp hs
    exact no u ⟨v,w,⟨huv,huw⟩,hvw⟩
  · rintro h u ⟨v,w,⟨huv,huw⟩,hvw⟩
    exact h _ (g.graph.is3Clique_triple_iff.mpr ⟨huv,huw,hvw⟩)

/-- Execute a forward lookup and count every inspected input bit. -/
def read : List Bool → ℕ → Bool × ℕ
  | [], _ => (false, 0)
  | b :: _, 0 => (b, 1)
  | _ :: bs, k+1 => let r := read bs k; (r.1, r.2+1)

theorem read_value (bits : List Bool) (k : ℕ) : (read bits k).1 = atOffset bits k := by
  induction bits generalizing k with
  | nil => cases k <;> rfl
  | cons b bs ih => cases k <;> simp [read, atOffset, ih]

theorem read_cost (bits : List Bool) (k : ℕ) : (read bits k).2 ≤ bits.length := by
  induction bits generalizing k with
  | nil => cases k <;> simp [read]
  | cons b bs ih => cases k <;> simp [read, ih]

/-- A costed short-circuiting `any`; only calls actually made are charged. -/
def anyCost {α : Type} (f : α → Bool × ℕ) : List α → Bool × ℕ
  | [] => (false, 0)
  | x :: xs =>
    let p := f x
    if p.1 then (true,p.2) else
      let q := anyCost f xs
      (q.1,p.2+q.2)

theorem anyCost_value {α : Type} (f : α → Bool × ℕ) (xs : List α) :
    (anyCost f xs).1 = xs.any (fun x => (f x).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [anyCost, List.any_cons]
    split <;> simp_all

theorem anyCost_bound {α : Type} (f : α → Bool × ℕ) (xs : List α) (cap : ℕ)
    (h : ∀ x, (f x).2 ≤ cap) : (anyCost f xs).2 ≤ xs.length * cap := by
  induction xs with
  | nil => simp [anyCost]
  | cons x xs ih =>
    simp only [anyCost, List.length_cons, Nat.succ_mul]
    split
    · have hx := h x
      omega
    · have hx := h x
      omega

/-- Read the ordered triple left to right, stopping on the first absent edge. -/
def triple (n : ℕ) (bits : List Bool) (u v w : Fin n) : Bool × ℕ :=
  let a := read bits (u.val*n+v.val)
  if a.1 then
    let b := read bits (u.val*n+w.val)
    if b.1 then
      let c := read bits (v.val*n+w.val)
      (c.1, a.2+b.2+c.2)
    else (false, a.2+b.2)
  else (false, a.2)

theorem triple_bound (n : ℕ) (bits : List Bool) (u v w : Fin n) :
    (triple n bits u v w).2 ≤ 3*bits.length := by
  have a := read_cost bits (u.val*n+v.val)
  have b := read_cost bits (u.val*n+w.val)
  have c := read_cost bits (v.val*n+w.val)
  dsimp [triple]
  split
  · split <;> omega
  · omega

/-- The scan follows the same nested short-circuiting search as `free` and
charges each bit inspected during each sequential lookup. -/
def scan (n : ℕ) (bits : List Bool) : Bool × ℕ :=
  let vs := List.finRange n
  let r := anyCost (fun u => anyCost (fun v => anyCost (triple n bits u v) vs) vs) vs
  (!r.1, r.2)

theorem scan_value (n : ℕ) (bits : List Bool) : (scan n bits).1 = free n bits := by
  simp only [scan, free, anyCost_value]
  congr 1
  apply List.any_congr rfl
  intro u
  apply List.any_congr rfl
  intro v
  apply List.any_congr rfl
  intro w
  simp only [triple, read_value]
  split <;> simp_all
  split <;> simp_all

theorem scan_cost (n : ℕ) (bits : List Bool) :
    (scan n bits).2 ≤ 3 * n^3 * bits.length := by
  have inner (u v : Fin n) :
      (anyCost (triple n bits u v) (List.finRange n)).2 ≤ n * (3*bits.length) := by
    simpa only [List.length_finRange] using
      anyCost_bound (triple n bits u v) (List.finRange n) (3*bits.length) (triple_bound n bits u v)
  have middle (u : Fin n) :
      (anyCost (fun v => anyCost (triple n bits u v) (List.finRange n)) (List.finRange n)).2 ≤
        n * (n * (3*bits.length)) := by
    simpa only [List.length_finRange] using anyCost_bound
      (fun v => anyCost (triple n bits u v) (List.finRange n)) (List.finRange n)
      (n * (3*bits.length)) (inner u)
  have outer := anyCost_bound
    (fun u => anyCost (fun v => anyCost (triple n bits u v) (List.finRange n)) (List.finRange n))
    (List.finRange n) (n * (n * (3*bits.length))) middle
  simp only [List.length_finRange] at outer
  change (anyCost (fun u => anyCost (fun v => anyCost (triple n bits u v) (List.finRange n))
    (List.finRange n)) (List.finRange n)).2 ≤ _
  convert outer using 1; ring

/-- On the official payload, actual sequential bit inspections are bounded
by three times the fifth power of the graph order. -/
theorem read_bound (g : FiniteGraph) :
    (scan g.n (adjBits g)).2 ≤ 3*g.n^5 := by
  have h := scan_cost g.n (adjBits g)
  rw [adjBits_length] at h
  convert h using 1; ring

end GraphIsoResearch.TriangleMatrixScan


/- bundled TriangleCounterProgram -/

namespace GraphIsoResearch.TriangleCounterProgram

/-- These are the only unbounded objects the controller mutates. -/
inductive Counter
  | size | outer | middle | inner | rowI | rowJ | columnJ | columnK | index
  deriving DecidableEq

inductive Bit
  | first | second | third
  deriving DecidableEq

instance : Fintype Counter :=
  ⟨{.size, .outer, .middle, .inner, .rowI, .rowJ, .columnJ, .columnK, .index},
    fun r => by cases r <;> decide⟩

instance : Fintype Bit := ⟨{.first, .second, .third}, fun b => by cases b <;> decide⟩

structure State where
  reg : Counter → ℕ
  bit : Bit → Bool
  found : Bool

def write (s : State) (r : Counter) (k : ℕ) : State :=
  {s with reg := Function.update s.reg r k}

/-- A fixed, finite syntax of unary counter operations. A repeat has a
statically assigned countdown register, disjoint from its body's writes. -/
inductive Code
  | empty
  | seq (first second : Code)
  | inc (r : Counter)
  | clear (r : Counter)
  | addCopy (src dst : Counter)
  | read (b : Bit)
  | record
  | repeat (remaining : Counter) (body : Code)



/-- Execute a countdown loop. The leading transition tests and decrements the
counter; the exhaustion test takes one final transition. -/
def repeatRun (r : Counter) (body : State → State × ℕ) : ℕ → State → State × ℕ
  | 0, s => (s, 1)
  | k+1, s =>
    let a := body (write s r k)
    let b := repeatRun r body k a.1
    (b.1, 1+a.2+b.2)

/-- Costed interpretation. Clear and preserving add-copy are unary stack
macros; read consumes the unary offset and restores the matrix tape. -/
def run (bits : List Bool) : Code → State → State × ℕ
  | .empty, s => (s, 0)
  | .seq p q, s =>
    let a := run bits p s
    let b := run bits q a.1
    (b.1, a.2+b.2)
  | .inc r, s => (write s r (s.reg r+1), 1)
  | .clear r, s => (write s r 0, s.reg r+1)
  | .addCopy src dst, s => (write s dst (s.reg dst+s.reg src), 2*s.reg src+2)
  | .read b, s =>
    let k := s.reg .index
    ({write s .index 0 with bit := Function.update s.bit b (TriangleMatrixScan.atOffset bits k)},
      k + min k bits.length + 3)
  | .record, s => ({s with found := s.found || (s.bit .first && s.bit .second && s.bit .third)},1)
  | .repeat r body, s => repeatRun r (run bits body) (s.reg r) s

/-- Read the three edges at the current coordinates and advance the inner index. -/
def test : Code :=
  (Code.seq (.addCopy .rowI .index) (Code.seq (.addCopy .columnJ .index) (Code.seq (.read .first) (Code.seq (.addCopy .rowI .index) (Code.seq (.addCopy .columnK .index) (Code.seq (.read .second) (Code.seq (.addCopy .rowJ .index) (Code.seq (.addCopy .columnK .index) (Code.seq (.read .third) (Code.seq (.record) (.inc .columnK)))))))))))

def middleStep : Code :=
  (Code.seq (.addCopy .size .inner) (Code.seq (.repeat .inner test) (Code.seq (.clear .columnK) (Code.seq (.inc .columnJ) (.addCopy .size .rowJ)))))

def outerStep : Code :=
  (Code.seq (.addCopy .size .middle) (Code.seq (.repeat .middle middleStep) (Code.seq (.clear .columnJ) (Code.seq (.clear .rowJ) (.addCopy .size .rowI)))))

def program : Code :=
  (Code.seq (.addCopy .size .outer) (.repeat .outer outerStep))

/-- A finite controller starts with only its size counter populated. -/
def initial (n : ℕ) : State := ⟨Function.update (fun _ => 0) .size n, fun _ => false, false⟩

private def rowTest (n : ℕ) (bits : List Bool) (i j k : ℕ) : Bool :=
  TriangleMatrixScan.atOffset bits (i*n+j) &&
    TriangleMatrixScan.atOffset bits (i*n+k) &&
    TriangleMatrixScan.atOffset bits (j*n+k)

private def acc (count start : ℕ) (test : ℕ → Bool) : Bool :=
  (List.range count).any (fun offset => test (start+offset))

private theorem acc_zero (start : ℕ) (test : ℕ → Bool) :
    acc 0 start test = false := rfl

private theorem acc_succ (count start : ℕ) (test : ℕ → Bool) :
    acc (count+1) start test = (test start || acc count (start+1) test) := by

  simp only [acc, List.range_succ_eq_map, List.any_cons, List.any_map, Nat.add_zero]
  congr 1
  apply List.any_congr rfl
  intro x
  change test (start + (x+1)) = test (start+1+x)
  congr 1
  omega

private def normalCounterValues (n a b c r q j k x : ℕ) : Counter → ℕ
  | .size => n
  | .outer => a
  | .middle => b
  | .inner => c
  | .rowI => r
  | .rowJ => q
  | .columnJ => j
  | .columnK => k
  | .index => x

private def normal (n a b c r q j k x : ℕ) (f : Bit → Bool) (hit : Bool) : State :=
  ⟨normalCounterValues n a b c r q j k x, f, hit⟩

private theorem state_ext {s t : State} (hreg : s.reg = t.reg) (hbit : s.bit = t.bit)
    (hhit : s.found = t.found) : s = t := by
  cases s; cases t; congr

private theorem test_value (n a b c i j k : ℕ) (bits : List Bool) (f : Bit → Bool) (hit : Bool) :
    ∃ flags, (run bits test (normal n a b c (i*n) (j*n) j k 0 f hit)).1 =
      normal n a b c (i*n) (j*n) j (k+1) 0 flags (hit || rowTest n bits i j k) := by
  refine ⟨_, state_ext ?_ rfl ?_⟩
  · funext r
    cases r <;> simp [test, run, write, normal, normalCounterValues, Function.update]
  · simp [test, run, write, normal, normalCounterValues, Function.update, rowTest]

private theorem repeat_spec (r : Counter) (body : State → State × ℕ)
    (shape : ℕ → ℕ → (Bit → Bool) → Bool → State) (p : ℕ → Bool)
    (n B : ℕ)
    (dec : ∀ a j f h, write (shape (a+1) j f h) r a = shape a j f h)
    (step : ∀ a j f h, j < n → ∃ flags,
      (body (shape a j f h)).1 = shape a (j+1) flags (h || p j) ∧
        (body (shape a j f h)).2 ≤ B)
    (count start : ℕ) (hbound : start+count ≤ n) (f : Bit → Bool) (hit : Bool) :
    ∃ flags,
      (repeatRun r body count (shape count start f hit)).1 =
        shape 0 (start+count) flags (hit || acc count start p) ∧
      (repeatRun r body count (shape count start f hit)).2 ≤ count*(B+1)+1 := by
  induction count generalizing start f hit with
  | zero => exact ⟨f, by simp [repeatRun, acc_zero]⟩
  | succ count ih =>
    obtain ⟨flags, hv, ht⟩ := step count start f hit (by omega)
    obtain ⟨flags', hv', ht'⟩ := ih (start+1) (by omega) flags (hit || p start)
    have he : start+1+count = start+(count+1) := by omega
    refine ⟨flags', ?_, ?_⟩
    · simp only [repeatRun, dec, hv, hv', he, acc_succ, Bool.or_assoc]
    · simp only [repeatRun, dec, hv, Nat.succ_mul]
      omega

/-- Weighted microstep bound for a single three-read operation. -/
def testBudget (n : ℕ) : ℕ := 32*(n+1)^2

private theorem test_cost (n a b c i j k : ℕ) (bits : List Bool) (f : Bit → Bool) (hit : Bool)
    (hi : i < n) (hj : j < n) (hk : k < n) :
    (run bits test (normal n a b c (i*n) (j*n) j k 0 f hit)).2 ≤ testBudget n := by
  have hi' := Nat.mul_le_mul_right n (show i ≤ n by omega)
  have hj' := Nat.mul_le_mul_right n (show j ≤ n by omega)
  have hb : testBudget n = 32*(n*n)+64*n+32 := by unfold testBudget; ring
  rw [hb]
  simp [test, run, write, normal, normalCounterValues, Function.update]
  omega

private theorem innerLoop (n a b i j count start : ℕ) (bits : List Bool)
    (f : Bit → Bool) (hit : Bool) (hi : i < n) (hj : j < n) (h : start+count ≤ n) :
    ∃ flags,
      (repeatRun .inner (run bits test) count
        (normal n a b count (i*n) (j*n) j start 0 f hit)).1 =
        normal n a b 0 (i*n) (j*n) j (start+count) 0 flags
          (hit || acc count start (rowTest n bits i j)) ∧
      (repeatRun .inner (run bits test) count
        (normal n a b count (i*n) (j*n) j start 0 f hit)).2 ≤
        count*(testBudget n+1)+1 := by
  apply repeat_spec .inner _ (fun c k fs h => normal n a b c (i*n) (j*n) j k 0 fs h)
    (rowTest n bits i j) n (testBudget n) _ _ count start h f hit
  · intro t k fs h
    refine state_ext ?_ rfl rfl
    funext r
    cases r <;> rfl
  · intro c k fs h hk
    obtain ⟨flags, hf⟩ := test_value n a b c i j k bits fs h
    exact ⟨flags, hf, test_cost n a b c i j k bits fs h hi hj hk⟩

private def rowHit (n : ℕ) (bits : List Bool) (i j : ℕ) : Bool :=
  acc n 0 (rowTest n bits i j)

def middleBudget (n : ℕ) : ℕ := n*(testBudget n+1) + 5*n + 7

private def middleTail : Code :=
  (Code.seq (.clear .columnK) (Code.seq (.inc .columnJ) (.addCopy .size .rowJ)))

private theorem middle_value (n a b i j : ℕ) (bits : List Bool) (f : Bit → Bool) (hit : Bool)
    (hi : i < n) (hj : j < n) :
    ∃ flags,
      (run bits middleStep (normal n a b 0 (i*n) (j*n) j 0 0 f hit)).1 =
        normal n a b 0 (i*n) ((j+1)*n) (j+1) 0 0 flags (hit || rowHit n bits i j) ∧
      (run bits middleStep (normal n a b 0 (i*n) (j*n) j 0 0 f hit)).2 ≤ middleBudget n := by
  let x := normal n a b 0 (i*n) (j*n) j 0 0 f hit
  let y := normal n a b n (i*n) (j*n) j 0 0 f hit
  let iter := repeatRun .inner (run bits test) n y
  obtain ⟨flags, hloop, hclock⟩ := innerLoop n a b i j n 0 bits f hit hi hj (by omega)
  have hl : iter.1 = normal n a b 0 (i*n) (j*n) j n 0 flags (hit || rowHit n bits i j) := by
    simpa only [iter, y, Nat.zero_add, rowHit] using hloop
  have ht : iter.2 ≤ n*(testBudget n+1)+1 := hclock
  have load : run bits (.addCopy .size .inner) x = (y, 2*n+2) := by
    refine Prod.ext ?_ rfl
    refine state_ext ?_ rfl rfl
    funext r
    cases r <;> simp [run, write, normal, normalCounterValues, Function.update, x, y]
  have loop : run bits (.repeat .inner test) y = iter := rfl
  have tail : run bits middleTail iter.1 =
      (normal n a b 0 (i*n) ((j+1)*n) (j+1) 0 0 flags (hit || rowHit n bits i j),
        (n+1) + (1 + (2*n+2))) := by
    rw [hl]
    refine Prod.ext ?_ rfl
    refine state_ext ?_ rfl rfl
    funext r
    cases r <;> simp [middleTail, run, write, normal, normalCounterValues, Function.update, Nat.add_mul]
  have whole : run bits middleStep x =
      let l := run bits (.addCopy .size .inner) x
      let p := run bits (.repeat .inner test) l.1
      let q := run bits middleTail p.1
      (q.1, l.2+(p.2+q.2)) := rfl
  simp only [load, loop, tail] at whole
  rw [whole]
  exact ⟨flags, rfl, by unfold middleBudget; omega⟩

private def planeHit (n : ℕ) (bits : List Bool) (i : ℕ) : Bool :=
  acc n 0 (rowHit n bits i)

private theorem middleLoop (n a i count start : ℕ) (bits : List Bool)
    (f : Bit → Bool) (hit : Bool) (hi : i < n) (h : start+count ≤ n) :
    ∃ flags,
      (repeatRun .middle (run bits middleStep) count
        (normal n a count 0 (i*n) (start*n) start 0 0 f hit)).1 =
        normal n a 0 0 (i*n) ((start+count)*n) (start+count) 0 0 flags
          (hit || acc count start (rowHit n bits i)) ∧
      (repeatRun .middle (run bits middleStep) count
        (normal n a count 0 (i*n) (start*n) start 0 0 f hit)).2 ≤
        count*(middleBudget n+1)+1 := by
  apply repeat_spec .middle _
    (fun c j fs h => normal n a c 0 (i*n) (j*n) j 0 0 fs h)
    (rowHit n bits i) n (middleBudget n) _ _ count start h f hit
  · intro c j fs h
    refine state_ext ?_ rfl rfl
    funext r
    cases r <;> rfl
  · intro c j fs h hj
    exact middle_value n a c i j bits fs h hi hj

def outerBudget (n : ℕ) : ℕ := n*(middleBudget n+1) + n*n + 5*n + 8

private def outerTail : Code :=
  (Code.seq (.clear .columnJ) (Code.seq (.clear .rowJ) (.addCopy .size .rowI)))

private theorem outer_value (n a i : ℕ) (bits : List Bool) (f : Bit → Bool) (hit : Bool)
    (hi : i < n) : ∃ flags,
    (run bits outerStep (normal n a 0 0 (i*n) 0 0 0 0 f hit)).1 =
      normal n a 0 0 ((i+1)*n) 0 0 0 0 flags (hit || planeHit n bits i) ∧
    (run bits outerStep (normal n a 0 0 (i*n) 0 0 0 0 f hit)).2 ≤ outerBudget n := by
  let x := normal n a 0 0 (i*n) 0 0 0 0 f hit
  let y := normal n a n 0 (i*n) 0 0 0 0 f hit
  let iter := repeatRun .middle (run bits middleStep) n y
  obtain ⟨flags, hloop, hclock⟩ := middleLoop n a i n 0 bits f hit hi (by omega)
  have hl : iter.1 = normal n a 0 0 (i*n) (n*n) n 0 0 flags (hit || planeHit n bits i) := by
    simpa only [iter, y, Nat.zero_mul, Nat.zero_add, planeHit] using hloop
  have ht : iter.2 ≤ n*(middleBudget n+1)+1 := by
    simpa only [iter, y, Nat.zero_mul] using hclock
  have load : run bits (.addCopy .size .middle) x = (y, 2*n+2) := by
    refine Prod.ext ?_ rfl
    refine state_ext ?_ rfl rfl
    funext r
    cases r <;> simp [run, write, normal, normalCounterValues, Function.update, x, y]
  have loop : run bits (.repeat .middle middleStep) y = iter := rfl
  have tail : run bits outerTail iter.1 =
      (normal n a 0 0 ((i+1)*n) 0 0 0 0 flags (hit || planeHit n bits i),
        (n+1) + ((n*n+1) + (2*n+2))) := by
    rw [hl]
    refine Prod.ext ?_ rfl
    refine state_ext ?_ rfl rfl
    funext r
    cases r <;> simp [outerTail, run, write, normal, normalCounterValues, Function.update, Nat.add_mul]
  have whole : run bits outerStep x =
      let l := run bits (.addCopy .size .middle) x
      let p := run bits (.repeat .middle middleStep) l.1
      let q := run bits outerTail p.1
      (q.1, l.2+(p.2+q.2)) := rfl
  simp only [load, loop, tail] at whole
  rw [whole]
  exact ⟨flags, rfl, by unfold outerBudget; omega⟩

private theorem outerLoop (n count start : ℕ) (bits : List Bool)
    (f : Bit → Bool) (hit : Bool) (h : start+count ≤ n) :
    ∃ flags,
      (repeatRun .outer (run bits outerStep) count
        (normal n count 0 0 (start*n) 0 0 0 0 f hit)).1 =
        normal n 0 0 0 ((start+count)*n) 0 0 0 0 flags
          (hit || acc count start (planeHit n bits)) ∧
      (repeatRun .outer (run bits outerStep) count
        (normal n count 0 0 (start*n) 0 0 0 0 f hit)).2 ≤
        count*(outerBudget n+1)+1 := by
  apply repeat_spec .outer _
    (fun c i fs h => normal n c 0 0 (i*n) 0 0 0 0 fs h)
    (planeHit n bits) n (outerBudget n) _ _ count start h f hit
  · intro c i fs h
    refine state_ext ?_ rfl rfl
    funext r
    cases r <;> rfl
  · intro c i fs h hi
    exact outer_value n c i bits fs h hi

/-- The operational upper bound in units of unary transfers, bit reads and
finite control transitions. It includes countdown tests and all loop resets. -/
def budget (n : ℕ) : ℕ := n*(outerBudget n+1) + 2*n + 3

theorem budget_polynomial (n : ℕ) :
    budget n = 32*n^5+64*n^4+39*n^3+13*n^2+11*n+3 := by
  unfold budget outerBudget middleBudget testBudget
  ring

private theorem program_spec (n : ℕ) (bits : List Bool) :
    (run bits program (initial n)).1.found = acc n 0 (planeHit n bits) ∧
    (run bits program (initial n)).1.reg = normalCounterValues n 0 0 0 (n*n) 0 0 0 0 ∧
    (run bits program (initial n)).2 ≤ budget n := by
  let y := normal n n 0 0 0 0 0 0 0 (fun _ => false) false
  let iter := repeatRun .outer (run bits outerStep) n y
  obtain ⟨flags, hv, ht⟩ := outerLoop n n 0 bits (fun _ => false) false (by omega)
  have hc : iter.2 ≤ n*(outerBudget n+1)+1 := by
    simpa only [iter, y, Nat.zero_mul] using ht
  have hf : iter.1.found = acc n 0 (planeHit n bits) := by
    simpa only [normal, Bool.false_or, iter, y, Nat.zero_mul] using congrArg State.found hv
  have hreg : iter.1.reg = normalCounterValues n 0 0 0 (n*n) 0 0 0 0 := by
    simpa only [normal, iter, y, Nat.zero_mul, Nat.zero_add]
      using congrArg State.reg hv
  have load : run bits (.addCopy .size .outer) (initial n) = (y,2*n+2) := by
    refine Prod.ext ?_ rfl
    refine state_ext ?_ rfl rfl
    funext r
    cases r <;> simp [run, write, normal, normalCounterValues, Function.update, initial, y]
  have loop : run bits (.repeat .outer outerStep) y = iter := rfl
  have whole : run bits program (initial n) =
      let a := run bits (.addCopy .size .outer) (initial n)
      let b := run bits (.repeat .outer outerStep) a.1
      (b.1,a.2+b.2) := rfl
  simp only [load, loop] at whole
  rw [whole]
  exact ⟨hf, hreg, by unfold budget; omega⟩

private theorem acc_eq_finRange (n : ℕ) (test : ℕ → Bool) :
    acc n 0 test = (List.finRange n).any (fun i => test i.val) := by
  apply Bool.eq_iff_iff.mpr
  simp only [acc, List.any_eq_true, List.mem_range, List.mem_finRange,
    Nat.zero_add, true_and]
  exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i,hi⟩,h⟩, fun ⟨i,h⟩ => ⟨i.val,i.isLt,h⟩⟩

/-- The abstract controller computes precisely the pinned adjacency scan. -/
theorem run_correct (n : ℕ) (bits : List Bool) :
    (!(run bits program (initial n)).1.found) = TriangleMatrixScan.free n bits := by
  rw [(program_spec n bits).1]
  simp only [planeHit, rowHit, acc_eq_finRange, rowTest, TriangleMatrixScan.free]

theorem run_cost (n : ℕ) (bits : List Bool) :
    (run bits program (initial n)).2 ≤ budget n :=
  (program_spec n bits).2.2

/-- At exit only the size and final row offset need clearing. -/
theorem run_exit_bank (n : ℕ) (bits : List Bool) :
    (run bits program (initial n)).1.reg = normalCounterValues n 0 0 0 (n*n) 0 0 0 0 :=
  (program_spec n bits).2.1

/-- Extend the scan by clearing both remaining counters. The physical caller
still owns the preserved matrix tape and performs the final Boolean output. -/
def cleanProgram : Code :=
  (Code.seq (program) (Code.seq (.clear .rowI) (.clear .size)))

theorem run_clean (n : ℕ) (bits : List Bool) :
    (run bits cleanProgram (initial n)).1.reg = (fun _ => 0) ∧
    (!(run bits cleanProgram (initial n)).1.found) = TriangleMatrixScan.free n bits ∧
    (run bits cleanProgram (initial n)).2 ≤ budget n + n*n + n + 2 := by
  let st := run bits program (initial n)
  change (write (write st.1 .rowI 0) .size 0).reg = (fun _ => 0) ∧
    (!st.1.found) = TriangleMatrixScan.free n bits ∧
    st.2 + ((st.1.reg .rowI + 1) + ((write st.1 .rowI 0).reg .size + 1)) ≤ _
  have h := run_exit_bank n bits
  change st.1.reg = _ at h
  refine ⟨?_, run_correct n bits, ?_⟩
  · funext r
    cases r <;> simp [write, h, normalCounterValues, Function.update]
  · have hc : st.2 ≤ budget n := run_cost n bits
    simp only [write, Function.update_of_ne (by decide : Counter.size ≠ Counter.rowI),
      h, normalCounterValues]
    omega

open OMA.S_wpc_graph_isomorphism_in_p

/-- Correctness on the official adjacency payload, including order zero. -/
theorem graph_correct (g : FiniteGraph) :
    (!(run (adjBits g) program (initial g.n)).1.found) = true ↔ g.graph.CliqueFree 3 := by
  rw [run_correct, TriangleMatrixScan.correct]

end GraphIsoResearch.TriangleCounterProgram


/- bundled TriangleCounterValidity -/

namespace GraphIsoResearch.TriangleCounterProgram

/-- Registers whose unary stack can change during this piece of code. -/
def writes : Code → Finset Counter
  | .empty | .record => ∅
  | .inc r | .clear r | .addCopy _ r => {r}
  | .read _ => {.index}
  | .seq a b => writes a ∪ writes b
  | .repeat r body => insert r (writes body)

/-- The countdown belongs to the loop. Preserving copies have disjoint ports. -/
def valid : Code → Bool
  | .seq a b => valid a && valid b
  | .repeat r body => decide (r ∉ writes body) && valid body
  | .addCopy src dst => decide (src ≠ dst)
  | _ => true

private theorem repeat_preserves (r q : Counter) (hr : q ≠ r)
    (body : State → State × ℕ) (preserves : ∀ s, (body s).1.reg q = s.reg q)
    (n : ℕ) (s : State) : (repeatRun r body n s).1.reg q = s.reg q := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [repeatRun]
    rw [ih, preserves]
    simp [write, Function.update_of_ne hr]

/-- Compilation may use any untouched counter as a caller-owned countdown. -/
theorem untouched (bits : List Bool) (c : Code) (q : Counter) (h : q ∉ writes c) (s : State) :
    (run bits c s).1.reg q = s.reg q := by
  induction c generalizing s with
  | empty | record => rfl
  | inc r | clear r | addCopy _ r =>
    have ne : q ≠ r := by simpa [writes] using h
    simp [run,write,Function.update_of_ne ne]
  | read b =>
    have ne : q ≠ .index := by simpa [writes] using h
    simp [run,write,Function.update_of_ne ne]
  | seq a b ia ib =>
    have ab : q ∉ writes a ∧ q ∉ writes b := by simpa [writes] using h
    exact (ib ab.2 _).trans (ia ab.1 s)
  | «repeat» r body ih =>
    have ab : q ≠ r ∧ q ∉ writes body := by simpa [writes] using h
    exact repeat_preserves r q ab.1 _ (ih ab.2) _ s

theorem program_valid : valid program = true := by decide

end GraphIsoResearch.TriangleCounterProgram


/- bundled TriangleCounterSimulation -/


namespace GraphIsoResearch.TriangleCounterSimulation

open TriangleCounterProgram StateTransition

/-- Every syntax occurrence gets disjoint labels. Two labels implement a
preserving copy, and three labels implement a read and its dispatch. -/
def Labels : Code → Type
  | .empty => Empty
  | .seq a b => Labels a ⊕ Labels b
  | .repeat _ body => Option (Labels body)
  | .addCopy .. => Bool
  | .read _ => Option Bool
  | _ => Unit

private def finiteLabels : (c : Code) → Fintype (Labels c)
  | .empty => inferInstanceAs (Fintype Empty)
  | .inc _ | .clear _ | .record => inferInstanceAs (Fintype Unit)
  | .addCopy .. => inferInstanceAs (Fintype Bool)
  | .read _ => inferInstanceAs (Fintype (Option Bool))
  | .seq a b =>
    letI := finiteLabels a
    letI := finiteLabels b
    inferInstanceAs (Fintype (Labels a ⊕ Labels b))
  | .repeat _ body =>
    letI := finiteLabels body
    inferInstanceAs (Fintype (Option (Labels body)))

instance labelsFintype (c : Code) : Fintype (Labels c) := finiteLabels c

private def decideLabels : (c : Code) → DecidableEq (Labels c)
  | .empty => inferInstanceAs (DecidableEq Empty)
  | .inc _ | .clear _ | .record => inferInstanceAs (DecidableEq Unit)
  | .addCopy .. => inferInstanceAs (DecidableEq Bool)
  | .read _ => inferInstanceAs (DecidableEq (Option Bool))
  | .seq a b =>
    letI := decideLabels a
    letI := decideLabels b
    inferInstanceAs (DecidableEq (Labels a ⊕ Labels b))
  | .repeat _ body =>
    letI := decideLabels body
    inferInstanceAs (DecidableEq (Option (Labels body)))

instance labelsDecidableEq (c : Code) : DecidableEq (Labels c) := decideLabels c

variable {L : Type}

/-- Entry label relative to a chosen continuation and an embedding of local
labels into the caller's label space. -/
def entry : (c : Code) → (Labels c ↪ L) → L → L
  | .empty, _, next => next
  | .seq a b, label, next =>
    entry a (Function.Embedding.inl.trans label)
      (entry b (Function.Embedding.inr.trans label) next)
  | .repeat _ _, labels, _ => labels none
  | .addCopy .., labels, _ => labels false
  | .read _, labels, _ => labels (some false)
  | .inc _, labels, _ | .clear _, labels, _ | .record, labels, _ => labels ()

/-- The structural compilation layer needs only a finite collection of
primitive implementations and their entry configuration constructor. -/
structure Backend (L σ I : Type) where
  config : L → State → σ
  step : (L → I) → σ → Option σ
  inc : Counter → L → I
  dec : Counter → L → L → I
  clear : Counter → L → L → I
  addCopy : Counter → Counter → (Bool ↪ L) → L → Bool → I
  read : Bit → (Option Bool ↪ L) → L → Option Bool → I
  record : L → I

variable {σ I : Type} (B : Backend L σ I)

/-- Generate code only on the labels reserved by this syntax occurrence. -/
def compile : (c : Code) → (Labels c ↪ L) → L → Labels c → I
  | .empty, _, _, l => Empty.elim l
  | .seq a b, labels, next, .inl l =>
    compile a (Function.Embedding.inl.trans labels)
      (entry b (Function.Embedding.inr.trans labels) next) l
  | .seq _ b, labels, next, .inr l =>
    compile b (Function.Embedding.inr.trans labels) next l
  | .repeat r body, labels, next, none =>
    B.dec r next (entry body (Function.Embedding.some.trans labels) (labels none))
  | .repeat _ body, labels, _, some l =>
    compile body (Function.Embedding.some.trans labels) (labels none) l
  | .inc r, _, next, _ => B.inc r next
  | .clear r, labels, next, _ => B.clear r (labels ()) next
  | .addCopy src dst, labels, next, l => B.addCopy src dst labels next l
  | .read b, labels, next, l => B.read b labels next l
  | .record, _, next, _ => B.record next


/-- A costed run reaches the specified configuration in exactly this many steps. -/
def Exact (f : σ → Option σ) (cost : ℕ) (a b : σ) : Prop :=
  (flip Option.bind f)^[cost] (some a) = some b

/-- Exact-cost contracts for the counter and matrix primitives on an arbitrary
surrounding program. -/
structure Sound (bits : List Bool) (p : L → I) : Prop where
  inc (r : Counter) (l next : L) (h : p l = B.inc r next) (s : State) :
    Exact (B.step p) 1 (B.config l s) (B.config next (run bits (.inc r) s).1)
  dec_zero (r : Counter) (l no yes : L) (h : p l = B.dec r no yes)
      (s : State) (hz : s.reg r = 0) :
    Exact (B.step p) 1 (B.config l s) (B.config no s)
  dec_succ (r : Counter) (l no yes : L) (h : p l = B.dec r no yes)
      (s : State) (k : ℕ) (hk : s.reg r = k+1) :
    Exact (B.step p) 1 (B.config l s) (B.config yes (write s r k))
  clear (r : Counter) (l next : L) (h : p l = B.clear r l next) (s : State) :
    Exact (B.step p) (run bits (.clear r) s).2
      (B.config l s) (B.config next (run bits (.clear r) s).1)
  addCopy (src dst : Counter) (ne : src ≠ dst) (ls : Bool ↪ L) (next : L)
      (h : ∀ l, p (ls l) = B.addCopy src dst ls next l) (s : State) :
    Exact (B.step p) (run bits (.addCopy src dst) s).2 (B.config (ls false) s)
      (B.config next (run bits (.addCopy src dst) s).1)
  read (b : Bit) (ls : Option Bool ↪ L) (next : L)
      (h : ∀ l, p (ls l) = B.read b ls next l) (s : State) :
    Exact (B.step p) (run bits (.read b) s).2 (B.config (ls (some false)) s)
      (B.config next (run bits (.read b) s).1)
  record (l next : L) (h : p l = B.record next) (s : State) :
    Exact (B.step p) 1 (B.config l s) (B.config next (run bits .record s).1)

private theorem sequence {f : σ → Option σ} {a z w : σ} {m n : ℕ}
    (h : Exact f m a z) (h' : Exact f n z w) : Exact f (m+n) a w := by
  unfold Exact at *
  rw [Nat.add_comm, Function.iterate_add_apply, h, h']

private theorem repeat_eval (bits : List Bool) (p : L → I) (S : Sound B bits p)
    (r : Counter) (loop bodyEntry next : L) (body : Code)
    (hdec : p loop = B.dec r next bodyEntry) (unt : r ∉ writes body)
    (runBody : ∀ s : State, Exact (B.step p) (run bits body s).2
      (B.config bodyEntry s) (B.config loop (run bits body s).1))
    (n : ℕ) (s : State) (hn : s.reg r = n) :
    Exact (B.step p) (repeatRun r (run bits body) n s).2 (B.config loop s)
      (B.config next (repeatRun r (run bits body) n s).1) := by
  induction n generalizing s with
  | zero => exact S.dec_zero r loop next bodyEntry hdec s hn
  | succ n ih =>
    let d := write s r n
    let a := run bits body d
    have hreg : a.1.reg r = n := by
      rw [show a.1.reg r = d.reg r from untouched bits body r unt d]
      simp [d, write]
    exact sequence (sequence (S.dec_succ r loop next bodyEntry hdec s n hn) (runBody d))
      (ih a.1 hreg)

/-- Compilation simulates every well-formed structured program within its
costed abstract budget, including the countdown loops. -/
theorem simulate (bits : List Bool) (p : L → I) (S : Sound B bits p)
    (c : Code) (validCode : valid c = true) (labels : Labels c ↪ L) (next : L)
    (agree : ∀ l, p (labels l) = compile B c labels next l) (s : State) :
    Exact (B.step p) (run bits c s).2 (B.config (entry c labels next) s)
      (B.config next (run bits c s).1) := by
  induction c generalizing next s with
  | empty => rfl
  | inc r => exact S.inc r _ next (agree ()) s
  | clear r => exact S.clear r _ next (agree ()) s
  | addCopy src dst =>
    exact S.addCopy src dst (by simpa [valid] using validCode) labels next agree s
  | read b => exact S.read b labels next agree s
  | record => exact S.record _ next (agree ()) s
  | seq a b ihA ihB =>
    have v : valid a = true ∧ valid b = true := by simpa [valid] using validCode
    let left := Function.Embedding.inl.trans labels
    let right := Function.Embedding.inr.trans labels
    let mid := entry b right next
    have ha : ∀ l, p (left l) = compile B a left mid l := fun l => agree (.inl l)
    have hb : ∀ l, p (right l) = compile B b right next l := fun l => agree (.inr l)
    exact sequence (ihA v.1 left mid ha s) (ihB v.2 right next hb (run bits a s).1)
  | «repeat» r body ih =>
    have v : r ∉ writes body ∧ valid body = true := by simpa [valid] using validCode
    let bodyLabels := Function.Embedding.some.trans labels
    let loop := labels none
    let start := entry body bodyLabels loop
    have hb : ∀ l, p (bodyLabels l) = compile B body bodyLabels loop l := fun l => agree (some l)
    exact repeat_eval B bits p S r loop start next body (agree none) v.1
      (fun s' => ih v.2 bodyLabels loop hb s') (s.reg r) s rfl

end GraphIsoResearch.TriangleCounterSimulation


/- bundled TriangleBitReader -/




/-! Read one bit at a unary index and restore the payload stack. -/

namespace GraphIsoResearch.TriangleBitReader

open Turing Turing.TM2

abbrev Key := Option Bool
abbrev Reg := Option Bool × Option Bool

def tape : Key := some false
def scratch : Key := some true
def index : Key := none

abbrev Alphabet : Key → Type := fun _ => Bool

/-- The first register slot holds the temporary symbol, and the second retains
the result throughout rewinding. -/
def instruction : Bool → Stmt Alphabet Bool Reg
  | false =>
    .pop index (fun v x => (x.map fun _ => false, v.2))
      (.branch (fun v => v.1.isNone)
        (.peek tape (fun _ x => (none, x)) (.goto (fun _ => true)))
        (.pop tape (fun v x => (x, v.2))
          (.branch (fun v => v.1.isNone)
            (.goto (fun _ => false))
            (.push scratch (fun v => v.1.getD false) (.goto (fun _ => false))))))
  | true =>
    .pop scratch (fun v x => (x, v.2))
      (.branch (fun v => v.1.isNone)
        .halt (.push tape (fun v => v.1.getD false) (.goto (fun _ => true))))

/-- The first label advances to the selected position and the second rewinds. -/
def machine : FinTM2 where
  K := Key
  k₀ := tape
  k₁ := tape
  Γ := Alphabet
  Λ := Bool
  main := false
  σ := Reg
  initialState := (none, none)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instruction

def cfg (label : Option Bool) (bits reverse : List Bool) (unary : List Bool)
    (reg : Reg) : machine.Cfg where
  l := label
  var := reg
  stk
    | none => unary
    | some false => bits
    | some true => reverse

private theorem cfg_eq {a b : machine.Cfg} (hl : a.l = b.l) (hv : a.var = b.var)
    (hs : a.stk = b.stk) : a = b := by cases a; cases b; congr

private theorem advance_cons (b : Bool) (bits reverse : List Bool) (unary : List Bool)
    (reg : Reg) :
    machine.step (cfg (some false) (b :: bits) reverse (true :: unary) reg) =
      some (cfg (some false) bits (b :: reverse) unary (some b, reg.2)) := by
  apply congrArg some
  apply cfg_eq <;> try rfl
  funext k
  cases k with
  | none => rfl
  | some k => cases k <;> rfl

private theorem advance_empty (reverse : List Bool) (unary : List Bool) (reg : Reg) :
    machine.step (cfg (some false) [] reverse (true :: unary) reg) =
      some (cfg (some false) [] reverse unary (none, reg.2)) := by
  apply congrArg some
  apply cfg_eq <;> try rfl
  funext k
  cases k with
  | none => rfl
  | some k => cases k <;> rfl

private theorem switch (bits reverse : List Bool) (reg : Reg) :
    machine.step (cfg (some false) bits reverse [] reg) =
      some (cfg (some true) bits reverse [] (none, bits.head?)) := by
  apply congrArg some
  apply cfg_eq <;> try rfl
  funext k
  cases k with
  | none => rfl
  | some k => cases k <;> rfl

private theorem rewind_cons (bits : List Bool) (b : Bool) (reverse : List Bool) (reg : Reg) :
    machine.step (cfg (some true) bits (b :: reverse) [] reg) =
      some (cfg (some true) (b :: bits) reverse [] (some b, reg.2)) := by
  apply congrArg some
  apply cfg_eq <;> try rfl
  funext k
  cases k with
  | none => rfl
  | some k => cases k <;> rfl

private theorem rewind_empty (bits : List Bool) (reg : Reg) :
    machine.step (cfg (some true) bits [] [] reg) =
      some (cfg none bits [] [] (none, reg.2)) := by
  apply congrArg some
  apply cfg_eq <;> try rfl
  funext k
  cases k with
  | none => rfl
  | some k => cases k <;> rfl

theorem scan (k : ℕ) (bits reverse : List Bool) (reg : Reg) :
    (flip Option.bind machine.step)^[k+1]
      (some (cfg (some false) bits reverse (List.replicate k true) reg)) =
      some (cfg (some true) (bits.drop k) ((bits.take k).reverse ++ reverse) []
        (none, (bits.drop k).head?)) := by
  induction k generalizing bits reverse reg with
  | zero => exact switch bits reverse reg
  | succ k ih =>
    rw [Nat.succ_add, Function.iterate_succ_apply]
    cases bits with
    | nil =>
      change (flip Option.bind machine.step)^[k+1]
        (machine.step (cfg (some false) [] reverse (true :: List.replicate k true) reg)) = _
      rw [advance_empty, ih]
      simp
    | cons b bits =>
      change (flip Option.bind machine.step)^[k+1]
        (machine.step (cfg (some false) (b :: bits) reverse (true :: List.replicate k true) reg)) = _
      rw [advance_cons, ih]
      simp [List.take_succ_cons, List.drop_succ_cons, List.reverse_cons, List.append_assoc]

theorem rewind (bits reverse : List Bool) (reg : Reg) :
    (flip Option.bind machine.step)^[reverse.length+1]
      (some (cfg (some true) bits reverse [] reg)) =
      some (cfg none (reverse.reverse ++ bits) [] [] (none, reg.2)) := by
  induction reverse generalizing bits reg with
  | nil => exact rewind_empty bits reg
  | cons b rest ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change (flip Option.bind machine.step)^[rest.length+1]
      (machine.step (cfg (some true) bits (b :: rest) [] reg)) = _
    rw [rewind_cons, ih]
    simp [List.reverse_cons, List.append_assoc]

def clock (k : ℕ) (bits : List Bool) : ℕ := (bits.take k).length + 1 + (k + 1)

theorem clock_eq (k : ℕ) (bits : List Bool) :
    clock k bits = k + min k bits.length + 2 := by
  rw [clock, List.length_take]
  omega

theorem clock_bound (k : ℕ) (bits : List Bool) : clock k bits ≤ k + bits.length + 2 := by
  rw [clock_eq]
  exact Nat.add_le_add_right (Nat.add_le_add_left (min_le_right _ _) _) _

/-- Read the zero-based index, returning none out of range. The tape is
restored exactly, and the unary counter and scratch stacks are both empty. -/
theorem run (k : ℕ) (bits : List Bool) (reg : Reg) :
    (flip Option.bind machine.step)^[clock k bits]
      (some (cfg (some false) bits [] (List.replicate k true) reg)) =
      some (cfg none bits [] [] (none, bits[k]?)) := by
  have h := scan k bits [] reg
  rw [List.append_nil] at h
  have hrew := rewind (bits.drop k) (bits.take k).reverse (none, (bits.drop k).head?)
  rw [List.length_reverse, List.reverse_reverse, List.take_append_drop] at hrew
  rw [clock, Function.iterate_add_apply, h, hrew]
  simp [List.head?_drop]

end GraphIsoResearch.TriangleBitReader


/- bundled MachinePorts -/

namespace GraphIsoResearch.MachinePorts

open GraphIsomorphismResearch.MachineSimulation
open Turing.TM2

variable {K J L P S T : Type} [DecidableEq K] [DecidableEq J] {A : K → Type} {B : J → Type}

/-- A subroutine's stack indices name distinct physical stacks. Local and
physical symbol alphabets agree through the supplied equivalences. -/
structure Ports (A : K → Type) (B : J → Type) where
  index : K ↪ J
  symbol : ∀ k, A k ≃ B (index k)

namespace Ports

variable (p : Ports A B)

/-- Install local stacks, retaining the caller's values everywhere else. -/
noncomputable def install (localStacks : ∀ k, List (A k)) (saved : ∀ j, List (B j))
    (j : J) : List (B j) := by
  classical
  exact if h : ∃ k, p.index k = j then
    h.choose_spec ▸ (localStacks h.choose).map (p.symbol h.choose)
  else saved j

omit [DecidableEq K] [DecidableEq J] in
theorem at_port (s : ∀ k, List (A k)) (saved : ∀ j, List (B j)) (k : K) :
    p.install s saved (p.index k) = (s k).map (p.symbol k) := by
  unfold install
  have h : ∃ i, p.index i = p.index k := ⟨k,rfl⟩
  rw [dif_pos h]
  have transport (i : K) (e : p.index i = p.index k) :
      (e ▸ (s i).map (p.symbol i)) = (s k).map (p.symbol k) := by
    obtain rfl := p.index.injective e
    rfl
  exact transport _ _

omit [DecidableEq K] [DecidableEq J] in
theorem off_port (s : ∀ k, List (A k)) (saved : ∀ j, List (B j)) (j : J)
    (h : ¬∃ k, p.index k = j) : p.install s saved j = saved j := by
  simp [install, h]

theorem install_update (s : ∀ k, List (A k)) (saved : ∀ j, List (B j)) (k : K) (xs : List (A k)) :
    p.install (Function.update s k xs) saved = Function.update (p.install s saved)
      (p.index k) (xs.map (p.symbol k)) := by
  funext j
  by_cases h : ∃ i, p.index i = j
  · obtain ⟨i, rfl⟩ := h
    by_cases hi : i = k
    · subst i; simp [at_port]
    · rw [at_port, Function.update_of_ne hi, Function.update_of_ne (fun he => hi (p.index.injective he)),
        at_port]
  · rw [off_port _ _ _ _ h, Function.update_of_ne (fun he => h ⟨k,he.symm⟩), off_port _ _ _ _ h]

omit [DecidableEq K] [DecidableEq J] in
theorem install_eq (s : ∀ k, List (A k)) (saved target : ∀ j, List (B j))
    (onPort : ∀ k, (s k).map (p.symbol k) = target (p.index k))
    (outside : ∀ j, (¬∃ k, p.index k = j) → saved j = target j) :
    p.install s saved = target := by
  funext j
  by_cases h : ∃ k, p.index k = j
  · obtain ⟨k,rfl⟩ := h
    exact (p.at_port s saved k).trans (onPort k)
  · exact (p.off_port s saved j h).trans (outside j h)

/-- Reuse any machine's finite register and label embeddings while assigning
its stacks to arbitrary distinct positions in the enclosing controller. -/
noncomputable def context (saved : ∀ j, List (B j)) (labels : L ↪ P) (ret : Option P)
    (reg : S → T) (read : T → S) (write : T → S → T)
    (hr : ∀ x, read (reg x) = x) (hw : ∀ x y, write (reg x) y = reg y) :
    Context A B L P S T where
  stack := p.index
  symbol := p.symbol
  label := labels
  reg := reg
  read := read
  write := write
  read_reg := hr
  write_reg := hw
  embedStacks s := p.install s saved
  lookup s := p.at_port s saved
  update s := p.install_update s saved
  finish := ret

theorem compile_saved (left right : ∀ j, List (B j)) (labels : L ↪ P) (ret : Option P)
    (reg : S → T) (read : T → S) (write : T → S → T)
    (hr : ∀ x, read (reg x) = x) (hw : ∀ x y, write (reg x) y = reg y)
    (q : Stmt A L S) :
    (p.context left labels ret reg read write hr hw).compile q =
    (p.context right labels ret reg read write hr hw).compile q := by
  induction q <;> simp_all [Context.compile, context] <;> rfl

end Ports
end GraphIsoResearch.MachinePorts


/- bundled TriangleReadPort -/


/-! Install a random-access read in a larger controller. -/

namespace GraphIsoResearch.TriangleReadPort

open Turing TM2 MachinePorts GraphIsomorphismResearch.MachineSimulation

variable {J P S : Type} [DecidableEq J] {A : J → Type}

abbrev Reg (S : Type) := S × TriangleBitReader.Reg

def idle (state : S) : Reg S := (state, none, none)

/-- The caller chooses stack ports and reserves two labels for the reader.
The halt of the private reader enters the caller's dispatch label. -/
noncomputable def context (ports : Ports TriangleBitReader.Alphabet A)
    (saved : ∀ j, List (A j)) (labels : Bool ↪ P) (ret : P) (state : S) :
    Context TriangleBitReader.Alphabet A Bool P TriangleBitReader.Reg (Reg S) :=
  ports.context saved labels (some ret)
    (fun reader => (state, reader)) Prod.snd (fun live reader => (live.1, reader))
    (fun _ => rfl) (fun _ _ => rfl)

private theorem compile_independent (ports : Ports TriangleBitReader.Alphabet A)
    (saved alternate : ∀ j, List (A j)) (labels : Bool ↪ P) (ret : P)
    (state other : S) (q : Stmt TriangleBitReader.Alphabet Bool TriangleBitReader.Reg) :
    (context ports saved labels ret state).compile q =
      (context ports alternate labels ret other).compile q := by
  induction q <;> simp only [Context.compile, *] <;> rfl

/-- Code for the reserved advance and rewind labels. -/
noncomputable def code (ports : Ports TriangleBitReader.Alphabet A)
    (labels : Bool ↪ P) (ret : P) (fallback : S) (label : Bool) :
    Stmt A P (Reg S) :=
  (context ports (fun _ => []) labels ret fallback).compile (TriangleBitReader.instruction label)

/-- Branch on the bit, optionally update caller state, and reset temporary
reader state. Missing bits count as false. -/
def dispatchWrite (write : S → Bool → S) (yes no : P) : Stmt A P (Reg S) :=
  .branch (fun reg => reg.2.2.getD false)
    (.load (fun reg => idle (write reg.1 true)) (.goto (fun _ => yes)))
    (.load (fun reg => idle (write reg.1 false)) (.goto (fun _ => no)))

def dispatch (yes no : P) : Stmt A P (Reg S) :=
  dispatchWrite (fun state _ => state) yes no

/-- Install the input tape and unary index with an empty reverse stack. -/
noncomputable def entering (ports : Ports TriangleBitReader.Alphabet A)
    (saved : ∀ j, List (A j)) (labels : Bool ↪ P) (ret : P) (state : S)
    (bits : List Bool) (k : ℕ) : Cfg A P (Reg S) :=
  (context ports saved labels ret state).cfg
    (TriangleBitReader.cfg (some false) bits [] (List.replicate k true) (none, none))

/-- Read leaves the tape intact and consumes the index. All off-port stacks
are retained, and the caller register and reader's idle state are restored. -/
noncomputable def returned (ports : Ports TriangleBitReader.Alphabet A)
    (saved : ∀ j, List (A j)) (label : P) (state : S) (bits : List Bool) :
    Cfg A P (Reg S) where
  l := some label
  var := idle state
  stk := ports.install (TriangleBitReader.cfg none bits [] [] (none, none)).stk saved

theorem runWrite (ports : Ports TriangleBitReader.Alphabet A) (saved : ∀ j, List (A j))
    (labels : Bool ↪ P) (ret yes no : P) (state fallback : S)
    (write : S → Bool → S) (program : P → Stmt A P (Reg S))
    (readCode : ∀ l, program (labels l) = code ports labels ret fallback l)
    (retCode : program ret = dispatchWrite write yes no)
    (bits : List Bool) (k : ℕ) :
    (flip Option.bind (step program))^[TriangleBitReader.clock k bits + 1]
      (some (entering ports saved labels ret state bits k)) =
      some (returned ports saved (if bits[k]?.getD false then yes else no)
        (write state (bits[k]?.getD false)) bits) := by
  let ctx := context ports saved labels ret state
  have compiled (l : Bool) :
      program (ctx.label l) = ctx.compile (TriangleBitReader.machine.m l) :=
    (readCode l).trans (compile_independent ports (fun _ => []) saved labels ret fallback state
      (TriangleBitReader.instruction l))
  have h := iterate_some ctx.cfg (g := step program)
    (fun {_ _} hs => ctx.simulate_step compiled hs) _
    (TriangleBitReader.run k bits (none, none))
  change (flip Option.bind (step program))^[TriangleBitReader.clock k bits]
    (some (entering ports saved labels ret state bits k)) =
      some (ctx.cfg (TriangleBitReader.cfg none bits [] [] (none, bits[k]?))) at h
  rw [Function.iterate_succ_apply', h]
  change step program (ctx.cfg (TriangleBitReader.cfg none bits [] [] (none, bits[k]?))) = _
  have retStep : step program (ctx.cfg (TriangleBitReader.cfg none bits [] [] (none, bits[k]?))) =
      some (stepAux (dispatchWrite write yes no) (state, none, bits[k]?)
        (ports.install (TriangleBitReader.cfg none bits [] [] (none, none)).stk saved)) := by
    change some (stepAux (program ret) (state, none, bits[k]?) _) = _
    rw [retCode]
    rfl
  rw [retStep]
  cases hbit : bits[k]?.getD false <;> simp only [dispatchWrite, stepAux, hbit, Bool.false_eq_true,
    ↓reduceIte, Bool.cond_false, Bool.cond_true] <;> rfl

theorem run (ports : Ports TriangleBitReader.Alphabet A) (saved : ∀ j, List (A j))
    (labels : Bool ↪ P) (ret yes no : P) (state fallback : S)
    (program : P → Stmt A P (Reg S))
    (readCode : ∀ l, program (labels l) = code ports labels ret fallback l)
    (retCode : program ret = dispatch yes no) (bits : List Bool) (k : ℕ) :
    (flip Option.bind (step program))^[TriangleBitReader.clock k bits + 1]
      (some (entering ports saved labels ret state bits k)) =
      some (returned ports saved (if bits[k]?.getD false then yes else no) state bits) :=
  runWrite ports saved labels ret yes no state fallback (fun v _ => v)
    program readCode retCode bits k

/-- The caller's existing physical bank already holds the specified tape and
index and has an empty scratch stack. -/
def Ready (ports : Ports TriangleBitReader.Alphabet A) (bank : ∀ j, List (A j))
    (bits : List Bool) (k : ℕ) : Prop :=
  ∀ j, ((TriangleBitReader.cfg (some false) bits [] (List.replicate k true) (none, none)).stk j).map
    (ports.symbol j) = bank (ports.index j)

omit [DecidableEq J] in
private theorem installed_input (ports : Ports TriangleBitReader.Alphabet A)
    (bank : ∀ j, List (A j)) (bits : List Bool) (k : ℕ)
    (ready : Ready ports bank bits k) :
    ports.install (TriangleBitReader.cfg (some false) bits [] (List.replicate k true)
      (none, none)).stk bank = bank :=
  ports.install_eq _ _ _ ready (fun _ _ => rfl)

private theorem installed_output (ports : Ports TriangleBitReader.Alphabet A)
    (bank : ∀ j, List (A j)) (bits : List Bool) (k : ℕ)
    (ready : Ready ports bank bits k) :
    ports.install (TriangleBitReader.cfg none bits [] [] (none, none)).stk bank =
      Function.update bank (ports.index TriangleBitReader.index) [] := by
  let input : ∀ j : TriangleBitReader.Key, List (TriangleBitReader.Alphabet j) :=
    (TriangleBitReader.cfg (some false) bits [] (List.replicate k true) (none, none)).stk
  have eq : (TriangleBitReader.cfg none bits [] [] (none, none)).stk =
      Function.update input TriangleBitReader.index [] := by
    funext j
    cases j with
    | none => rfl
    | some j => cases j <;> rfl
  rw (config := {transparency := .default})
    [eq, ports.install_update, installed_input ports bank bits k ready]
  rfl

/-- The read-and-branch starts on the caller bank itself and changes only the
physical index stack. The last transition resets the reader's register. -/
theorem runOnBankWrite (ports : Ports TriangleBitReader.Alphabet A)
    (bank : ∀ j, List (A j)) (labels : Bool ↪ P) (ret yes no : P)
    (state fallback : S) (write : S → Bool → S) (program : P → Stmt A P (Reg S))
    (readCode : ∀ l, program (labels l) = code ports labels ret fallback l)
    (retCode : program ret = dispatchWrite write yes no) (bits : List Bool) (k : ℕ)
    (ready : Ready ports bank bits k) :
    (flip Option.bind (step program))^[TriangleBitReader.clock k bits + 1]
      (some ⟨some (labels false), idle state, bank⟩) =
      some ⟨some (if bits[k]?.getD false then yes else no), idle (write state (bits[k]?.getD false)),
        Function.update bank (ports.index TriangleBitReader.index) []⟩ := by
  have hi : entering ports bank labels ret state bits k = ⟨some (labels false), idle state, bank⟩ :=
    congrArg (fun stores => Cfg.mk (some (labels false)) (idle state) stores)
      (installed_input ports bank bits k ready)
  have ho (label : P) : returned ports bank label (write state (bits[k]?.getD false)) bits =
      ⟨some label, idle (write state (bits[k]?.getD false)), Function.update bank (ports.index TriangleBitReader.index) []⟩ :=
    congrArg (fun stores => Cfg.mk (some label) (idle (write state (bits[k]?.getD false))) stores)
      (installed_output ports bank bits k ready)
  rw [← hi, runWrite ports bank labels ret yes no state fallback write program readCode retCode, ho]

theorem runOnBank (ports : Ports TriangleBitReader.Alphabet A)
    (bank : ∀ j, List (A j)) (labels : Bool ↪ P) (ret yes no : P)
    (state fallback : S) (program : P → Stmt A P (Reg S))
    (readCode : ∀ l, program (labels l) = code ports labels ret fallback l)
    (retCode : program ret = dispatch yes no) (bits : List Bool) (k : ℕ)
    (ready : Ready ports bank bits k) :
    (flip Option.bind (step program))^[TriangleBitReader.clock k bits + 1]
      (some ⟨some (labels false), idle state, bank⟩) =
      some ⟨some (if bits[k]?.getD false then yes else no), idle state,
        Function.update bank (ports.index TriangleBitReader.index) []⟩ :=
  runOnBankWrite ports bank labels ret yes no state fallback (fun v _ => v)
    program readCode retCode bits k ready

theorem clock_bound (k : ℕ) (bits : List Bool) :
    TriangleBitReader.clock k bits + 1 ≤ k + bits.length + 3 := by
  exact Nat.add_le_add_right (TriangleBitReader.clock_bound k bits) 1

end GraphIsoResearch.TriangleReadPort


/- bundled TriangleStructuralRead -/



/-! The read-and-dispatch subroutine in the structural compiler's register layout. -/

namespace GraphIsoResearch.TriangleStructuralRead

open Turing.TM2 MachinePorts GraphIsomorphismResearch.MachineSimulation
open GraphIsoResearch.MachinePairTransfer (atLabel)

variable {K L S : Type} [DecidableEq K]

abbrev Register (S : Type) := (S × Option Bool) × Option Bool

abbrev Program (K L S : Type) := L → Stmt (fun _ : K => Bool) L (Register S)

private def assoc (S : Type) : TriangleReadPort.Reg S ≃ Register S where
  toFun x := ((x.1, x.2.1), x.2.2)
  invFun x := (x.1.1, x.1.2, x.2)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private def changeRegister {A B : Type} (e : A ≃ B) :
    Context (fun _ : K => Bool) (fun _ : K => Bool) L L A B where
  stack := Function.Embedding.refl _
  symbol := fun _ => Equiv.refl _
  label := Function.Embedding.refl _
  reg := e
  read := e.symm
  write := fun _ a => e a
  read_reg := e.symm_apply_apply
  write_reg := fun _ _ => rfl
  embedStacks := id
  lookup := fun s k => (List.map_id (s k)).symm
  update := fun s k xs => by
    change Function.update s k xs = Function.update s k (xs.map id)
    rw [List.map_id]
  finish := none

private theorem compile_inverse {A B : Type} (e : A ≃ B)
    (q : Stmt (fun _ : K => Bool) L A) :
    (changeRegister e.symm).compile ((changeRegister e).compile q) = q := by
  induction q with
  | push k f q ih | peek k f q ih | pop k f q ih =>
    simp only [Context.compile, ih]
    simp [changeRegister]
  | load f q ih =>
    simp only [Context.compile, ih]
    simp [changeRegister]
  | branch f q r iq ir =>
    simp only [Context.compile, iq, ir]
    simp [changeRegister]
  | goto f => simp [Context.compile, changeRegister]
  | halt => rfl

noncomputable def code (ports : Ports TriangleBitReader.Alphabet (fun _ : K => Bool))
    (labels : Bool ↪ L) (ret : L) (fallback : S) (label : Bool) :
    Stmt (fun _ : K => Bool) L (Register S) :=
  (changeRegister (assoc S)).compile (TriangleReadPort.code ports labels ret fallback label)

def dispatch (write : S → Bool → S) (next : L) : Stmt (fun _ : K => Bool) L (Register S) :=
  (changeRegister (assoc S)).compile (TriangleReadPort.dispatchWrite write next next)

/-- The caller and temporary reader fields use the compiler's left-associated
register layout. At entry and return both temporary fields are empty. -/
theorem runOnBank (ports : Ports TriangleBitReader.Alphabet (fun _ : K => Bool))
    (bank : K → List Bool) (labels : Bool ↪ L) (ret next : L)
    (state fallback : S) (write : S → Bool → S) (program : Program K L S)
    (readCode : ∀ l, program (labels l) = code ports labels ret fallback l)
    (retCode : program ret = dispatch write next)
    (bits : List Bool) (k : ℕ) (ready : TriangleReadPort.Ready ports bank bits k) :
    (flip Option.bind (step program))^[TriangleBitReader.clock k bits + 1]
      (some (atLabel (labels false) (state, none) bank)) =
      some (atLabel next (write state (bits[k]?.getD false), none)
        (Function.update bank (ports.index TriangleBitReader.index) [])) := by
  let ctx : Context (fun _ : K => Bool) (fun _ : K => Bool) L L
      (TriangleReadPort.Reg S) (Register S) := changeRegister (assoc S)
  let source (label : L) := (changeRegister (assoc S).symm).compile (program label)
  have hs (label : L) : program (ctx.label label) = ctx.compile (source label) :=
    (compile_inverse (assoc S).symm (program label)).symm
  have sourceRead (label : Bool) :
      source (labels label) = TriangleReadPort.code ports labels ret fallback label := by
    change (changeRegister (assoc S).symm).compile (program (labels label)) = _
    rw [readCode, code, compile_inverse]
  have sourceReturn : source ret = TriangleReadPort.dispatchWrite write next next := by
    change (changeRegister (assoc S).symm).compile (program ret) = _
    rw [retCode, dispatch, compile_inverse]
  have h := TriangleReadPort.runOnBankWrite ports bank labels ret next next state fallback
    write source sourceRead sourceReturn bits k ready
  rw [ite_self] at h
  exact iterate_some ctx.cfg (fun {_ _} step => ctx.simulate_step hs step) _ h

section Leaf

open TriangleCounterProgram

abbrev Stack := Counter ⊕ Fin 3
abbrev Flags := (Bit → Bool) × Bool

def flags (s : State) : Flags := (s.bit, s.found)

def initialFlags : Flags := (fun _ => false, false)

@[simp] theorem flags_initial (n : ℕ) : flags (initial n) = initialFlags := rfl

def bank (matrix : List Bool) (s : State) : Stack → List Bool
  | .inl r => List.replicate (s.reg r) true
  | .inr d => if d = 0 then matrix else []

def readPorts : Ports TriangleBitReader.Alphabet (fun _ : Stack => Bool) where
  index :=
    { toFun := fun k => match k with
        | none => .inl .index
        | some false => .inr 0
        | some true => .inr 1
      inj' := by
        intro a b h
        cases a with
        | none => cases b with
          | none => rfl
          | some b => cases b <;> contradiction
        | some a =>
          cases b with
          | none => cases a <;> contradiction
          | some b => cases a <;> cases b <;> first | rfl | contradiction }
  symbol := fun _ => Equiv.refl Bool

def writeFlag (which : Bit) (before : Flags) (value : Bool) : Flags :=
  (Function.update before.1 which value, before.2)

theorem ready (matrix : List Bool) (s : State) :
    TriangleReadPort.Ready readPorts (bank matrix s) matrix (s.reg .index) := by
  intro j
  cases j with
  | none => exact List.map_id _
  | some j =>
    cases j
    · exact List.map_id _
    · rfl

private theorem atOffset_eq (bits : List Bool) (k : ℕ) :
    TriangleMatrixScan.atOffset bits k = (bits[k]?).getD false := by
  induction bits generalizing k with
  | nil => simp [TriangleMatrixScan.atOffset]
  | cons b bs ih => cases k <;> simp [TriangleMatrixScan.atOffset, ih]

theorem bank_clear_index (matrix : List Bool) (s : State) (which : Bit) :
    Function.update (bank matrix s) (.inl .index) [] =
      bank matrix (TriangleCounterProgram.run matrix (.read which) s).1 := by
  funext j
  cases j with
  | inl j =>
    by_cases h : j = .index
    · subst j
      simp [bank, TriangleCounterProgram.run, TriangleCounterProgram.write]
    · change Function.update (bank matrix s) (Sum.inl .index) [] (Sum.inl j) =
        List.replicate (Function.update s.reg .index 0 j) true
      rw [Function.update_of_ne (fun he => h (Sum.inl.inj he)), Function.update_of_ne h]
      rfl
  | inr j =>
    rw [Function.update_of_ne Sum.inr_ne_inl]
    rfl

/-- Simulate one abstract read leaf, including its exact cost and flag update. -/
theorem leaf (p : Program Stack L Flags) (labels : Bool ↪ L) (ret next : L)
    (fallback : Flags) (which : Bit)
    (readCode : ∀ l, p (labels l) = code readPorts labels ret fallback l)
    (returnCode : p ret = dispatch (writeFlag which) next)
    (matrix : List Bool) (s : State) :
    let result := TriangleCounterProgram.run matrix (.read which) s
    (flip Option.bind (step p))^[result.2]
      (some (atLabel (labels false) (flags s, none) (bank matrix s))) =
      some (atLabel next (flags result.1, none) (bank matrix result.1)) := by
  have run := runOnBank readPorts (bank matrix s) labels ret next (flags s)
    fallback (writeFlag which) p readCode returnCode matrix (s.reg .index) (ready matrix s)
  have hb := bank_clear_index matrix s which
  change Function.update (bank matrix s) (readPorts.index TriangleBitReader.index) [] = _ at hb
  rw [TriangleBitReader.clock_eq, hb, ← atOffset_eq] at run
  exact run

end Leaf

end GraphIsoResearch.TriangleStructuralRead


/- bundled TriangleCounterBackend -/




namespace GraphIsoResearch.TriangleCounterBackend
open Turing.TM2 StateTransition Function
open TriangleCounterProgram TriangleCounterCompile TriangleCounterSimulation TriangleStructuralRead
open GraphIsoResearch.MachinePairTransfer (atLabel)

variable {L : Type} [DecidableEq L]
abbrev Reg := TriangleStructuralRead.Register Flags
abbrev Instruction (L : Type) := Stmt (fun _ : Stack => Bool) L Reg

private def caller (s : State) : Flags × Option Bool := (flags s, none)

def stateAt (matrix : List Bool) (l : L) (s : State) : Cfg (fun _ : Stack => Bool) L Reg :=
  atLabel l (caller s) (bank matrix s)

def recordFlag (f : Flags × Option Bool) : Flags × Option Bool :=
  ((f.1.1, f.1.2 || (f.1.1 .first && f.1.1 .second && f.1.1 .third)), none)

private def fallback : Flags := (fun _ => false, false)

noncomputable def backend (matrix : List Bool) :
    Backend L (Cfg (fun _ : Stack => Bool) L Reg) (Instruction L) where
  config := stateAt matrix
  step := step
  inc := fun r next => incCode (.inl r) next
  dec := fun r no yes => decCode (.inl r) no yes
  clear := fun r loop next => clearCode (.inl r) loop next
  addCopy := fun src dst labels next b => copyCode (.inl src) (.inr 2) (.inl dst)
    (labels false) (labels true) next b
  read := fun b labels next flag => match flag with
    | none => TriangleStructuralRead.dispatch (writeFlag b) next
    | some a => TriangleStructuralRead.code readPorts (Function.Embedding.some.trans labels)
        (labels none) fallback a
  record := fun next => registerCode recordFlag next

private theorem bank_write (matrix : List Bool) (s : State) (r : Counter) (n : ℕ) :
    bank matrix (write s r n) = update (bank matrix s) (.inl r) (List.replicate n true) := by
  funext k
  cases k with
  | inl k =>
    by_cases h : k = r
    · subst k; simp [bank, write]
    · simp [bank, write, Function.update, h]
  | inr k => simp [bank]

private theorem flags_write (s : State) (r : Counter) (n : ℕ) : flags (write s r n) = flags s := rfl

omit [DecidableEq L] in
theorem sound (matrix : List Bool) (p : L → Instruction L) : Sound (backend matrix) matrix p where
  inc := by
    intro r l next hp s
    have h := inc_step p (.inl r) l next hp (caller s) (bank matrix s)
    change step p (stateAt matrix l s) = some (stateAt matrix next (write s r (s.reg r+1)))
    simpa [stateAt, caller, flags_write, bank_write, bank, List.replicate_succ] using h
  dec_zero := by
    intro r l no yes hp s hz
    have h := dec_zero p (.inl r) l no yes hp (caller s) (bank matrix s) (by simp [bank, hz])
    exact h
  dec_succ := by
    intro r l no yes hp s k hk
    have h := dec_succ p (.inl r) l no yes hp (caller s) (bank matrix s) true
      (List.replicate k true) (by simp [bank, hk, List.replicate_succ])
    change step p (stateAt matrix l s) = some (stateAt matrix yes (write s r k))
    simpa [stateAt, caller, flags_write, bank_write] using h
  clear := by
    intro r l next hp s
    have h := clear_run p (.inl r) l next hp (caller s) (bank matrix s)
      (List.replicate (s.reg r) true)
    simp only [List.length_replicate] at h
    have hs : update (bank matrix s) (.inl r) (List.replicate (s.reg r) true) = bank matrix s := by
      change update (bank matrix s) (.inl r) ((bank matrix s) (.inl r)) = _
      exact update_eq_self _ _
    rw [hs] at h
    change (flip Option.bind (step p))^[s.reg r+1] (some (stateAt matrix l s)) =
      some (stateAt matrix next (write s r 0))
    simpa [stateAt, caller, flags_write, bank_write] using h
  addCopy := by
    intro src dst hne labels next hp s
    have copyH : p (labels false) = copyCode (.inl src) (.inr 2) (.inl dst)
      (labels false) (labels true) next false := hp false
    have restoreH : p (labels true) = copyCode (.inl src) (.inr 2) (.inl dst)
      (labels false) (labels true) next true := hp true
    have h := addCopy_run p (by intro e; cases e) (by intro e; exact hne (Sum.inl.inj e))
      (by intro e; cases e) (labels false) (labels true) next copyH restoreH
      (caller s) (bank matrix s) (s.reg src) (List.replicate (s.reg dst) true)
    have startEq : MachineDuplicate.place3 (.inl src) (.inr (2 : Fin 3)) (.inl dst)
        (bank matrix s) (List.replicate (s.reg src) true) [] (List.replicate (s.reg dst) true) = bank matrix s := by
      change update (update (update (bank matrix s) (.inl src) ((bank matrix s) (.inl src)))
        (.inr 2) ((bank matrix s) (.inr 2))) (.inl dst) ((bank matrix s) (.inl dst)) = _
      rw [update_eq_self, update_eq_self, update_eq_self]
    rw [startEq] at h
    have endEq : MachineDuplicate.place3 (.inl src) (.inr (2 : Fin 3)) (.inl dst)
        (bank matrix s) (List.replicate (s.reg src) true) []
        (List.replicate (s.reg src) true ++ List.replicate (s.reg dst) true) =
        bank matrix (write s dst (s.reg dst+s.reg src)) := by
      rw [bank_write]
      change update (update (update (bank matrix s) (.inl src) ((bank matrix s) (.inl src)))
        (.inr 2) ((bank matrix s) (.inr 2))) (.inl dst)
        (List.replicate (s.reg src) true ++ List.replicate (s.reg dst) true) = _
      rw [update_eq_self, update_eq_self, ← List.replicate_add, Nat.add_comm]
    rw [endEq] at h
    have cost : (s.reg src+1)+(s.reg src+1) = (run matrix (.addCopy src dst) s).2 := by simp [run]; omega
    rw [cost] at h
    change (flip Option.bind (step p))^[(run matrix (.addCopy src dst) s).2]
      (some (stateAt matrix (labels false) s)) =
      some (stateAt matrix next (run matrix (.addCopy src dst) s).1)
    exact h
  read := by
    intro b labels next hp s
    have hs : ∀ k, p ((Function.Embedding.some.trans labels) k) =
        TriangleStructuralRead.code readPorts (Function.Embedding.some.trans labels) (labels none) fallback k := by
      intro k
      exact hp (some k)
    have hr : p (labels none) = TriangleStructuralRead.dispatch (writeFlag b) next := hp none
    have h := TriangleStructuralRead.leaf p (Function.Embedding.some.trans labels) (labels none)
      next fallback b hs hr matrix s
    exact h
  record := by
    intro l next hp s
    have h := register_step p recordFlag l next hp (caller s) (bank matrix s)
    have hb : bank matrix (run matrix .record s).1 = bank matrix s := by
      funext k
      cases k <;> rfl
    change step p (stateAt matrix l s) =
      some (atLabel next (flags (run matrix .record s).1, none) (bank matrix (run matrix .record s).1))
    rw [hb]
    simpa only [stateAt, caller, flags, recordFlag, run] using h

omit [DecidableEq L] in
/-- The generated instructions do not depend on the matrix stored in the bank. -/
theorem compile_eq (a b : List Bool) (c : Code) (labels : Labels c ↪ L)
    (next : L) (l : Labels c) :
    compile (backend a) c labels next l = compile (backend b) c labels next l := by
  induction c generalizing next with
  | empty => exact nomatch l
  | seq x y ihx ihy =>
    cases l with
    | inl l => exact ihx _ _ l
    | inr l => exact ihy _ _ l
  | «repeat» r body ih =>
    cases l with
    | none => rfl
    | some l => exact ih _ _ l
  | inc r => rfl
  | clear r => rfl
  | addCopy src dst => rfl
  | read flag => cases l <;> rfl
  | record => rfl

omit [DecidableEq L] in
/-- Any valid structured program compiled with matrix-independent instructions
executes on the concrete Bool stacks in exactly its abstract cost. -/
theorem execute (matrix : List Bool) (p : L → Instruction L) (c : Code)
    (validCode : valid c = true) (labels : Labels c ↪ L) (next : L)
    (agree : ∀ l, p (labels l) = compile (backend []) c labels next l) (s : State) :
    (flip Option.bind (step p))^[(run matrix c s).2]
      (some (stateAt matrix (entry c labels next) s)) =
      some (stateAt matrix next (run matrix c s).1) := by
  have compiled : ∀ l, p (labels l) = compile (backend matrix) c labels next l := by
    intro l
    exact (agree l).trans (compile_eq [] matrix c labels next l)
  exact TriangleCounterSimulation.simulate (backend matrix) matrix p (sound matrix p)
    c validCode labels next compiled s

end GraphIsoResearch.TriangleCounterBackend


/- bundled MachineRetain -/


namespace GraphIsoResearch.MachineRetain

open Turing Turing.MachineStacks GraphIsomorphismResearch.MachineSimulation MachinePorts
open MachineComposition

variable (M N : FinTM2) (bridge : M.Γ M.k₁ ≃ N.Γ N.k₀)

private def ports : Ports N.Γ (Alphabet M N) where
  index := rightIndex M N
  symbol := rightAlphabet M N bridge

/-- The right program has sole use of its local stacks. All other stacks
keep their left-program contents. -/
noncomputable def after (s : Stacks M.Γ) :
    Context N.Γ (Alphabet M N) N.Λ (M.Λ ⊕ N.Λ) N.σ (M.σ × N.σ) :=
  (ports M N bridge).context (leftStacks M N s) Function.Embedding.inr none
    (fun v => (M.initialState,v)) Prod.snd (fun _ v => (M.initialState,v))
    (fun _ => rfl) (fun _ _ => rfl)

private theorem same_code (s : Stacks M.Γ) (q : N.Stmt) :
    (rightContext M N bridge).compile q = (after M N bridge s).compile q := by
  induction q <;> simp only [Context.compile, *] <;> rfl

def endState (s : Stacks M.Γ) : M.Cfg where
  l := none
  var := M.initialState
  stk := s

private theorem cfg_eq {a b : (machine M N bridge).Cfg} (h₁ : a.l = b.l) (h₂ : a.var = b.var)
    (hs : a.stk = b.stk) : a = b := by cases a; cases b; congr

theorem switch (s : Stacks M.Γ) :
    (leftContext M N).cfg (endState M s) = (after M N bridge s).cfg
      (initList N ((s M.k₁).map bridge)) := by
  apply cfg_eq M N bridge <;> try rfl
  funext j
  change leftStacks M N s j = (ports M N bridge).install _ (leftStacks M N s) j
  by_cases h : ∃ k, (ports M N bridge).index k = j
  · obtain ⟨k,rfl⟩ := h
    rw [(ports M N bridge).at_port]
    change leftStacks M N s (rightIndex M N k) =
      ((initList N ((s M.k₁).map bridge)).stk k).map (rightAlphabet M N bridge k)
    rw [initList_stacks]
    have common := congrFun (stacks_bridge M N bridge (s M.k₁)) (rightIndex M N k)
    rw [rightStacks_get, initList_stacks, haltList_stacks] at common
    rw [← common]
    by_cases hk : k = N.k₀
    · subst k; rw [rightIndex_shared]; exact (only_self (A := M.Γ) M.k₁ (s M.k₁)).symm
    · rw [rightIndex_private M N hk]
      rfl
  · exact ((ports M N bridge).off_port _ _ _ h).symm

/-- Compose arbitrary partial machine traces through their shared stack.
Private stacks may contain saved input and output at the transfer of control. -/
theorem run {x : M.Cfg} {s : Stacks M.Γ} {y : N.Cfg} {a b : ℕ}
    (first : (flip Option.bind M.step)^[a] (some x) = some (endState M s))
    (second : (flip Option.bind N.step)^[b] (some (initList N ((s M.k₁).map bridge))) = some y) :
    (flip Option.bind (machine M N bridge).step)^[b+a] (some ((leftContext M N).cfg x)) =
      some ((after M N bridge s).cfg y) := by
  let J := machine M N bridge
  have ha := iterate_some (leftContext M N).cfg (g := J.step)
    (fun {_ _} h => (leftContext M N).simulate_step (M' := J.m) (fun _ => rfl) h) _ first
  have hb := iterate_some (after M N bridge s).cfg (g := J.step)
    (fun {_ _} h => (after M N bridge s).simulate_step (M' := J.m)
      (fun l => same_code M N bridge s (N.m l)) h) _ second
  rw (config := {transparency := .default}) [Function.iterate_add_apply, ha, switch]
  exact hb

end GraphIsoResearch.MachineRetain


/- bundled LiftHeader -/


/-! A streaming bit-header transform for the size lift n ↦ 8n+14. -/
namespace GraphIsoResearch.LiftHeader
open Computability

def increment : List Bool → List Bool
  | [] => [true]
  | false :: xs => true :: xs
  | true :: xs => false :: increment xs

lemma increment_pos (p : PosNum) :
    increment (encodePosNum p) = encodePosNum p.succ := by
  induction p with
  | one => rfl
  | bit0 p ih => rfl
  | bit1 p ih => simp [encodePosNum, increment, PosNum.succ, ih]

theorem increment_encode (n : ℕ) : increment (encodeNat n) = encodeNat (n+1) := by
  unfold encodeNat
  rw [Nat.cast_add_one, Num.add_one]
  cases h : (n : Num) with
  | zero => rfl
  | pos p => exact increment_pos p

theorem lifted_header (n : ℕ) :
    encodeNat (8*n+14) = [false,true,true] ++ encodeNat (n+1) := by
  have hn : ((n+1 : ℕ) : Num) ≠ 0 := by
    intro h
    have := congrArg (fun x : Num => (x : ℕ)) h
    simp at this
  cases hp : ((n+1 : ℕ) : Num) with
  | zero => exact (hn hp).elim
  | pos p =>
    have hnval : (p : ℕ) = n+1 := by
      have h := congrArg (fun x : Num => (x : ℕ)) hp
      simpa using h.symm
    have he : ((8*n+14 : ℕ) : Num) = Num.pos (PosNum.bit0 (PosNum.bit1 (PosNum.bit1 p))) := by
      apply Num.to_nat_inj.mp
      simp only [Num.to_of_nat, Num.cast_pos, PosNum.cast_bit0, PosNum.cast_bit1]
      omega
    unfold encodeNat
    rw [he, hp]
    rfl

theorem stream_header (n : ℕ) :
    [false,true,true] ++ increment (encodeNat n) = encodeNat (8*n+14) := by
  rw [increment_encode, lifted_header]

end GraphIsoResearch.LiftHeader


/- bundled LiftHeaderMachine -/




/-! A finite stack machine for little-endian binary increment. -/
namespace GraphIsoResearch.LiftHeaderMachine
open Turing Turing.TM2 Polynomial
open GraphIsoResearch.LiftHeader

private def carryStmt : Stmt (fun _ : Bool => Bool) Bool (Option Bool) :=
  .pop false (fun _ x => x)
    (.branch Option.isNone
      (.push true (fun _ => true) .halt)
      (.branch (fun r => r.getD false)
        (.push true (fun _ => false) (.goto (fun _ => true)))
        (.push true (fun _ => true) (.goto (fun _ => false)))))

private def copyStmt : Stmt (fun _ : Bool => Bool) Bool (Option Bool) :=
  .pop false (fun _ x => x)
    (.branch Option.isNone .halt
      (.push true (fun r => r.getD false) (.goto (fun _ => false))))

def machine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := fun _ => Bool
  Λ := Bool
  main := true
  σ := Option Bool
  initialState := none
  m := fun l => if l then carryStmt else copyStmt

def scanning (phase : Bool) (input output : List Bool) (reg : Option Bool) : machine.Cfg where
  l := some phase
  var := reg
  stk | false => input | true => output

private theorem cfg_eq {a b : machine.Cfg} (hl : a.l = b.l) (hv : a.var = b.var)
    (hs : a.stk = b.stk) : a = b := by
  cases a; cases b; congr

private theorem scan_init (xs : List Bool) : scanning true xs [] none = initList machine xs := by
  apply cfg_eq <;> try rfl
  funext k; cases k <;> rfl

private theorem step_carry_nil (acc : List Bool) (reg : Option Bool) :
    machine.step (scanning true [] acc reg) = some (haltList machine (true :: acc)) := by
  apply congrArg some
  apply cfg_eq <;> try rfl
  funext k; cases k <;> rfl

private theorem step_carry_true (xs acc : List Bool) (reg : Option Bool) :
    machine.step (scanning true (true :: xs) acc reg) = some (scanning true xs (false :: acc) (some true)) := by
  apply congrArg some
  apply cfg_eq <;> try rfl
  funext k; cases k <;> rfl

private theorem step_carry_false (xs acc : List Bool) (reg : Option Bool) :
    machine.step (scanning true (false :: xs) acc reg) = some (scanning false xs (true :: acc) (some false)) := by
  apply congrArg some
  apply cfg_eq <;> try rfl
  funext k; cases k <;> rfl

private theorem step_copy_nil (acc : List Bool) (reg : Option Bool) :
    machine.step (scanning false [] acc reg) = some (haltList machine acc) := by
  apply congrArg some
  apply cfg_eq <;> try rfl
  funext k; cases k <;> rfl

private theorem step_copy_cons (x : Bool) (xs acc : List Bool) (reg : Option Bool) :
    machine.step (scanning false (x :: xs) acc reg) = some (scanning false xs (x :: acc) (some x)) := by
  apply congrArg some
  apply cfg_eq <;> try rfl
  funext k; cases k <;> rfl

theorem run_copy (xs acc : List Bool) (reg : Option Bool) :
    (flip Option.bind machine.step)^[xs.length + 1] (some (scanning false xs acc reg)) =
      some (haltList machine (xs.reverse ++ acc)) := by
  induction xs generalizing acc reg with
  | nil =>
    change machine.step (scanning false [] acc reg) = _
    simpa using step_copy_nil acc reg
  | cons x xs ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change (flip Option.bind machine.step)^[xs.length + 1]
      (machine.step (scanning false (x::xs) acc reg)) = _
    rw [step_copy_cons, ih, List.reverse_cons, List.append_assoc]
    rfl

theorem run_carry (xs acc : List Bool) (reg : Option Bool) :
    (flip Option.bind machine.step)^[xs.length + 1] (some (scanning true xs acc reg)) =
      some (haltList machine ((increment xs).reverse ++ acc)) := by
  induction xs generalizing acc reg with
  | nil =>
    change machine.step (scanning true [] acc reg) = some (haltList machine (true :: acc))
    exact step_carry_nil acc reg
  | cons x xs ih =>
    cases x with
    | false =>
      rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
      change (flip Option.bind machine.step)^[xs.length + 1]
        (machine.step (scanning true (false::xs) acc reg)) = _
      rw [step_carry_false, run_copy]
      simp [increment, List.reverse_cons, List.append_assoc]
    | true =>
      rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
      change (flip Option.bind machine.step)^[xs.length + 1]
        (machine.step (scanning true (true::xs) acc reg)) = _
      rw [step_carry_true, ih]
      simp [increment, List.reverse_cons, List.append_assoc]

def outputs (xs : List Bool) :
    TM2OutputsInTime machine xs (some (increment xs).reverse) (xs.length + 1) where
  steps := xs.length + 1
  evals_in_steps := by
    rw [← scan_init]
    change (flip Option.bind machine.step)^[xs.length + 1] (some (scanning true xs [] none)) =
      some (haltList machine (increment xs).reverse)
    simpa only [List.append_nil] using run_carry xs [] none
  steps_le_m := le_rfl

noncomputable def carryCompute :
    TM2ComputableInPolyTime (id : List Bool → List Bool) id (fun xs => (increment xs).reverse) where
  tm := machine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := X + 1
  outputsFun xs := by
    change TM2OutputsInTime machine (xs.map id) (some ((increment xs).reverse.map id)) _
    rw (config := { transparency := .default }) [List.map_id, List.map_id]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    exact outputs xs

noncomputable def compute :
    TM2ComputableInPolyTime (id : List Bool → List Bool) id increment := by
  have h := GraphIsoResearch.MachineComposition.compose carryCompute
    (GraphIsoResearch.StreamTransferMachine.compute Bool)
  simpa only [Function.comp_def, List.reverse_reverse] using h

/-- The composed machine increments a canonical little-endian natural codeword,
    including the empty representation of zero. -/
noncomputable def computeNat :
    TM2ComputableInPolyTime Computability.encodeNat Computability.encodeNat (fun n : ℕ => n+1) := by
  refine { compute with outputsFun := ?_ }
  intro n
  simpa only [id_eq, increment_encode] using compute.outputsFun (Computability.encodeNat n)

/-- Prepend the three low bits in one TM2 statement. -/
def prefixMachine : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Unit
  initialState := ()
  m := fun _ => .push () (fun _ => true)
    (.push () (fun _ => true) (.push () (fun _ => false) .halt))

def prefixOutputs (xs : List Bool) :
    TM2OutputsInTime prefixMachine xs (some ([false,true,true] ++ xs)) 1 where
  steps := 1
  evals_in_steps := by
    change prefixMachine.step (initList prefixMachine xs) =
      some (haltList prefixMachine ([false,true,true] ++ xs))
    rfl
  steps_le_m := le_rfl

noncomputable def prefixCompute :
    TM2ComputableInPolyTime (id : List Bool → List Bool) id (fun xs => [false,true,true] ++ xs) where
  tm := prefixMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 1
  outputsFun xs := by
    change TM2OutputsInTime prefixMachine (xs.map id) (some (([false,true,true] ++ xs).map id)) _
    rw (config := { transparency := .default }) [List.map_id, List.map_id]
    simp only [Polynomial.eval_one]
    exact prefixOutputs xs

noncomputable def streamCompute :
    TM2ComputableInPolyTime (id : List Bool → List Bool) id
      (fun xs => [false,true,true] ++ increment xs) := by
  have h := GraphIsoResearch.MachineComposition.compose compute prefixCompute
  simpa only [Function.comp_def] using h

/-- The complete machine transforms canonical natural codewords for n into
    the canonical codeword for 8n+14, within a stated polynomial time. -/
noncomputable def liftedNatCompute :
    TM2ComputableInPolyTime Computability.encodeNat Computability.encodeNat (fun n : ℕ => 8*n+14) := by
  refine { streamCompute with outputsFun := ?_ }
  intro n
  simpa only [id_eq, stream_header] using streamCompute.outputsFun (Computability.encodeNat n)

end GraphIsoResearch.LiftHeaderMachine


/- bundled LiftDelimiterMachine -/



/-! A linear-time TM2 for the official self-delimiting word framing. -/

namespace GraphIsoResearch.LiftDelimiterMachine

open Turing Turing.TM2 Turing.MachineStacks Polynomial
open OMA.S_wpc_graph_isomorphism_in_p (delimit delimit_length)

private def run : Stmt (fun _ : Bool => Bool) Unit (Option Bool) :=
  .pop false (fun _ bit => bit)
    (.branch Option.isNone
      (.push true (fun _ => false) .halt)
      (.push true (fun _ => true)
        (.push true (fun bit => bit.getD false) (.load (fun _ => none) (.goto (fun _ => ()))))))

/-- Write the delimiter frame in reverse order on the second stack. -/
def rawMachine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m := fun _ => run

private def scan (xs acc : List Bool) : rawMachine.Cfg where
  l := some ()
  var := none
  stk
    | false => xs
    | true => acc

private theorem cfg_eq {a b : rawMachine.Cfg} (hl : a.l = b.l) (hv : a.var = b.var)
    (hs : a.stk = b.stk) : a = b := by
  cases a
  cases b
  congr

private theorem scan_init (xs : List Bool) : scan xs [] = initList rawMachine xs := by
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    cases k <;> rfl

private theorem scan_nil (acc : List Bool) :
    rawMachine.step (scan [] acc) = some (haltList rawMachine (false :: acc)) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    cases k <;> rfl

private theorem scan_cons (b : Bool) (xs acc : List Bool) :
    rawMachine.step (scan (b :: xs) acc) = some (scan xs (b :: true :: acc)) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    cases k <;> rfl

private theorem scan_run (xs acc : List Bool) :
    (flip Option.bind rawMachine.step)^[xs.length + 1] (some (scan xs acc)) =
      some (haltList rawMachine ((delimit xs).reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    change rawMachine.step (scan [] acc) = _
    exact scan_nil acc
  | cons b xs ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change (flip Option.bind rawMachine.step)^[xs.length + 1]
      (rawMachine.step (scan (b :: xs) acc)) = _
    rw [scan_cons, ih]
    simp only [delimit, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]

/-- The reversed frame costs one step per input bit and one terminator step. -/
def rawOutputs (xs : List Bool) :
    TM2OutputsInTime rawMachine xs (some (delimit xs).reverse) (xs.length + 1) where
  steps := xs.length + 1
  evals_in_steps := by
    rw [← scan_init]
    change (flip Option.bind rawMachine.step)^[xs.length + 1] (some (scan xs [])) =
      some (haltList rawMachine (delimit xs).reverse)
    simpa only [List.append_nil] using scan_run xs []
  steps_le_m := le_rfl

private abbrev reverseMachine := StreamTransferMachine.machine Bool

private def bridge : rawMachine.Γ rawMachine.k₁ ≃ reverseMachine.Γ reverseMachine.k₀ :=
  Equiv.refl Bool

/-- Feed the reversed frame directly into the verified reversal machine. -/
noncomputable def machine : FinTM2 :=
  MachineComposition.machine rawMachine reverseMachine bridge

noncomputable def inputAlphabet : machine.Γ machine.k₀ ≃ Bool :=
  (leftAlphabet rawMachine reverseMachine rawMachine.k₀).symm

noncomputable def outputAlphabet : machine.Γ machine.k₁ ≃ Bool :=
  (rightAlphabet rawMachine reverseMachine bridge reverseMachine.k₁).symm

/-- The two streaming passes, including the two terminating steps, take
at most three times the input length plus three steps. -/
noncomputable def outputs (xs : List Bool) :
    TM2OutputsInTime machine (xs.map inputAlphabet.invFun)
      (some ((delimit xs).map outputAlphabet.invFun)) (3 * xs.length + 3) := by
  have reverseRun : TM2OutputsInTime reverseMachine ((delimit xs).reverse.map bridge)
      (some (delimit xs)) ((delimit xs).length + 1) := by
    change TM2OutputsInTime reverseMachine ((delimit xs).reverse.map id)
      (some (delimit xs)) ((delimit xs).length + 1)
    rw (config := { transparency := .default }) [List.map_id]
    simpa only [List.reverse_reverse, List.length_reverse]
      using StreamTransferMachine.outputs Bool (delimit xs).reverse
  have combined := MachineComposition.outputs rawMachine reverseMachine bridge
    (rawOutputs xs) reverseRun
  have clock : (delimit xs).length + 1 + (xs.length + 1) = 3 * xs.length + 3 := by
    rw [delimit_length]
    omega
  change TM2OutputsInTime (MachineComposition.machine rawMachine reverseMachine bridge)
    (xs.map (leftAlphabet rawMachine reverseMachine rawMachine.k₀))
    (some ((delimit xs).map (rightAlphabet rawMachine reverseMachine bridge reverseMachine.k₁)))
    (3 * xs.length + 3)
  simpa only [clock] using combined

/-- The executable TM2 computes the official delimiter function in linear time. -/
noncomputable def compute : TM2ComputableInPolyTime (id : List Bool → List Bool) id delimit where
  tm := machine
  inputAlphabet := inputAlphabet
  outputAlphabet := outputAlphabet
  time := C 3 * X + C 3
  outputsFun xs := by
    simpa only [id, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      using outputs xs

end GraphIsoResearch.LiftDelimiterMachine


/- bundled LiftUnframeMachine -/



/-! A streaming parser for the official self-delimiting Bool framing. -/

namespace GraphIsoResearch.LiftUnframeMachine

open Turing Turing.TM2 Turing.MachineStacks Polynomial
open OMA.S_wpc_graph_isomorphism_in_p (delimit delimit_length)

private def clearHalt : Stmt (fun _ : Bool => Bool) Unit (Option Bool) :=
  .load (fun _ => none) .halt

private def run : Stmt (fun _ : Bool => Bool) Unit (Option Bool) :=
  .pop false (fun _ bit => bit)
    (.branch (fun marker => marker.getD false)
      (.pop false (fun _ bit => bit)
        (.branch Option.isNone
          clearHalt
          (.push true (fun bit => bit.getD false) (.load (fun _ => none) (.goto (fun _ => ()))))))
      clearHalt)

/-- Parse a framed field onto the output stack in reverse order. -/
def rawMachine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m := fun _ => run

/-- A running parser with a remaining input stream and an existing output buffer. -/
def scanning (input output : List Bool) : rawMachine.Cfg where
  l := some ()
  var := none
  stk
    | false => input
    | true => output

/-- Stopped at a field boundary, with the remaining suffix still available. -/
def stopped (input output : List Bool) : rawMachine.Cfg where
  l := none
  var := none
  stk
    | false => input
    | true => output

private theorem cfg_eq {a b : rawMachine.Cfg} (hl : a.l = b.l) (hv : a.var = b.var)
    (hs : a.stk = b.stk) : a = b := by
  cases a
  cases b
  congr

private theorem scan_init (xs : List Bool) : scanning xs [] = initList rawMachine xs := by
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    cases k <;> rfl

private theorem stopped_halt (ys : List Bool) : stopped [] ys = haltList rawMachine ys := by
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    cases k <;> rfl

private theorem step_marker (b : Bool) (tail acc : List Bool) :
    rawMachine.step (scanning (true :: b :: tail) acc) =
      some (scanning tail (b :: acc)) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    cases k <;> rfl

private theorem step_terminator (tail acc : List Bool) :
    rawMachine.step (scanning (false :: tail) acc) = some (stopped tail acc) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    cases k <;> rfl

/-- The parser consumes precisely one frame. It stops at the terminator,
leaves the suffix untouched, and prepends the reversed field to the buffer. -/
theorem run_scanning (field suffix acc : List Bool) :
    (flip Option.bind rawMachine.step)^[field.length + 1]
        (some (scanning (delimit field ++ suffix) acc)) =
      some (stopped suffix (field.reverse ++ acc)) := by
  induction field generalizing acc with
  | nil =>
    change rawMachine.step (scanning (false :: suffix) acc) = _
    exact step_terminator suffix acc
  | cons b field ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change (flip Option.bind rawMachine.step)^[field.length + 1]
      (rawMachine.step (scanning (true :: b :: (delimit field ++ suffix)) acc)) = _
    rw [step_marker, ih]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

/-- When there is no suffix, the parser reaches a standard halt configuration. -/
def rawOutputs (field : List Bool) :
    TM2OutputsInTime rawMachine (delimit field) (some field.reverse) (field.length + 1) where
  steps := field.length + 1
  evals_in_steps := by
    rw [← scan_init]
    change (flip Option.bind rawMachine.step)^[field.length + 1]
      (some (scanning (delimit field) [])) = some (haltList rawMachine field.reverse)
    simpa only [List.append_nil, stopped_halt] using run_scanning field [] []
  steps_le_m := le_rfl

private abbrev reverseMachine := StreamTransferMachine.machine Bool

private def bridge : rawMachine.Γ rawMachine.k₁ ≃ reverseMachine.Γ reverseMachine.k₀ :=
  Equiv.refl Bool

/-- Strip the frame and reverse the buffer to restore the original order. -/
noncomputable def machine : FinTM2 :=
  MachineComposition.machine rawMachine reverseMachine bridge

noncomputable def inputAlphabet : machine.Γ machine.k₀ ≃ Bool :=
  (leftAlphabet rawMachine reverseMachine rawMachine.k₀).symm

noncomputable def outputAlphabet : machine.Γ machine.k₁ ≃ Bool :=
  (rightAlphabet rawMachine reverseMachine bridge reverseMachine.k₁).symm

/-- The two passes take at most two times the field length plus two steps. -/
noncomputable def outputs (field : List Bool) :
    TM2OutputsInTime machine ((delimit field).map inputAlphabet.invFun)
      (some (field.map outputAlphabet.invFun)) (2 * field.length + 2) := by
  have reverseRun : TM2OutputsInTime reverseMachine (field.reverse.map bridge)
      (some field) (field.length + 1) := by
    change TM2OutputsInTime reverseMachine (field.reverse.map id) (some field) (field.length + 1)
    rw (config := { transparency := .default }) [List.map_id]
    simpa only [List.reverse_reverse, List.length_reverse]
      using StreamTransferMachine.outputs Bool field.reverse
  have combined := MachineComposition.outputs rawMachine reverseMachine bridge
    (rawOutputs field) reverseRun
  have clock : field.length + 1 + (field.length + 1) = 2 * field.length + 2 := by omega
  change TM2OutputsInTime (MachineComposition.machine rawMachine reverseMachine bridge)
    ((delimit field).map (leftAlphabet rawMachine reverseMachine rawMachine.k₀))
    (some (field.map (rightAlphabet rawMachine reverseMachine bridge reverseMachine.k₁)))
    (2 * field.length + 2)
  simpa only [clock] using combined

/-- Decode a well-framed word in time linear in its encoded length. -/
noncomputable def compute :
    TM2ComputableInPolyTime delimit (id : List Bool → List Bool) id where
  tm := machine
  inputAlphabet := inputAlphabet
  outputAlphabet := outputAlphabet
  time := X + 1
  outputsFun field := by
    simp only [id, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, delimit_length]
    have clock : 2 * field.length + 1 + 1 = 2 * field.length + 2 := by omega
    rw [clock]
    exact outputs field

end GraphIsoResearch.LiftUnframeMachine


/- bundled LiftPromise -/


namespace GraphIsoResearch.CompleteLift

open OMA.S_wpc_graph_isomorphism_in_p

/-- The four geometric promises of R1.H1 hold after flattening the lift
onto the exact vertex type used by the official encoding. -/
theorem query_promise (g : FiniteGraph) :
    (query g).n = 8 * g.n + 14 ∧ (query g).graph.Connected ∧
    (∀ u, 2 * (Nat.card ((query g).graph.neighborSet u) + 1) = (query g).n) ∧
    ∀ u v, ∃ p : (query g).graph.Walk u v, p.length ≤ 3 := by
  classical
  let e : (query g).graph ≃g encode (inputCone g.graph) := SimpleGraph.Iso.comap _ _
  refine ⟨by dsimp [query]; omega, e.connected_iff.mpr (encode_connected _), ?_, ?_⟩
  · intro u
    rw [Nat.card_congr (e.mapNeighborSet u), Nat.card_eq_fintype_card,
      SimpleGraph.card_neighborSet_eq_degree]
    have hd := encode_degree (inputCone g.graph) (e u)
    rw [hd]
    dsimp [query]
    omega
  · intro u v
    obtain ⟨p, hp⟩ := encode_walk_length (inputCone g.graph) (e u) (e v)
    let mapped : (query g).graph.Walk (e.symm (e u)) (e.symm (e v)) := p.map e.symm.toHom
    have bound : mapped.length ≤ 3 := by simpa only [mapped, SimpleGraph.Walk.length_map] using hp
    have hu : e.symm (e u) = u := e.toEquiv.left_inv u
    have hv : e.symm (e v) = v := e.toEquiv.left_inv v
    let short := fun (a b : Fin (query g).n) => ∃ q : (query g).graph.Walk a b, q.length ≤ 3
    exact (congrArg₂ short hu hv).mp ⟨mapped, bound⟩

/-- The same preprocessing machine supplies the continuation clause for every
Boolean algorithm, including algorithms specified only on the promise class. -/
theorem query_continuation
    (prep : Nonempty (Turing.TM2ComputableInPolyTime encodeGraphPair encodeGraphPair
      (fun p => (query p.1, query p.2)))) (a : FiniteGraph × FiniteGraph → Bool)
    (test : Nonempty (Turing.TM2ComputableInPolyTime encodeGraphPair encodeBool a)) :
    Nonempty (Turing.TM2ComputableInPolyTime encodeGraphPair encodeBool
      (fun p => a (query p.1, query p.2))) := by
  obtain ⟨m⟩ := prep
  obtain ⟨t⟩ := test
  exact ⟨MachineComposition.compose m t⟩

end GraphIsoResearch.CompleteLift


/- bundled LiftFramedHeader -/




namespace GraphIsoResearch.LiftFramedHeader

open GraphIsoResearch OMA.S_wpc_graph_isomorphism_in_p
open Turing

def sizeField (n : ℕ) := delimit (Computability.encodeNat n)

/-- A composite machine on the actual self-delimited order field. -/
noncomputable def compute :
    TM2ComputableInPolyTime sizeField sizeField (fun n : ℕ => 8*n+14) := by
  let unframe : TM2ComputableInPolyTime sizeField id Computability.encodeNat :=
    { LiftUnframeMachine.compute with outputsFun := fun n =>
        LiftUnframeMachine.compute.outputsFun (Computability.encodeNat n) }
  let resize := MachineComposition.compose unframe LiftHeaderMachine.streamCompute
  let reframe := MachineComposition.compose resize LiftDelimiterMachine.compute
  refine { reframe with outputsFun := ?_ }
  intro n
  simpa only [Function.comp_def, LiftHeader.stream_header, sizeField, id_eq] using reframe.outputsFun n

/-- Within an encoded graph the delimiter parser consumes just the size header,
leaving the full adjacency matrix followed by any caller-supplied suffix. -/
theorem scan_graph (g : FiniteGraph) (suffix acc : List Bool) :
    (flip Option.bind LiftUnframeMachine.rawMachine.step)^[(Computability.encodeNat g.n).length+1]
      (some (LiftUnframeMachine.scanning (encodeGraph g ++ suffix) acc)) =
      some (LiftUnframeMachine.stopped (adjBits g ++ suffix)
        ((Computability.encodeNat g.n).reverse ++ acc)) := by
  simpa only [encodeGraph, List.append_assoc] using
    LiftUnframeMachine.run_scanning (Computability.encodeNat g.n) (adjBits g ++ suffix) acc

end GraphIsoResearch.LiftFramedHeader


/- bundled LiftGraphStart -/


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


/- bundled LiftCounterMachine -/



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


/- bundled LiftGraphCount -/




namespace GraphIsoResearch.LiftGraphCount

open Turing Turing.TM2 MachinePorts GraphIsomorphismResearch.MachineSimulation
open OMA.S_wpc_graph_isomorphism_in_p

private abbrev Head := LiftGraphStart.machine
private abbrev Count := LiftCounterMachine.msbMachine
private abbrev Key := Fin 3 ⊕ Bool
private abbrev Labels := Fin 3 ⊕ Option Bool
private def alphabet : Key → Type
  | .inl _ => Bool
  | .inr _ => Unit

private def headPort : Ports Head.Γ alphabet where
  index := Function.Embedding.inl
  symbol _ := Equiv.refl _

private def countIndex : Option Bool → Key
  | none => .inl 1
  | some b => .inr b

private def countPort : Ports Count.Γ alphabet where
  index := ⟨countIndex, by intro a b h; cases a <;> cases b <;> simp_all [countIndex] <;> rfl⟩
  symbol k := by cases k <;> exact Equiv.refl _

private noncomputable def headContext (saved : ∀ i, List (alphabet i)) :
    Context Head.Γ alphabet Head.Λ Labels Head.σ (Bool × Bool) :=
  headPort.context saved Function.Embedding.inl (some (.inr none))
    (fun b => (b,false)) Prod.fst (fun _ b => (b,false)) (fun _ => rfl) (fun _ _ => rfl)

private noncomputable def countContext (saved : ∀ i, List (alphabet i)) :
    Context Count.Γ alphabet Count.Λ Labels Count.σ (Bool × Bool) :=
  countPort.context saved Function.Embedding.inr none id id (fun _ b => b)
    (fun _ => rfl) (fun _ _ => rfl)

noncomputable def machine : FinTM2 where
  K := Key
  k₀ := .inl 0
  k₁ := .inr false
  Γ := alphabet
  Λ := Labels
  main := .inl 0
  σ := Bool × Bool
  initialState := (false,false)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := Sum.elim (fun l => (headContext (fun _ => [])).compile (Head.m l))
    (fun l => (countContext (fun _ => [])).compile (Count.m l))

private def savedMatrix (matrix output : List Bool) : ∀ i, List (alphabet i)
  | .inl i => match i.val with | 0 => matrix | 2 => output | _ => []
  | .inr _ => []

private theorem cfg_eq {a b : machine.Cfg} (hl : a.l = b.l) (hv : a.var = b.var)
    (hs : a.stk = b.stk) : a = b := by cases a; cases b; congr

private theorem splice (bits matrix output : List Bool) :
    (headContext (fun _ => [])).cfg (LiftGraphStart.cfg none false matrix bits output) =
      (countContext (savedMatrix matrix output)).cfg (LiftCounterMachine.phase none false bits 0 0) := by
  refine cfg_eq (a := (headContext (fun _ => [])).cfg _) (b := (countContext _).cfg _) ?_ ?_ ?_
  · rfl
  · rfl
  funext j
  change headPort.install _ (fun _ => []) j = countPort.install _ (savedMatrix matrix output) j
  have notCount (i : Fin 3) (h : i ≠ 1) : ¬∃ k, countPort.index k = Sum.inl i := by
    rintro ⟨k,hk⟩
    change countIndex k = Sum.inl i at hk
    cases k <;> simp_all [countIndex]
  cases j with
  | inl i =>
    rw (config := {transparency := .default}) [show Sum.inl i = headPort.index i from rfl, headPort.at_port]
    by_cases eq : i = 1
    · subst i
      change _ = countPort.install _ _ (countPort.index none)
      rw (config := {transparency := .default}) [countPort.at_port]
      rfl
    · rw (config := {transparency := .default}) [countPort.off_port _ _ _ (notCount i eq)]
      fin_cases i
      · exact List.map_id matrix
      · exact (eq rfl).elim
      · exact List.map_id output
  | inr b =>
    rw [headPort.off_port _ _ _ (by rintro ⟨k,h⟩; cases h)]
    change _ = countPort.install _ _ (countPort.index (some b))
    rw (config := {transparency := .default}) [countPort.at_port]
    cases b <;> rfl

/-- The graph header and binary counter execute on one finite machine. Its
matrix tail and reversed resized header are live across the counter call. -/
theorem run (g : FiniteGraph) (suffix prior : List Bool) :
    let bits := Computability.encodeNat g.n
    let matrix := adjBits g ++ suffix
    let output := (delimit (Computability.encodeNat (8*g.n+14))).reverse ++ prior
    (flip Option.bind machine.step)^[LiftCounterMachine.clock bits.reverse 0 + (bits.length+2)]
      (some ((headContext (fun _ => [])).cfg
        (LiftGraphStart.cfg (some 0) false (encodeGraph g ++ suffix) [] prior))) =
      some ((countContext (savedMatrix matrix output)).cfg
        (haltList Count (List.replicate g.n ()))) := by
  dsimp only
  rw [Function.iterate_add_apply]
  have a := iterate_some (headContext (fun _ => [])).cfg
    (g := machine.step) (fun {_ _} h => (headContext (fun _ => [])).simulate_step
      (M' := machine.m) (fun _ => rfl) h) _ (LiftGraphStart.run_graph g suffix [] prior)
  rw (config := { transparency := .default }) [a, List.append_nil, splice]
  let ctx := countContext (savedMatrix (adjBits g ++ suffix)
    ((delimit (Computability.encodeNat (8*g.n+14))).reverse ++ prior))
  have code (l : Count.Λ) : machine.m (ctx.label l) = ctx.compile (Count.m l) :=
    countPort.compile_saved _ _ _ _ _ _ _ _ _ _
  have b := iterate_some ctx.cfg (g := machine.step)
    (fun {_ _} h => ctx.simulate_step code h) _
    (LiftCounterMachine.msbRun (Computability.encodeNat g.n).reverse 0)
  rw (config := {transparency := .default}) [LiftCounterMachine.value_encodeNat] at b
  exact b

def headerOutput (g : FiniteGraph) :=
  (delimit (Computability.encodeNat (8*g.n+14))).reverse

noncomputable def bank (g : FiniteGraph) (suffix prior : List Bool) : MachineStacks.Stacks machine.Γ :=
  (countContext (savedMatrix (adjBits g ++ suffix) (headerOutput g ++ prior))).embedStacks
    (haltList Count (List.replicate g.n ())).stk

theorem unary_bank (g : FiniteGraph) (suffix prior : List Bool) :
    bank g suffix prior machine.k₁ = List.replicate g.n () := by
  change countPort.install _ _ (countPort.index (some false)) = _
  rw (config := {transparency := .default}) [countPort.at_port]
  exact List.map_id (List.replicate g.n ())

/-- Contents of all five physical stacks after converting the header. -/
theorem bank_exact (g : FiniteGraph) (suffix prior : List Bool) :
    bank g suffix prior = fun k => match k with
      | .inl i => match i.val with
        | 0 => adjBits g ++ suffix
        | 1 => []
        | _ => headerOutput g ++ prior
      | .inr false => List.replicate g.n ()
      | .inr true => [] := by
  funext j
  change countPort.install _ _ j = _
  rcases j with i|b
  · change Fin 3 at i
    fin_cases i
    · rw (config := {transparency := .default}) [countPort.off_port _ _ _ (by
        rintro ⟨k,h⟩; change countIndex k = Sum.inl 0 at h; cases k <;> contradiction)]
      rfl
    · change countPort.install _ _ (countPort.index none) = _
      rw (config := {transparency := .default}) [countPort.at_port]
      rfl
    · rw (config := {transparency := .default}) [countPort.off_port _ _ _ (by
        rintro ⟨k,h⟩; change countIndex k = Sum.inl 2 at h; cases k <;> contradiction)]
      rfl
  · cases b
    · exact unary_bank g suffix prior
    · change countPort.install _ _ (countPort.index (some true)) = _
      rw (config := {transparency := .default}) [countPort.at_port]
      rfl

private theorem start_clean (xs : List Bool) :
    (headContext (fun _ => [])).cfg (LiftGraphStart.cfg (some 0) false xs [] []) =
      initList machine xs := by
  apply cfg_eq <;> try rfl
  rw (config := {transparency := .default}) [MachineStacks.initList_stacks]
  funext i
  change headPort.install _ (fun _ => []) i = MachineStacks.only machine.k₀ xs i
  cases i with
  | inl i =>
    change headPort.install _ _ (headPort.index i) = _
    rw (config := {transparency := .default}) [headPort.at_port]
    fin_cases i
    · change xs.map id = MachineStacks.only (A := machine.Γ) machine.k₀ xs machine.k₀
      rw (config := {transparency := .default}) [List.map_id, MachineStacks.only_self]
    · rfl
    · rfl
  | inr b =>
    rw [headPort.off_port _ _ _ (by rintro ⟨k,h⟩; cases h)]
    rfl

/-- From a standard machine input, expose the completed unary counter on the
designated output and retain the matrix and resized header on private stacks. -/
theorem run_clean (g : FiniteGraph) :
    let bits := Computability.encodeNat g.n
    (flip Option.bind machine.step)^[(LiftCounterMachine.clock bits.reverse 0)+(bits.length+2)]
      (some (initList machine (encodeGraph g))) =
      some (MachineRetain.endState machine (bank g [] [])) := by
  have h := run g [] []
  dsimp only at h ⊢
  rw [List.append_nil, start_clean] at h
  exact h

end GraphIsoResearch.LiftGraphCount


/- bundled LiftRowFlush -/

/-! Append the second lifted row to a reversed output accumulator. The cell
schedule is already exhausted, so its stack can hold the intermediate reversal. -/
namespace GraphIsoResearch.LiftRowFlush

open Turing Turing.TM2
open LiftCellMachine (Instruction)

private abbrev Stack := Bool × Bool
private abbrev scratchStack : Stack := (false, false)
private abbrev lowStack : Stack := (true, false)
private abbrev highStack : Stack := (true, true)
private abbrev Alphabet := LiftCellMachine.machine.Γ
private abbrev Register := Option Instruction × Option Bool
private abbrev Code := Stmt Alphabet Bool Register

private def jump (label : Bool) : Code :=
  .load (fun _ => (none, none)) (.goto (fun _ => label))

private def constantBit : Option Instruction → Bool
  | some (.constant b) => b
  | _ => false

private def program : Bool → Code
  | false =>
    .pop highStack (fun _ b => (none, b)) (.branch (fun r => r.2.isSome)
      (.push scratchStack (fun r => .constant (r.2.getD false)) (jump false))
      (jump true))
  | true =>
    .pop scratchStack (fun _ i => (i, none)) (.branch (fun r => r.1.isSome)
      (.push lowStack (fun r => constantBit r.1) (jump true))
      .halt)

/-- The stack indices and alphabets agree with the cell evaluator. -/
def machine : FinTM2 where
  K := Stack
  k₀ := scratchStack
  k₁ := lowStack
  Γ := Alphabet
  Λ := Bool
  main := false
  σ := Register
  initialState := (none, none)
  Γk₀Fin := inferInstanceAs (Fintype Instruction)
  m := program

private def cfg (phase : Option Bool) (scratch : List Instruction)
    (source low high : List Bool) : machine.Cfg where
  l := phase
  var := (none, none)
  stk
    | (false, false) => scratch
    | (false, true) => source
    | (true, false) => low
    | (true, true) => high

def starting (source low high : List Bool) : machine.Cfg :=
  cfg (some false) [] source low high

def flushed (source low : List Bool) : machine.Cfg :=
  cfg none [] source low []

private theorem cfg_eq {a b : machine.Cfg} (hl : a.l = b.l) (hv : a.var = b.var)
    (hs : a.stk = b.stk) : a = b := by
  cases a
  cases b
  congr

private theorem step_move_high (source low high : List Bool) (scratch : List Instruction)
    (b : Bool) :
    machine.step (cfg (some false) scratch source low (b :: high)) =
      some (cfg (some false) (.constant b :: scratch) source low high) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    obtain ⟨a, b⟩ := k
    cases a <;> cases b <;> rfl

private theorem step_high_done (source low : List Bool) (scratch : List Instruction) :
    machine.step (cfg (some false) scratch source low []) =
      some (cfg (some true) scratch source low []) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    obtain ⟨a, b⟩ := k
    cases a <;> cases b <;> rfl

private theorem step_move_scratch (source low : List Bool) (scratch : List Instruction)
    (b : Bool) :
    machine.step (cfg (some true) (.constant b :: scratch) source low []) =
      some (cfg (some true) scratch source (b :: low) []) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    obtain ⟨a, b⟩ := k
    cases a <;> cases b <;> rfl

private theorem step_scratch_done (source low : List Bool) :
    machine.step (cfg (some true) [] source low []) = some (flushed source low) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    obtain ⟨a, b⟩ := k
    cases a <;> cases b <;> rfl

private abbrev Step := flip Option.bind machine.step

private theorem run_high (source low high : List Bool) (scratch : List Instruction) :
    Step^[high.length + 1] (some (cfg (some false) scratch source low high)) =
      some (cfg (some true) ((high.map Instruction.constant).reverse ++ scratch) source low []) := by
  induction high generalizing scratch with
  | nil => exact step_high_done source low scratch
  | cons b bs ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change Step^[bs.length + 1] (machine.step (cfg (some false) scratch source low (b :: bs))) = _
    rw [step_move_high, ih]
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem run_scratch (source low xs : List Bool) :
    Step^[xs.length + 1] (some (cfg (some true) (xs.map Instruction.constant) source low [])) =
      some (flushed source (xs.reverse ++ low)) := by
  induction xs generalizing low with
  | nil => exact step_scratch_done source low
  | cons b bs ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change Step^[bs.length + 1]
      (machine.step (cfg (some true) (.constant b :: bs.map Instruction.constant) source low [])) = _
    rw [step_move_scratch, ih]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

/-- Two transfers append the already-reversed high row to the reversed low
accumulator, preserving the source and clearing both working buffers. -/
theorem run_flush (source low high : List Bool) :
    Step^[2 * high.length + 2] (some (starting source low high)) =
      some (flushed source (high ++ low)) := by
  rw [show 2 * high.length + 2 = (high.length + 1) + (high.length + 1) by omega,
    Function.iterate_add_apply, starting, run_high]
  simp only [List.append_nil, ← List.map_reverse]
  simpa only [List.length_reverse, List.reverse_reverse] using run_scratch source low high.reverse

end GraphIsoResearch.LiftRowFlush


/- bundled LiftRowPass -/



/-! Run the cell evaluator followed by the row flush on the same banks. -/
namespace GraphIsoResearch.LiftRowPass

open Turing
open GraphIsomorphismResearch.MachineSimulation
open LiftCellMachine (Instruction evaluate)
open LiftCellSchedule (schedule rowPlan)
open LiftMarkedRow (markedRow)
open LiftRowMachine (expand)

private abbrev Stack := Bool × Bool
private abbrev Alphabet := LiftCellMachine.machine.Γ
private abbrev Register := Option Instruction × Option Bool
private abbrev Labels := Unit ⊕ Bool

private def onSameBanks {L L' : Type} (label : L ↪ L') (finish : Option L') :
    Context Alphabet Alphabet L L' Register Register where
  stack := Function.Embedding.refl _
  symbol k := Equiv.refl (Alphabet k)
  label := label
  reg := id
  read := id
  write _ v := v
  read_reg _ := rfl
  write_reg _ _ := rfl
  embedStacks := id
  lookup S k := (List.map_id (S k)).symm
  update S k xs := congrArg (Function.update S k) (List.map_id xs).symm
  finish := finish

private def cellsContext : Context Alphabet Alphabet Unit Labels Register Register :=
  onSameBanks Function.Embedding.inl (some (.inr false))

private def flushContext : Context Alphabet Alphabet Bool Labels Register Register :=
  onSameBanks Function.Embedding.inr none

/-- The cell phase jumps straight to the flush phase after consuming the schedule. -/
def machine : FinTM2 where
  K := Stack
  k₀ := (false, false)
  k₁ := (true, false)
  Γ := Alphabet
  Λ := Labels
  main := .inl ()
  σ := Register
  initialState := (none, none)
  Γk₀Fin := inferInstanceAs (Fintype Instruction)
  m := Sum.elim (fun l => cellsContext.compile (LiftCellMachine.machine.m l))
    (fun l => flushContext.compile (LiftRowFlush.machine.m l))

/-- Install the schedule, remaining source bits, and previous reversed output. -/
def starting (is : List Instruction) (source acc : List Bool) : machine.Cfg :=
  cellsContext.cfg (LiftCellMachine.scanning is source acc [])

/-- The unread source and reversed output remain. Both working buffers are empty. -/
def finished (source acc : List Bool) : machine.Cfg :=
  flushContext.cfg (LiftRowFlush.flushed source acc)

private theorem handoff (source low high : List Bool) :
    cellsContext.cfg (LiftCellMachine.stopped source low high) =
      flushContext.cfg (LiftRowFlush.starting source low high) := rfl

/-- Exact joined trace on any instruction schedule. The former cell halt
is itself the jump, so it adds no transition beyond the cell machine's clock. -/
theorem run_schedule (is : List Instruction) (source acc : List Bool) :
    (flip Option.bind machine.step)^[
      (2 * (expand true (evaluate is source).1).length + 2) + (is.length + 1)]
      (some (starting is source acc)) =
      some (finished (evaluate is source).2
        ((expand true (evaluate is source).1).reverse ++
          ((expand false (evaluate is source).1).reverse ++ acc))) := by
  have hCells := iterate_some cellsContext.cfg
    (f := LiftCellMachine.machine.step) (g := machine.step)
    (fun {_ _} h => cellsContext.simulate_step (M := LiftCellMachine.machine.m)
      (M' := machine.m) (fun _ => rfl) h)
    (is.length + 1) (LiftCellMachine.run_scanning is source acc [])
  rw [List.append_nil, handoff] at hCells
  have hFlush := iterate_some flushContext.cfg
    (f := LiftRowFlush.machine.step) (g := machine.step)
    (fun {_ _} h => flushContext.simulate_step (M := LiftRowFlush.machine.m)
      (M' := machine.m) (fun _ => rfl) h)
    _
    (LiftRowFlush.run_flush (evaluate is source).2
      ((expand false (evaluate is source).1).reverse ++ acc)
      ((expand true (evaluate is source).1).reverse))
  simp only [List.length_reverse] at hFlush
  rw [Function.iterate_add_apply]
  exact (congrArg ((flip Option.bind machine.step)^[
    2 * (expand true (evaluate is source).1).length + 2]) hCells).trans hFlush

/-- One base row emits its two lifted rows, in row-major order within the
reversed accumulator, using a fixed linear clock in the padded width. -/
theorem run_row (n u : ℕ) (row rest acc : List Bool)
    (width : 2 ≤ u → u < n+2 → row.length = n) :
    (flip Option.bind machine.step)^[5 * (4*(n+1)+3) + 3]
      (some (starting (schedule u (rowPlan n u))
        (if 2 ≤ u ∧ u < n+2 then row ++ rest else rest) acc)) =
      some (finished rest
        ((expand true (markedRow n u row)).reverse ++
          ((expand false (markedRow n u row)).reverse ++ acc))) := by
  have h := run_schedule (schedule u (rowPlan n u))
    (if 2 ≤ u ∧ u < n+2 then row ++ rest else rest) acc
  rw [LiftCellSchedule.row_run n u row rest width,
    LiftRowMachine.expand_length, LiftMarkedRow.markedRow_length n u row width,
    LiftCellSchedule.schedule_length, LiftCellSchedule.rowPlan_length] at h
  have ht : 2 * (2 * (4*(n+1)+3)) + 2 + (4*(n+1)+3+1) = 5 * (4*(n+1)+3) + 3 := by
    omega
  rw [ht] at h
  exact h

end GraphIsoResearch.LiftRowPass


/- bundled LiftRowLayout -/


namespace GraphIsoResearch.LiftRowLayout

open LiftBitLayout LiftRowMachine

/-- Generating two consecutive indices per base position is ordinary row order. -/
theorem pair_map {α : Type} (f : ℕ → α) (n : ℕ) :
    (List.range n).flatMap (fun i => [f (2*i), f (2*i+1)]) =
      (List.range (2*n)).map f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, @List.range_succ (2*n+1), @List.range_succ (2*n), @List.range_succ n]
    simp [ih, List.flatMap_append, List.append_assoc]

def marker (n : ℕ) (xs : List Bool) (u v : ℕ) : Option Bool :=
  if u = v then none else some (signBit n xs u v)

theorem marker_bits (n : ℕ) (xs : List Bool) (u v : ℕ) (phase : Bool) :
    bits phase (marker n xs u v) =
      [liftBit n xs (2*u+phase.toNat) (2*v), liftBit n xs (2*u+phase.toNat) (2*v+1)] := by
  have h0 (a : ℕ) : 2*a/2 = a := by omega
  have h1 (a : ℕ) : (2*a+1)/2 = a := by omega
  have m0 (a : ℕ) : 2*a%2 = 0 := by omega
  have m1 (a : ℕ) : (2*a+1)%2 = 1 := by omega
  by_cases h : u = v <;> cases phase <;>
    simp [marker, h, bits, liftBit, h0, h1, m0, m1]

/-- A row of the numbered query is the output of the verified row machine
when given the marked signs of its base vertex. -/
theorem expand_markers (n : ℕ) (xs : List Bool) (u : ℕ) (phase : Bool) :
    expand phase ((List.range (4*(n+1)+3)).map (marker n xs u)) =
    (List.range (2*(4*(n+1)+3))).map (liftBit n xs (2*u+phase.toNat)) := by
  simp only [expand, List.flatMap_map, marker_bits, pair_map]

/-- Concatenating both expanded rows at each base vertex gives the entire
numeric matrix in the order required by the encoder. -/
theorem expand_all (n : ℕ) (xs : List Bool) :
    (List.range (4*(n+1)+3)).flatMap (fun u =>
      let row := (List.range (4*(n+1)+3)).map (marker n xs u)
      expand false row ++ expand true row) =
    (List.range (2*(4*(n+1)+3))).flatMap (fun r =>
      (List.range (2*(4*(n+1)+3))).map (liftBit n xs r)) := by
  let rows := fun r => (List.range (2*(4*(n+1)+3))).map (liftBit n xs r)
  have eqn := congrArg List.flatten (pair_map rows (4*(n+1)+3))
  simpa [List.flatMap_def, rows, expand_markers, List.flatten_flatten, Function.comp_def] using eqn

private theorem fin_values (n : ℕ) :
    (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intros
    simp

open OMA.S_wpc_graph_isomorphism_in_p CompleteLift

theorem numeric_matrix (g : FiniteGraph) :
    (List.range (2*(4*(g.n+1)+3))).flatMap (fun r =>
      (List.range (2*(4*(g.n+1)+3))).map (liftBit g.n (adjBits g) r)) =
      adjBits (query g) := by
  classical
  have h : 2*(4*(g.n+1)+3) = (query g).n := Nat.mul_comm .. 
  rw [h, ← fin_values]
  simp only [List.flatMap_map, List.map_map, Function.comp_def]
  unfold adjBits
  apply congrArg (fun f => (List.finRange (query g).n).flatMap f)
  funext r
  apply congrArg (fun f => (List.finRange (query g).n).map f)
  funext c
  exact query_bit g r c

end GraphIsoResearch.LiftRowLayout


/- bundled LiftStreaming -/



/-! Sequential row generation with exact consumption of the source matrix. -/
namespace GraphIsoResearch.LiftStreaming
open LiftMarkedRow LiftRowLayout LiftRowMachine

def isSourceRow (n u : ℕ) : Bool := decide (2 ≤ u ∧ u < n+2)

def outputRow (n u : ℕ) (row : List Bool) : List Bool :=
  let marked := markedRow n u row
  expand false marked ++ expand true marked

/-- Emit two rows per base vertex. Source rows consume n bits; cone and padding
    rows leave the input untouched. The second result is the unconsumed suffix. -/
def loop (n : ℕ) : ℕ → ℕ → List Bool → List Bool × List Bool
  | 0, _, rest => ([], rest)
  | count+1, u, rest =>
    let active := isSourceRow n u
    let row := if active then rest.take n else []
    let next := if active then rest.drop n else rest
    let tail := loop n count (u+1) next
    (outputRow n u row ++ tail.1, tail.2)

def expected (n : ℕ) (bits : List Bool) : ℕ → ℕ → List Bool
  | 0, _ => []
  | count+1, u =>
    outputRow n u (sourceRow n bits u) ++ expected n bits count (u+1)

private lemma active_remaining (n u : ℕ) (bits : List Bool) (hbits : bits.length = n*n)
    (hlo : 2 ≤ u) (hhi : u < n+2) :
    n ≤ (bits.drop ((u-2)*n)).length := by
  rw [List.length_drop, hbits]
  have h : u-2+1 ≤ n := by omega
  have hm := Nat.mul_le_mul_right n h
  rw [Nat.add_mul, Nat.one_mul] at hm
  omega

private lemma source_input (n u : ℕ) (bits suffix : List Bool) (hbits : bits.length = n*n)
    (hlo : 2 ≤ u) (hhi : u < n+2) :
    ((bits.drop ((u-2)*n)) ++ suffix).take n = sourceRow n bits u := by
  rw [List.take_append_of_le_length (active_remaining n u bits hbits hlo hhi)]
  rfl

private lemma active_next (n u : ℕ) (bits suffix : List Bool) (hbits : bits.length = n*n)
    (hlo : 2 ≤ u) (hhi : u < n+2) :
    ((bits.drop ((u-2)*n)) ++ suffix).drop n =
      bits.drop (((u+1)-2)*n) ++ suffix := by
  rw [List.drop_append_of_le_length (active_remaining n u bits hbits hlo hhi), List.drop_drop]
  congr 2
  have he : (u+1)-2 = (u-2)+1 := by omega
  rw [he, Nat.add_mul, Nat.one_mul]

private lemma padding_drop (n u : ℕ) (bits : List Bool) (hbits : bits.length = n*n)
    (hu : n+2 ≤ u) : bits.drop ((u-2)*n) = [] := by
  apply List.drop_eq_nil_of_le
  rw [hbits]
  have h : n ≤ u-2 := by omega
  simpa using Nat.mul_le_mul_right n h

private lemma inactive_next (n u : ℕ) (bits : List Bool) (hbits : bits.length = n*n)
    (h : ¬ (2 ≤ u ∧ u < n+2)) :
    bits.drop ((u-2)*n) = bits.drop (((u+1)-2)*n) := by
  by_cases hu : u < 2
  · have h1 : u-2 = 0 := by omega
    have h2 : (u+1)-2 = 0 := by omega
    simp [h1,h2]
  · have hp : n+2 ≤ u := by omega
    rw [padding_drop n u bits hbits hp, padding_drop n (u+1) bits hbits (by omega)]

private lemma inactive_row (n u : ℕ) (bits : List Bool)
    (h : ¬ (2 ≤ u ∧ u < n+2)) :
    outputRow n u [] = outputRow n u (sourceRow n bits u) := by
  unfold outputRow
  by_cases hu : u < 2
  · rw [markedRow_cone n u [] hu, markedRow_cone n u _ hu]
  · have hp : n+2 ≤ u := by omega
    rw [markedRow_padding n u [] hp, markedRow_padding n u _ hp]

theorem loop_correct (n count u : ℕ) (bits suffix : List Bool) (hbits : bits.length = n*n) :
    loop n count u (bits.drop ((u-2)*n) ++ suffix) =
      (expected n bits count u, bits.drop (((u+count)-2)*n) ++ suffix) := by
  induction count generalizing u with
  | zero => simp [loop, expected]
  | succ count ih =>
    by_cases h : 2 ≤ u ∧ u < n+2
    · have hi := ih (u+1)
      have hidx : u+1-2 = u-1 := by omega
      rw [hidx] at hi
      have hs := source_input n u bits suffix hbits h.1 h.2
      have hn := active_next n u bits suffix hbits h.1 h.2
      simp [loop, expected, isSourceRow, h, hs, hn, hi, Nat.add_comm, Nat.add_left_comm]
    · have hi := ih (u+1)
      have hidx : u+1-2 = u-1 := by omega
      rw [hidx] at hi
      have hn := inactive_next n u bits hbits h
      have hr := inactive_row n u bits h
      simp [loop, expected, isSourceRow, h, hr, hn, hi, Nat.add_comm, Nat.add_left_comm]

/-- The recursive reference output enumerates the marked rows in base order. -/
theorem expected_eq (n count u : ℕ) (bits : List Bool) (hbits : bits.length = n*n) :
    expected n bits count u =
      (List.range' u count).flatMap (fun v =>
        let row := (List.range (4*(n+1)+3)).map (marker n bits v)
        expand false row ++ expand true row) := by
  induction count generalizing u with
  | zero => simp [expected]
  | succ count ih =>
    simp only [expected, List.range'_succ, List.flatMap_cons, ih]
    rw [outputRow, markedRow_eq n u bits hbits]
    rfl

/-- The full loop emits the exact numeric lift, consuming the matrix and
    leaving any trailing input unchanged. -/
theorem full_correct (n : ℕ) (bits suffix : List Bool) (hbits : bits.length = n*n) :
    loop n (4*(n+1)+3) 0 (bits ++ suffix) =
      ((List.range (2*(4*(n+1)+3))).flatMap (fun r =>
        (List.range (2*(4*(n+1)+3))).map (LiftBitLayout.liftBit n bits r)), suffix) := by
  have h := loop_correct n (4*(n+1)+3) 0 bits suffix hbits
  have hd := padding_drop n (4*(n+1)+3) bits hbits (by omega)
  simp only [Nat.zero_sub, Nat.zero_mul, List.drop_zero, Nat.zero_add, hd, List.nil_append] at h
  rw [expected_eq n (4*(n+1)+3) 0 bits hbits] at h
  simpa [List.range'_eq_map_range, expand_all] using h

/-- Each base position contributes two Boolean rows of length twice the
    padded base order. -/
theorem expected_length (n count u : ℕ) (bits : List Bool) (hbits : bits.length = n*n) :
    (expected n bits count u).length = count * (4 * (4*(n+1)+3)) := by
  induction count generalizing u with
  | zero => simp [expected]
  | succ count ih =>
    simp only [expected, List.length_append, outputRow, expand_length,
      markedRow_length n u (sourceRow n bits u)
        (fun _ hu => sourceRow_length n bits u hbits hu), ih, Nat.add_mul, Nat.one_mul]
    omega

end GraphIsoResearch.LiftStreaming


/- bundled LiftTableEval -/



/-! Load each reversed row schedule and run it on the shared source and
output stacks. The independent schedule tape survives each call. -/
namespace GraphIsoResearch.LiftTableEval

open Turing
open GraphIsomorphismResearch.MachineSimulation
open LiftCellMachine (Instruction evaluate)
open LiftRowMachine (expand expand_length)

abbrev Token := Option Instruction

/-- Rows are chronological, instructions within each row are reversed, and
every row has a terminator. The loader pushes a row onto the workspace. -/
def encodeSchedules (rows : List (List Instruction)) : List Token :=
  rows.flatMap fun row => row.reverse.map some ++ [none]

private abbrev Stack := Bool × Bool
private abbrev Banks := Option Stack
private abbrev RowLabel := Unit ⊕ Bool
private abbrev Label := Option RowLabel
private abbrev RowRegister := Option Instruction × Option Bool
private abbrev Register := Option Token × RowRegister
private abbrev scheduleStack : Stack := (false, false)

private def alphabet : Banks → Type
  | none => Token
  | some k => LiftRowPass.machine.Γ k

private def extend (tape : List Token) (S : ∀ k : Stack, List (LiftRowPass.machine.Γ k)) :
    ∀ k : Banks, List (alphabet k)
  | none => tape
  | some k => S k

private theorem extend_update (tape : List Token) (S : ∀ k : Stack, List (LiftRowPass.machine.Γ k))
    (k : Stack) (xs : List (LiftRowPass.machine.Γ k)) :
    extend tape (Function.update S k xs) = Function.update (extend tape S) (some k) xs := by
  funext b
  cases b with
  | none =>
    exact (Function.update_of_ne (show (none : Banks) ≠ some k from by simp)
      xs (extend tape S)).symm
  | some b =>
    by_cases h : b = k
    · subst b
      exact (Function.update_self k xs S).trans
        (Function.update_self (some k) xs (extend tape S)).symm
    · exact (Function.update_of_ne h xs S).trans
        (Function.update_of_ne (fun hb => h (Option.some.inj hb)) xs (extend tape S)).symm

private def rowContext (tape : List Token) :
    Context LiftRowPass.machine.Γ alphabet RowLabel Label RowRegister Register where
  stack := ⟨some, fun {_ _} h => Option.some.inj h⟩
  symbol k := Equiv.refl (LiftRowPass.machine.Γ k)
  label := ⟨some, fun {_ _} h => Option.some.inj h⟩
  reg r := (none, r)
  read := Prod.snd
  write r v := (r.1, v)
  read_reg _ := rfl
  write_reg _ _ := rfl
  embedStacks := extend tape
  lookup S k := (List.map_id (S k)).symm
  update S k xs := (extend_update tape S k xs).trans
    (congrArg (Function.update (extend tape S) (some k)) (List.map_id xs).symm)
  finish := some none

private abbrev Code := TM2.Stmt alphabet Label Register

private def initial : Register := (none, none, none)

private def jump (label : Label) : Code :=
  .load (fun _ => initial) (.goto (fun _ => label))

private def loadSchedule : Code :=
  .pop none (fun r sym => (sym, r.2)) (.branch (fun r => r.1.isNone)
    .halt
    (.branch (fun r => (r.1.getD none).isNone)
      (jump (some LiftRowPass.machine.main))
      (.push (some scheduleStack) (fun r => (r.1.getD none).getD (.constant false))
        (jump none))))

/-- The extra bank holds the schedule tape. The row program sees only its
original banks, and returns to the loader from its ordinary halt. -/
def machine : FinTM2 where
  K := Banks
  k₀ := none
  k₁ := some (true, false)
  Γ := alphabet
  Λ := Label
  main := none
  σ := Register
  initialState := initial
  Γk₀Fin := inferInstanceAs (Fintype Token)
  m
    | none => loadSchedule
    | some l => (rowContext []).compile (LiftRowPass.machine.m l)

private theorem compile_frame (tape : List Token) (q : LiftRowPass.machine.Stmt) :
    (rowContext []).compile q = (rowContext tape).compile q := by
  induction q <;> simp only [Context.compile, *] <;> rfl

private def loading (tape : List Token) (schedule : List Instruction)
    (source acc : List Bool) : machine.Cfg where
  l := some none
  var := initial
  stk := extend tape (LiftRowPass.starting schedule source acc).stk

/-- Begin with an empty row workspace, independent tape, and original source. -/
def starting (tape : List Token) (source acc : List Bool) : machine.Cfg :=
  loading tape [] source acc

/-- Halt with an empty tape and row workspace, retaining the unread original suffix. -/
def finished (source acc : List Bool) : machine.Cfg where
  l := none
  var := initial
  stk := extend [] (LiftRowPass.finished source acc).stk

private theorem cfg_eq {a b : machine.Cfg} (hl : a.l = b.l) (hv : a.var = b.var)
    (hs : a.stk = b.stk) : a = b := by
  cases a
  cases b
  congr

private theorem step_instruction (i : Instruction) (tape : List Token)
    (schedule : List Instruction) (source acc : List Bool) :
    machine.step (loading (some i :: tape) schedule source acc) =
      some (loading tape (i :: schedule) source acc) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    change Banks at k
    rcases k with (_ | ⟨a, b⟩)
    · rfl
    · cases a <;> cases b <;> rfl

private theorem step_boundary (tape : List Token) (schedule : List Instruction)
    (source acc : List Bool) :
    machine.step (loading (none :: tape) schedule source acc) =
      some ((rowContext tape).cfg (LiftRowPass.starting schedule source acc)) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    change Banks at k
    rcases k with (_ | ⟨a, b⟩)
    · rfl
    · cases a <;> cases b <;> rfl

private theorem step_end (source acc : List Bool) :
    machine.step (starting [] source acc) = some (finished source acc) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    change Banks at k
    rcases k with (_ | ⟨a, b⟩)
    · rfl
    · cases a <;> cases b <;> rfl

private abbrev Step := flip Option.bind machine.step

private theorem run_load (tokens schedule : List Instruction) (tape : List Token)
    (source acc : List Bool) :
    Step^[tokens.length + 1] (some (loading (tokens.map some ++ none :: tape) schedule source acc)) =
      some ((rowContext tape).cfg (LiftRowPass.starting (tokens.reverse ++ schedule) source acc)) := by
  induction tokens generalizing schedule with
  | nil => exact step_boundary tape schedule source acc
  | cons i tokens ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change Step^[tokens.length + 1]
      (machine.step (loading (some i :: (tokens.map some ++ none :: tape)) schedule source acc)) = _
    rw [step_instruction, ih]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    rfl

private theorem evaluate_length (is : List Instruction) (source : List Bool) :
    (evaluate is source).1.length = is.length := by
  induction is generalizing source with
  | nil => rfl
  | cons i is ih => simp [evaluate, ih]

/-- One row of state evolution, with the low and high outputs in forward order
before appending to the reversed accumulator. -/
def applyRow (is : List Instruction) (source acc : List Bool) : List Bool × List Bool :=
  let out := evaluate is source
  (out.2, (expand true out.1).reverse ++ ((expand false out.1).reverse ++ acc))

/-- Loading and evaluating a row returns to the loader with its independent
tape suffix, and both work buffers are again empty. -/
theorem run_one (is : List Instruction) (tape : List Token) (source acc : List Bool) :
    Step^[6 * is.length + 4]
      (some (starting (is.reverse.map some ++ none :: tape) source acc)) =
      some (starting tape (applyRow is source acc).1 (applyRow is source acc).2) := by
  have hLoad := run_load is.reverse [] tape source acc
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at hLoad
  have hPass := iterate_some (rowContext tape).cfg
    (f := LiftRowPass.machine.step) (g := machine.step)
    (fun {_ _} h => (rowContext tape).simulate_step
      (M := LiftRowPass.machine.m) (M' := machine.m)
      (fun l => compile_frame tape (LiftRowPass.machine.m l)) h) _
    (LiftRowPass.run_schedule is source acc)
  have ht := expand_length true (evaluate is source).1
  rw [evaluate_length] at ht
  have htime : (2 * (expand true (evaluate is source).1).length + 2) + (is.length + 1) +
      (is.length + 1) = 6 * is.length + 4 := by omega
  rw [← htime, Function.iterate_add_apply]
  exact (congrArg (Step^[(2 * (expand true (evaluate is source).1).length + 2) +
    (is.length + 1)]) hLoad).trans hPass

def evaluateSchedules : List (List Instruction) → List Bool → List Bool → List Bool × List Bool
  | [], source, acc => (source, acc)
  | row :: rows, source, acc =>
    let next := applyRow row source acc
    evaluateSchedules rows next.1 next.2

/-- The exact clock includes loading, both row buffers, and the final halt. -/
def clock : List (List Instruction) → ℕ
  | [] => 1
  | row :: rows => clock rows + (6 * row.length + 4)

theorem clock_bound (rows : List (List Instruction)) :
    clock rows ≤ 6 * (encodeSchedules rows).length + 1 := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    simp only [clock, encodeSchedules, List.flatMap_cons, List.length_append, List.length_map,
      List.length_reverse, List.length_cons, List.length_nil] at *
    omega

/-- Complete matrix-table execution in one finite machine. The bound concerns
only this evaluator, with the table already on the independent schedule tape. -/
theorem run_table (rows : List (List Instruction)) (source acc : List Bool) :
    Step^[clock rows] (some (starting (encodeSchedules rows) source acc)) =
      some (finished (evaluateSchedules rows source acc).1 (evaluateSchedules rows source acc).2) := by
  induction rows generalizing source acc with
  | nil => exact step_end source acc
  | cons row rows ih =>
    rw [clock, Function.iterate_add_apply]
    have h := run_one row (encodeSchedules rows) source acc
    have he : encodeSchedules (row :: rows) = row.reverse.map some ++ none :: encodeSchedules rows := by
      simp [encodeSchedules, List.append_assoc]
    rw [he, h]
    exact ih _ _

open LiftCellSchedule (schedule rowPlan)
open LiftMarkedRow (sourceRow)

/-- The chronological list of schedules for the numbered base vertices. -/
def tableRows (n : ℕ) : List (List Instruction) :=
  (List.range (4*(n+1)+3)).map fun u => schedule u (rowPlan n u)

/-- Every canonical row has the padded width. -/
theorem table_clock (n : ℕ) :
    clock (tableRows n) = 1 + (4*(n+1)+3) * (6 * (4*(n+1)+3) + 4) := by
  have hc (xs : List ℕ) :
      clock (xs.map fun u => schedule u (rowPlan n u)) =
        1 + xs.length * (6 * (4*(n+1)+3) + 4) := by
    induction xs with
    | nil => simp [clock]
    | cons x xs ih =>
      simp only [List.map_cons, clock, LiftCellSchedule.schedule_length,
        LiftCellSchedule.rowPlan_length, ih, List.length_cons, Nat.succ_mul]
      omega
  simpa only [tableRows, List.length_range] using hc (List.range (4*(n+1)+3))

private theorem exhausted (n u : ℕ) (bits : List Bool) (hbits : bits.length = n*n)
    (hu : n+2 ≤ u) : bits.drop ((u-2)*n) = [] := by
  apply List.drop_eq_nil_of_le
  rw [hbits]
  exact Nat.mul_le_mul_right n (by omega)

private theorem table_step (n u : ℕ) (bits suffix acc : List Bool) (hbits : bits.length = n*n) :
    applyRow (schedule u (rowPlan n u)) (bits.drop ((u-2)*n) ++ suffix) acc =
      (bits.drop (((u+1)-2)*n) ++ suffix,
        (LiftStreaming.outputRow n u (sourceRow n bits u)).reverse ++ acc) := by
  by_cases h : 2 ≤ u ∧ u < n+2
  · have hdrop : (bits.drop ((u-2)*n)).drop n = bits.drop (((u+1)-2)*n) := by
      rw [List.drop_drop, show (u+1)-2 = u-2+1 by omega, Nat.add_mul, Nat.one_mul]
    have hinput : sourceRow n bits u ++ (bits.drop (((u+1)-2)*n) ++ suffix) =
        bits.drop ((u-2)*n) ++ suffix := by
      rw [sourceRow, ← hdrop, ← List.append_assoc, List.take_append_drop]
    have hr := LiftCellSchedule.row_run n u (sourceRow n bits u) (bits.drop (((u+1)-2)*n) ++ suffix)
      (fun _ hhi => LiftMarkedRow.sourceRow_length n bits u hbits hhi)
    rw [if_pos h, hinput] at hr
    simp only [applyRow, hr, LiftStreaming.outputRow, List.reverse_append, List.append_assoc]
  · have hnext : bits.drop ((u-2)*n) = bits.drop (((u+1)-2)*n) := by
      by_cases he : u < 2
      · simp [show u-2 = 0 by omega, show (u+1)-2 = 0 by omega]
      · rw [exhausted n u bits hbits (by omega), exhausted n (u+1) bits hbits (by omega)]
    have hr := LiftCellSchedule.row_run n u (sourceRow n bits u) (bits.drop ((u-2)*n) ++ suffix)
      (fun _ hhi => LiftMarkedRow.sourceRow_length n bits u hbits hhi)
    rw [if_neg h] at hr
    simp only [applyRow, hr, LiftStreaming.outputRow, List.reverse_append, List.append_assoc]
    rw [hnext]

private theorem eval_range (n count u : ℕ) (bits suffix acc : List Bool)
    (hbits : bits.length = n*n) :
    evaluateSchedules ((List.range' u count).map fun v => schedule v (rowPlan n v))
      (bits.drop ((u-2)*n) ++ suffix) acc =
      (bits.drop (((u+count)-2)*n) ++ suffix,
        (LiftStreaming.expected n bits count u).reverse ++ acc) := by
  induction count generalizing u acc with
  | zero => simp [evaluateSchedules, LiftStreaming.expected]
  | succ count ih =>
    simp only [List.range'_succ, List.map_cons, evaluateSchedules,
      table_step n u bits suffix acc hbits]
    rw [ih]
    simp only [LiftStreaming.expected, List.reverse_append, List.append_assoc]
    rw [show u + 1 + count = u + (count+1) by omega]

open OMA.S_wpc_graph_isomorphism_in_p
open CompleteLift (query)

/-- The scheduled rows consume precisely the original matrix and append the
numbered complete lift's adjacency matrix to the reversed output. -/
theorem graph_table_eval (g : FiniteGraph) (suffix acc : List Bool) :
    evaluateSchedules (tableRows g.n) (adjBits g ++ suffix) acc =
      (suffix, (adjBits (query g)).reverse ++ acc) := by
  have hbits : (adjBits g).length = g.n*g.n := by simp [adjBits_length, pow_two]
  have hReference := LiftStreaming.full_correct g.n (adjBits g) suffix hbits
  rw [LiftRowLayout.numeric_matrix g] at hReference
  have hLoop := LiftStreaming.loop_correct g.n (4*(g.n+1)+3) 0 (adjBits g) suffix hbits
  simp only [Nat.zero_sub, Nat.zero_mul, List.drop_zero, Nat.zero_add] at hLoop
  have he := eval_range g.n (4*(g.n+1)+3) 0 (adjBits g) suffix acc hbits
  simp only [Nat.zero_sub, Nat.zero_mul, List.drop_zero, Nat.zero_add,
    List.range'_eq_map_range, List.map_map, Function.comp_def] at he
  exact he.trans (congrArg (fun p : List Bool × List Bool => (p.2, p.1.reverse ++ acc))
    (hLoop.symm.trans hReference))

theorem run_graph_matrix (g : FiniteGraph) (suffix acc : List Bool) :
    Step^[clock (tableRows g.n)]
      (some (starting (encodeSchedules (tableRows g.n)) (adjBits g ++ suffix) acc)) =
      some (finished suffix ((adjBits (query g)).reverse ++ acc)) := by
  have h := run_table (tableRows g.n) (adjBits g ++ suffix) acc
  simp only [graph_table_eval] at h
  exact h

end GraphIsoResearch.LiftTableEval


/- bundled LiftSize -/


namespace GraphIsoResearch.LiftSize

open OMA.S_wpc_graph_isomorphism_in_p CompleteLift
open Computability

private theorem increment_length (xs : List Bool) :
    (LiftHeader.increment xs).length ≤ xs.length + 1 := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    cases b <;> simp [LiftHeader.increment]
    omega

private theorem header_length (n : ℕ) :
    (encodeNat (8*n+14)).length ≤ (encodeNat n).length + 4 := by
  rw [← LiftHeader.stream_header]
  have := increment_length (encodeNat n)
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

private theorem square_bound (n : ℕ) : (8*n+14)^2 ≤ 484*n^2 + 196 := by
  cases n with
  | zero => decide
  | succ n =>
    ring_nf
    omega

/-- The nested framed reduction expands the input by a constant factor in
encoded bits, uniformly even when one or both graphs have no vertices. -/
theorem pair_length (g h : FiniteGraph) :
    (encodeGraphPair (query g, query h)).length ≤
      484 * (encodeGraphPair (g, h)).length := by
  simp only [encodeGraphPair_length, (query_promise g).1, (query_promise h).1]
  have hg := square_bound g.n
  have hh := square_bound h.n
  have kg := header_length g.n
  have kh := header_length h.n
  omega

end GraphIsoResearch.LiftSize


/- bundled LiftFinishMatrix -/


/-! The table evaluator hands its reversed graph word directly to a reversal
loop on the same machine, with one additional output bank. -/
namespace GraphIsoResearch.LiftFinishMatrix

open Turing
open GraphIsomorphismResearch.MachineSimulation
open LiftCellMachine (Instruction)
open LiftTableEval (Token tableRows encodeSchedules)
open OMA.S_wpc_graph_isomorphism_in_p
open CompleteLift (query)

private abbrev TableBank := Option (Bool × Bool)
private abbrev Banks := Option TableBank
private abbrev TableLabel := Option (Unit ⊕ Bool)
private abbrev Label := Option TableLabel
private abbrev TableRegister := Option Token × Option Instruction × Option Bool
private abbrev Register := TableRegister × Option Bool

private def alphabet : Banks → Type
  | none => Bool
  | some k => LiftTableEval.machine.Γ k

private def extend (out : List Bool) (S : ∀ k : TableBank, List (LiftTableEval.machine.Γ k)) :
    ∀ k : Banks, List (alphabet k)
  | none => out
  | some k => S k

private theorem extend_update (out : List Bool) (S : ∀ k : TableBank, List (LiftTableEval.machine.Γ k))
    (k : TableBank) (xs : List (LiftTableEval.machine.Γ k)) :
    extend out (Function.update S k xs) = Function.update (extend out S) (some k) xs := by
  funext b
  cases b with
  | none =>
    exact (Function.update_of_ne (show (none : Banks) ≠ some k from by simp)
      xs (extend out S)).symm
  | some b =>
    by_cases h : b = k
    · subst b
      exact (Function.update_self k xs S).trans
        (Function.update_self (some k) xs (extend out S)).symm
    · exact (Function.update_of_ne h xs S).trans
        (Function.update_of_ne (fun hb => h (Option.some.inj hb)) xs (extend out S)).symm

private def tableContext :
    Context LiftTableEval.machine.Γ alphabet TableLabel Label TableRegister Register where
  stack := ⟨some, fun {_ _} h => Option.some.inj h⟩
  symbol k := Equiv.refl (LiftTableEval.machine.Γ k)
  label := ⟨some, fun {_ _} h => Option.some.inj h⟩
  reg v := (v, none)
  read := Prod.fst
  write w v := (v, w.2)
  read_reg _ := rfl
  write_reg _ _ := rfl
  embedStacks := extend []
  lookup S k := (List.map_id (S k)).symm
  update S k xs := (extend_update [] S k xs).trans
    (congrArg (Function.update (extend [] S) (some k)) (List.map_id xs).symm)
  finish := some none

private abbrev Code := TM2.Stmt alphabet Label Register

private def initial : Register := (LiftTableEval.machine.initialState, none)

private def reverseCode : Code :=
  .pop (some (some (true, false))) (fun v sym => (v.1, sym))
    (.branch (fun v => v.2.isNone)
      .halt
      (.push none (fun v => v.2.getD false) (.load (fun _ => initial) (.goto (fun _ => none)))))

/-- The only extra stack is the forward output. The table halt enters reversal
directly, so handing off the word takes no extra transition. -/
def machine : FinTM2 where
  K := Banks
  k₀ := some none
  k₁ := none
  Γ := alphabet
  Λ := Label
  main := some LiftTableEval.machine.main
  σ := Register
  initialState := initial
  Γk₀Fin := inferInstanceAs (Fintype Token)
  m
    | none => reverseCode
    | some l => tableContext.compile (LiftTableEval.machine.m l)

/-- Install the schedule tape, original adjacency, and reversed resized header. -/
def starting (tape : List Token) (source headerRev : List Bool) : machine.Cfg :=
  tableContext.cfg (LiftTableEval.starting tape source headerRev)

private def reversing (suffix rawRev acc : List Bool) : machine.Cfg where
  l := some none
  var := initial
  stk := extend acc (LiftTableEval.finished suffix rawRev).stk

/-- All internal banks are cleared apart from an optionally preserved suffix. -/
def finished (suffix out : List Bool) : machine.Cfg where
  l := none
  var := initial
  stk := extend out (LiftTableEval.finished suffix []).stk

private theorem cfg_eq {a b : machine.Cfg} (hl : a.l = b.l) (hv : a.var = b.var)
    (hs : a.stk = b.stk) : a = b := by
  cases a
  cases b
  congr

theorem finished_clean (out : List Bool) : finished [] out = haltList machine out := by
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    change Banks at k
    rcases k with (_ | (_ | ⟨a, b⟩))
    · rfl
    · rfl
    · cases a <;> cases b <;> rfl

private theorem handoff (suffix rawRev : List Bool) :
    tableContext.cfg (LiftTableEval.finished suffix rawRev) = reversing suffix rawRev [] := rfl

private theorem step_bit (suffix rawRev acc : List Bool) (b : Bool) :
    machine.step (reversing suffix (b :: rawRev) acc) =
      some (reversing suffix rawRev (b :: acc)) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    change Banks at k
    rcases k with (_ | (_ | ⟨a, b⟩))
    · rfl
    · rfl
    · cases a <;> cases b <;> rfl

private theorem step_end (suffix acc : List Bool) :
    machine.step (reversing suffix [] acc) = some (finished suffix acc) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · funext k
    change Banks at k
    rcases k with (_ | (_ | ⟨a, b⟩))
    · rfl
    · rfl
    · cases a <;> cases b <;> rfl

private abbrev Step := flip Option.bind machine.step

private theorem run_reverse (suffix rawRev acc : List Bool) :
    Step^[rawRev.length + 1] (some (reversing suffix rawRev acc)) =
      some (finished suffix (rawRev.reverse ++ acc)) := by
  induction rawRev generalizing acc with
  | nil => exact step_end suffix acc
  | cons b bs ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change Step^[bs.length + 1] (machine.step (reversing suffix (b :: bs) acc)) = _
    rw [step_bit, ih]
    simp only [List.reverse_cons, List.singleton_append, List.append_assoc]

/-- The resized header in forward order, ready to reverse into the accumulator. -/
def resizedHeader (g : FiniteGraph) : List Bool :=
  delimit (Computability.encodeNat (query g).n)

/-- Exact number of steps from the prepared graph configuration. -/
noncomputable def clock (g : FiniteGraph) : ℕ :=
  ((encodeGraph (query g)).length+1) + LiftTableEval.clock (tableRows g.n)

theorem clock_eq (g : FiniteGraph) :
    clock g = (query g).n^2 + 2 * (Computability.encodeNat (query g).n).length + 3 +
      (4*(g.n+1)+3) * (6*(4*(g.n+1)+3)+4) := by
  simp only [clock, encodeGraph, List.length_append, delimit_length, adjBits_length,
    LiftTableEval.table_clock]
  omega

private theorem table_clock_le (n : ℕ) :
    LiftTableEval.clock (tableRows n) ≤ 6 * ((4*(n+1)+3)*(4*(n+1)+4)) + 1 := by
  rw [LiftTableEval.table_clock]
  calc
    _ ≤ 1 + (4*(n+1)+3) * (6*(4*(n+1)+4)) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
    _ = _ := by ring

/-- The table and reversal phase for both graphs is linear in the original
official input, excluding preparation of its header and schedule tapes. -/
theorem pair_clock_bound (g h : FiniteGraph) :
    clock g + clock h ≤ 941 * (encodeGraphPair (g,h)).length := by
  have hg := table_clock_le g.n
  have hh := table_clock_le h.n
  have hScan := LiftCellSchedule.pair_scan_clock g h
  have hSize := LiftSize.pair_length g h
  have hWords : (encodeGraph (query g)).length + (encodeGraph (query h)).length ≤
      (encodeGraphPair (query g, query h)).length := by
    simp only [encodeGraphPair, List.length_append, delimit_length]
    omega
  have hMinimum : 4 ≤ (encodeGraphPair (g,h)).length := by
    rw [encodeGraphPair_length]
    omega
  unfold clock
  omega

/-- Compute the complete encoded graph on the output stack, preserving any
unread source suffix on its original stack. -/
theorem run_graph (g : FiniteGraph) (suffix : List Bool) :
    Step^[clock g]
      (some (starting (encodeSchedules (tableRows g.n)) (adjBits g ++ suffix) (resizedHeader g).reverse)) =
      some (finished suffix (encodeGraph (query g))) := by
  have hTable := iterate_some tableContext.cfg
    (f := LiftTableEval.machine.step) (g := machine.step)
    (fun {_ _} h => tableContext.simulate_step
      (M := LiftTableEval.machine.m) (M' := machine.m) (fun _ => rfl) h) _
    (LiftTableEval.run_graph_matrix g suffix (resizedHeader g).reverse)
  rw [handoff] at hTable
  have hReverse := run_reverse suffix ((adjBits (query g)).reverse ++ (resizedHeader g).reverse) []
  have hLen : ((adjBits (query g)).reverse ++ (resizedHeader g).reverse).length =
      (encodeGraph (query g)).length := by
    simp [encodeGraph, resizedHeader, Nat.add_comm]
  rw [hLen] at hReverse
  simp only [List.reverse_append, List.reverse_reverse, List.append_nil] at hReverse
  rw [clock, Function.iterate_add_apply]
  exact (congrArg (Step^[(encodeGraph (query g)).length + 1]) hTable).trans hReverse

/-- A complete graph uses all the source bits and leaves a genuine clean halt. -/
theorem clean_graph (g : FiniteGraph) :
    Step^[clock g]
      (some (starting (encodeSchedules (tableRows g.n)) (adjBits g) (resizedHeader g).reverse)) =
      some (haltList machine (encodeGraph (query g))) := by
  simpa only [List.append_nil, finished_clean] using run_graph g []

end GraphIsoResearch.LiftFinishMatrix


/- bundled LiftWholeClock -/


/-! The four stages of the single-graph lifting machine fit a linear clock in
the official input word length. The quadratic loops are charged to the
original adjacency matrix, whose row-major encoding already has `n²` bits. -/

namespace GraphIsoResearch.LiftWholeClock

open OMA.S_wpc_graph_isomorphism_in_p
open CompleteLift Computability Polynomial

/-- Read and transform the header, and initialize the unary order counter. -/
def phaseA (n : ℕ) : ℕ :=
  LiftCounterMachine.clock (encodeNat n).reverse 0 + ((encodeNat n).length + 2)

/-- Build the vertex category list from the unary order. -/
def phaseB (n : ℕ) : ℕ := 2 * n + 2

/-- Number of vertices of the complete quotient, before duplicating sheets. -/
def quotientSize (n : ℕ) : ℕ := 4 * (n + 1) + 3

/-- Copy the vertex category list and generate one schedule for every row. -/
def phaseC (n : ℕ) : ℕ :=
  let N := quotientSize n
  (N * (2 * N + 3) + N + 2) + (N + 1)

/-- Exact composed clock with the stages in execution order. -/
noncomputable def total (g : FiniteGraph) : ℕ :=
  LiftFinishMatrix.clock g + (phaseC g.n + (phaseB g.n + phaseA g.n))

theorem phaseA_bound (n : ℕ) : phaseA n ≤ 7 * n + 3 := by
  have hc := LiftCounterMachine.clock_bound (encodeNat n).reverse 0
  simp only [LiftCounterMachine.value_encodeNat, List.length_reverse, Nat.mul_zero,
    Nat.add_zero] at hc
  have hlen := LiftCounterMachine.length_encodeNat_le n
  unfold phaseA
  omega

theorem phaseC_eq (n : ℕ) :
    phaseC n = 2 * quotientSize n ^ 2 + 5 * quotientSize n + 3 := by
  unfold phaseC
  ring

theorem phaseD_bound (g : FiniteGraph) :
    LiftFinishMatrix.clock g ≤ 10 * quotientSize g.n ^ 2 + 8 * quotientSize g.n + 3 := by
  rw [LiftFinishMatrix.clock_eq]
  have hsize : (query g).n = 2 * quotientSize g.n := by
    rw [(query_promise g).1]
    unfold quotientSize
    omega
  change (query g).n ^ 2 + 2 * (encodeNat (query g).n).length + 3 +
      quotientSize g.n * (6 * quotientSize g.n + 4) ≤ _
  rw [hsize]
  have hlen := LiftCounterMachine.length_encodeNat_le (2 * quotientSize g.n)
  calc
    _ ≤ (2 * quotientSize g.n) ^ 2 + 2 * (2 * quotientSize g.n) + 3 +
        quotientSize g.n * (6 * quotientSize g.n + 4) := by omega
    _ = _ := by ring

theorem total_bound (g : FiniteGraph) : total g ≤ 925 * (encodeGraph g).length := by
  have ha := phaseA_bound g.n
  have hd := phaseD_bound g
  have hn : g.n ≤ g.n ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_self _
  have hlen : g.n ^ 2 + 1 ≤ (encodeGraph g).length := by
    simp only [encodeGraph, List.length_append, delimit_length, adjBits_length]
    omega
  calc
    total g ≤ 12 * quotientSize g.n ^ 2 + 13 * quotientSize g.n + 9 * g.n + 11 := by
      rw [total, phaseC_eq]
      unfold phaseB
      omega
    _ = 192 * g.n ^ 2 + 733 * g.n + 690 := by
      unfold quotientSize
      ring
    _ ≤ 925 * (encodeGraph g).length := by omega

/-- A single polynomial in the official adjacency-word length. -/
noncomputable def time : Polynomial ℕ := C 925 * X

theorem total_le_eval (g : FiniteGraph) : total g ≤ time.eval (encodeGraph g).length := by
  simpa only [time, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] using total_bound g

end GraphIsoResearch.LiftWholeClock


/- bundled TriangleInput -/


/-! Convert the official graph word to a unary order prefix followed by its adjacency payload. -/

namespace GraphIsoResearch.TriangleInput

open Turing Turing.TM2 MachineStacks GraphIsomorphismResearch.MachineSimulation
open OMA.S_wpc_graph_isomorphism_in_p

private noncomputable abbrev M := LiftGraphCount.machine
private abbrev Phase := Bool
private abbrev Label := M.Λ ⊕ Phase
private abbrev Stmt' := Stmt M.Γ Label M.σ

private def context : Context M.Γ M.Γ M.Λ Label M.σ M.σ where
  stack := Function.Embedding.refl _
  symbol := fun _ => Equiv.refl _
  label := Function.Embedding.inl
  reg := id
  read := id
  write := fun _ s => s
  read_reg := fun _ => rfl
  write_reg := fun _ _ => rfl
  embedStacks := id
  lookup := fun s k => (List.map_id (s k)).symm
  update := fun s k xs => by
    change Function.update s k xs = Function.update s k (xs.map id)
    rw [List.map_id]
  finish := some (.inr false)


private def program : Phase → Stmt'
  | false => .pop (.inl 2) (fun _ x => (x.isNone,false))
      (.branch Prod.fst (.push (.inl 0) (fun _ => false) (.goto (fun _ => .inr true)))
        (.goto (fun _ => .inr false)))
  | true => .pop (.inr false) (fun _ x => (x.isNone,false))
      (.branch Prod.fst (.load (fun _ => (false,false)) .halt)
        (.push (.inl 0) (fun _ => true) (.goto (fun _ => .inr true))))

noncomputable def machine : FinTM2 where
  K := M.K
  kFin := M.kFin
  kDecidableEq := M.kDecidableEq
  k₀ := M.k₀
  k₁ := M.k₀
  Γ := M.Γ
  Λ := Label
  main := .inl M.main
  σ := M.σ
  σFin := M.σFin
  Γk₀Fin := M.Γk₀Fin
  initialState := M.initialState
  ΛFin := by
    letI := M.ΛFin
    infer_instance
  m := Sum.elim (fun l => context.compile (M.m l))
    program

private def bank (raw oldHeader : List Bool) (unary out : List Unit) : Stacks M.Γ
  | .inl i => match i.val with
    | 0 => raw
    | 2 => oldHeader
    | _ => []
  | .inr false => unary
  | .inr true => out

private def atPhase (p : Phase) (raw oldHeader : List Bool) (unary out : List Unit)
    (reg : Bool × Bool) : machine.Cfg where
  l := some (.inr p)
  var := reg
  stk := bank raw oldHeader unary out

private theorem cfg_eq {a b : machine.Cfg} (hl : a.l = b.l) (hv : a.var = b.var)
    (hs : a.stk = b.stk) : a = b := by cases a; cases b; congr


private theorem finish (bits : List Bool) (unary : List Unit) (reg : M.σ) :
    (flip Option.bind machine.step)^[unary.length+1]
      (some (atPhase true bits [] unary [] reg)) =
      some (haltList machine (List.replicate unary.length true ++ bits)) := by
  induction unary generalizing bits reg with
  | nil =>
    apply congrArg some
    apply cfg_eq <;> try rfl
    funext k; rcases k with k | k
    · fin_cases k <;> rfl
    · cases k <;> rfl
  | cons x xs ih =>
    cases x
    have one : machine.step (atPhase true bits [] (()::xs) [] reg) =
        some (atPhase true (true::bits) [] xs [] (false,false)) := by
      apply congrArg some; apply cfg_eq <;> try rfl
      funext k; rcases k with k | k
      · fin_cases k <;> rfl
      · cases k <;> rfl
    rw [List.length_cons,Nat.add_succ,Function.iterate_succ_apply]
    change (flip Option.bind machine.step)^[xs.length+1] ((machine.step (atPhase true bits [] (()::xs) [] reg))) = _
    rw (config := {transparency := .default}) [one,ih]
    congr 2
    rw [← List.replicate_append_replicate (a := true) (n := xs.length) (m := 1)]
    simp
    rfl

private theorem clear (bits header : List Bool) (unary : List Unit) (reg : M.σ) :
    (flip Option.bind machine.step)^[header.length+1]
      (some (atPhase false bits header unary [] reg)) =
      some (atPhase true (false::bits) [] unary [] (true,false)) := by
  induction header generalizing reg with
  | nil =>
    apply congrArg some; apply cfg_eq <;> try rfl
    funext k; rcases k with k | k
    · fin_cases k <;> rfl
    · cases k <;> rfl
  | cons x xs ih =>
    have one : machine.step (atPhase false bits (x::xs) unary [] reg) =
        some (atPhase false bits xs unary [] (false,false)) := by
      apply congrArg some; apply cfg_eq <;> try rfl
      funext k; rcases k with k | k
      · fin_cases k <;> rfl
      · cases k <;> rfl
    rw [List.length_cons,Nat.add_succ,Function.iterate_succ_apply]
    change (flip Option.bind machine.step)^[xs.length+1] ((machine.step (atPhase false bits (x::xs) unary [] reg))) = _
    rw (config := {transparency := .default}) [one,ih]

noncomputable def encoding (g : FiniteGraph) := List.replicate g.n true ++ false :: adjBits g

def clock (g : FiniteGraph) := (g.n+1) + ((LiftGraphCount.headerOutput g).length+1 + LiftWholeClock.phaseA g.n)

private theorem initial_match (xs : List Bool) :
    context.cfg (initList M xs) = initList machine xs := by
  apply cfg_eq <;> rfl

private theorem resume (g : FiniteGraph) :
    context.cfg (MachineRetain.endState M (LiftGraphCount.bank g [] [])) =
      atPhase false (adjBits g) (LiftGraphCount.headerOutput g) (List.replicate g.n ()) []
        M.initialState := by
  apply cfg_eq <;> try rfl
  change LiftGraphCount.bank g [] [] = _
  rw [LiftGraphCount.bank_exact]
  simp only [List.append_nil]
  funext k
  rcases k with k | k
  · fin_cases k <;> rfl
  · cases k <;> rfl

theorem run (g : FiniteGraph) :
    (flip Option.bind machine.step)^[clock g] (some (initList machine (encodeGraph g))) =
      some (haltList machine (encoding g)) := by
  have hcount := iterate_some context.cfg (g := machine.step)
    (fun {_ _} h => context.simulate_step (M' := machine.m) (fun _ => rfl) h) _
    (LiftGraphCount.run_clean g)
  change (flip Option.bind machine.step)^[LiftWholeClock.phaseA g.n]
    (some (context.cfg (initList M (encodeGraph g)))) = _ at hcount
  rw [initial_match, resume] at hcount

  have finishRun := finish (false::adjBits g) (List.replicate g.n ()) (true,false)
  rw [List.length_replicate] at finishRun
  rw [clock, Function.iterate_add_apply _ (g.n+1),
    Function.iterate_add_apply _ ((LiftGraphCount.headerOutput g).length+1),hcount,clear,finishRun]
  rfl

theorem clock_bound (g : FiniteGraph) :
    clock g ≤ 25 * (encodeGraph g).length + 35 := by
  have hphase := LiftWholeClock.phaseA_bound g.n
  have hheader : (LiftGraphCount.headerOutput g).length ≤ 16*g.n + 29 := by
    rw [LiftGraphCount.headerOutput, List.length_reverse, delimit_length]
    have h := LiftCounterMachine.length_encodeNat_le (8*g.n+14)
    omega
  have hn : g.n ≤ g.n ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_self _
  have hinput : g.n ^ 2 ≤ (encodeGraph g).length := by
    simp [encodeGraph, adjBits_length]
  unfold clock
  omega

noncomputable def time : Polynomial ℕ := Polynomial.C 25 * Polynomial.X + Polynomial.C 35


noncomputable def compute : TM2ComputableInPolyTime encodeGraph encoding id where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := time
  outputsFun g := by
    change TM2OutputsInTime machine ((encodeGraph g).map id) (some ((encoding g).map id)) _
    rw (config := {transparency := .default}) [List.map_id,List.map_id]
    refine ⟨⟨clock g,run g⟩,?_⟩
    simpa only [time,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
      using clock_bound g

end GraphIsoResearch.TriangleInput


/- bundled MachinePairMapCalls -/

/-! Concrete caller-side transitions between two calls of a framed-pair transformer. -/

namespace GraphIsoResearch.MachinePairMapCalls

open Turing Turing.TM2 Turing.MachineStacks StateTransition Function
open GraphIsoResearch.MachinePairMap
open GraphIsoResearch.MachinePairTransfer (atLabel place word)
open GraphIsoResearch.LiftCellWorkspace (Alphabet pack)

variable {E R : Type} [DecidableEq E]

abbrev Extra (E : Type) := fun _ : E => Bool
abbrev Bank (M : FinTM2) (E : Type) := Alphabet M.Γ (Extra E)
abbrev Controller (M : FinTM2) (E R : Type) :=
  R → Stmt (Bank M E) (Label M R) (Reg M)

theorem left_update (M : FinTM2) (localBank : ∀ k, List (M.Γ k))
    (extra : E → List Bool) (k : M.K) (xs : List (M.Γ k)) :
    update (pack localBank extra) (.inl k) xs = pack (update localBank k xs) extra := by
  funext j
  cases j with
  | inl i =>
    by_cases h : i = k
    · subst i
      simp [Function.update, pack]
      rfl
    · simp [Function.update, pack, h]
      rfl
  | inr i =>
    simp [Function.update, pack]
    rfl

theorem right_update (M : FinTM2) (localBank : ∀ k, List (M.Γ k))
    (extra : E → List Bool) (k : E) (xs : List Bool) :
    update (pack localBank extra) (.inr k) xs = pack localBank (update extra k xs) := by
  funext j
  cases j with
  | inl i =>
    simp [Function.update, pack]
    rfl
  | inr i =>
    by_cases h : i = k
    · subst i
      simp [Function.update, pack]
      rfl
    · simp [Function.update, pack, h]
      rfl

private def clearLocal (M : FinTM2) (extra : E → List Bool) :
    ∀ k, List (Bank M E k) :=
  pack (fun _ => []) extra

/-- Save the first result in reverse order, then load the saved second operand
back into the shared local input stack. The first operand's machine may have
coincident input and output stacks. -/
def intercall (M : FinTM2) (input : M.Γ M.k₀ ≃ Bool) (output : M.Γ M.k₁ ≃ Bool)
    (eFirst eSecond : E) (different : eFirst ≠ eSecond)
    (ret : Bool → R) (load : R) (caller : Controller M E R)
    (saveCode : caller (ret false) = MachinePairTransfer.code
      (Sum.inl M.k₁) (Sum.inr eFirst) output id none (.inr (ret false)) (.inr load))
    (loadCode : caller load = MachinePairTransfer.code
      (Sum.inr eSecond) (Sum.inl M.k₀) id input.symm none (.inr load) (.inl (true, M.main)))
    (saved : E → List Bool) (first : List (M.Γ M.k₁)) :
    let newFirst := first.reverse.map output ++ saved eFirst
    let saved' := update (update saved eFirst newFirst) eSecond []
    EvalsToInTime (step (program M (Extra E) ret caller))
      (returned M (Extra E) saved false (ret false) first)
      (some (entering M (Extra E) saved' true (ret true)
        ((saved eSecond).reverse.map input.symm)))
      ((saved eSecond).length + 1 + (first.length + 1)) := by
  dsimp only
  let savedMid := update saved eFirst (first.reverse.map output ++ saved eFirst)
  let Prog := program M (Extra E) ret caller
  have code₁ : Prog (.inr (ret false)) = MachinePairTransfer.code
      (Sum.inl M.k₁) (Sum.inr eFirst) output id none (.inr (ret false)) (.inr load) := saveCode
  have code₂ : Prog (.inr load) = MachinePairTransfer.code
      (Sum.inr eSecond) (Sum.inl M.k₀) id input.symm none (.inr load) (.inl (true, M.main)) := loadCode
  have start :
      returned M (Extra E) saved false (ret false) first =
      atLabel (.inr (ret false)) M.initialState
        (place (A := Bank M E) (.inl M.k₁) (.inr eFirst) (clearLocal M saved) first (saved eFirst)) := by
    change atLabel (Sum.inr (ret false) : Label M R) M.initialState (pack (haltList M first).stk saved) = _
    rw (config := { transparency := .default })
      [haltList_stacks, place, clearLocal, left_update, right_update, update_eq_self, only_eq_update]
  have middle₁ :
      place (A := Bank M E) (.inl M.k₁) (.inr eFirst) (clearLocal M saved) []
        (first.reverse.map output ++ saved eFirst) = clearLocal M savedMid := by
    rw (config := { transparency := .default })
      [place, clearLocal, left_update, right_update, update_eq_self]
    rfl
  have middle₂ : place (A := Bank M E) (.inr eSecond) (.inl M.k₀) (clearLocal M savedMid) (saved eSecond) [] =
      clearLocal M savedMid := by
    have h : savedMid eSecond = saved eSecond := update_of_ne different.symm _ _
    rw (config := { transparency := .default })
      [place, clearLocal, right_update, left_update, update_eq_self, ← h, update_eq_self]
  have stop :
      place (A := Bank M E) (.inr eSecond) (.inl M.k₀) (clearLocal M savedMid) []
        ((saved eSecond).reverse.map input.symm) =
      pack (initList M ((saved eSecond).reverse.map input.symm)).stk (update savedMid eSecond []) := by
    rw (config := { transparency := .default })
      [initList_stacks, place, clearLocal, right_update, left_update, only_eq_update]
    rfl
  have firstRun := MachinePairTransfer.run (src := Sum.inl M.k₁) (dst := Sum.inr eFirst)
    Sum.inl_ne_inr output id none (.inr (ret false)) (.inr load) Prog code₁
    M.initialState (clearLocal M saved) first (saved eFirst)
  have secondRun := MachinePairTransfer.run (src := Sum.inr eSecond) (dst := Sum.inl M.k₀)
    Sum.inr_ne_inl id input.symm none (.inr load) (.inl (true, M.main)) Prog code₂
    M.initialState (clearLocal M savedMid) (saved eSecond) []
  have map₁ :
      (first.reverse.flatMap fun a => word (A := Bank M E) (dst := Sum.inr eFirst) id none (output a)) =
        first.reverse.map output := by
    change (first.reverse.flatMap fun a => [output a]) = _
    exact List.flatMap_pure_eq_map output first.reverse
  have map₂ :
      ((saved eSecond).reverse.flatMap fun a => word (A := Bank M E) (dst := Sum.inl M.k₀) input.symm none (id a)) =
        (saved eSecond).reverse.map input.symm := by
    change ((saved eSecond).reverse.flatMap fun a => [input.symm a]) = _
    exact List.flatMap_pure_eq_map input.symm (saved eSecond).reverse
  rw (config := { transparency := .default }) [map₁, ← start, middle₁] at firstRun
  rw (config := { transparency := .default }) [middle₂, map₂, List.append_nil, stop] at secondRun
  refine ⟨⟨_, ?_⟩, le_rfl⟩
  rw (config := { transparency := .default }) [Function.iterate_add_apply, firstRun, secondRun]
  rfl

/-- Run both actual calls on split operands. The second one begins as its
reverse on the caller stack, and the first result ends on a separate stack. -/
def run_pair (M : FinTM2) (input : M.Γ M.k₀ ≃ Bool) (output : M.Γ M.k₁ ≃ Bool)
    (eFirst eSecond : E) (different : eFirst ≠ eSecond)
    (ret : Bool → R) (load : R) (caller : Controller M E R)
    (saveCode : caller (ret false) = MachinePairTransfer.code
      (Sum.inl M.k₁) (Sum.inr eFirst) output id none (.inr (ret false)) (.inr load))
    (loadCode : caller load = MachinePairTransfer.code
      (Sum.inr eSecond) (Sum.inl M.k₀) id input.symm none (.inr load) (.inl (true, M.main)))
    (saved : E → List Bool)
    {xs : List (M.Γ M.k₀)} {ys₁ ys₂ : List (M.Γ M.k₁)} {t₁ t₂ : ℕ}
    (first : TM2OutputsInTime M xs (some ys₁) t₁)
    (second : TM2OutputsInTime M ((saved eSecond).reverse.map input.symm) (some ys₂) t₂) :
    EvalsToInTime (step (program M (Extra E) ret caller))
      (entering M (Extra E) saved false (ret false) xs)
      (some (returned M (Extra E)
        (update (update saved eFirst (ys₁.reverse.map output ++ saved eFirst)) eSecond [])
        true (ret true) ys₂))
      (t₂ + (((saved eSecond).length + 1 + (ys₁.length + 1)) + t₁)) :=
  call_pair M (Extra E) ret caller saved _ first
    (intercall M input output eFirst eSecond different ret load caller saveCode loadCode saved ys₁) second

end GraphIsoResearch.MachinePairMapCalls


/- bundled MachinePairDriver -/


/-! Execute the framed-pair driver on two encoded words. -/

namespace GraphIsoResearch.MachinePairDriver

open Turing Turing.TM2 Turing.MachineStacks StateTransition Function
open GraphIsoResearch.MachinePairMap
open GraphIsoResearch.MachinePairMapCalls
open GraphIsoResearch.MachinePairTransfer (atLabel place word)
open GraphIsoResearch.LiftCellWorkspace (Alphabet pack)
open OMA.S_wpc_graph_isomorphism_in_p (delimit delimit_length)
open Polynomial

abbrev Slot := Fin 4
abbrev Phase := Fin 10

variable (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)

private def ret (pass : Bool) : Phase := if pass then 5 else 3

private def caller : Controller M Slot Phase
  | 0 => MachinePairTransfer.unframeCode (.inr 0) (.inr 1) (Equiv.refl Bool) id (.inr 0) (.inr 1)
  | 1 => MachinePairTransfer.code (.inr 0) (.inr 2) id id none (.inr 1) (.inr 2)
  | 2 => MachinePairTransfer.code (.inr 1) (.inl M.k₀) id eIn.symm none (.inr 2) (.inl (false, M.main))
  | 3 => MachinePairTransfer.code (.inl M.k₁) (.inr 1) eOut id none (.inr 3) (.inr 4)
  | 4 => MachinePairTransfer.code (.inr 2) (.inl M.k₀) id eIn.symm none (.inr 4) (.inl (true, M.main))
  | 5 => MachinePairTransfer.code (.inl M.k₁) (.inr 2) eOut id none (.inr 5) (.inr 6)
  | 6 => MachinePairTransfer.code (.inr 2) (.inr 3) id id none (.inr 6) (.inr 7)
  | 7 => .push (.inr 3) (fun _ => false) (.goto (fun _ => .inr 8))
  | 8 => MachinePairTransfer.code (.inr 1) (.inr 3) id id (some true) (.inr 8) (.inr 9)
  | _ => .halt

private abbrev code := program M (Extra Slot) ret (caller M eIn eOut)

def machine : FinTM2 where
  K := M.K ⊕ Slot
  k₀ := .inr 0
  k₁ := .inr 3
  kFin := by
    letI := M.kFin
    infer_instance
  Γ := Bank M Slot
  Λ := Label M Phase
  ΛFin := by
    letI := M.ΛFin
    infer_instance
  main := .inr 0
  σ := Reg M
  σFin := by
    letI := M.σFin
    infer_instance
  initialState := (M.initialState, none)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := code M eIn eOut

private def saved (raw first second out : List Bool) : Slot → List Bool :=
  ![raw, first, second, out]

private theorem saved_0 (raw first second out xs : List Bool) :
    update (saved raw first second out) 0 xs = saved xs first second out := by
  funext k
  fin_cases k <;> rfl

private theorem saved_1 (raw first second out xs : List Bool) :
    update (saved raw first second out) 1 xs = saved raw xs second out := by
  funext k
  fin_cases k <;> rfl

private theorem saved_2 (raw first second out xs : List Bool) :
    update (saved raw first second out) 2 xs = saved raw first xs out := by
  funext k
  fin_cases k <;> rfl

private theorem saved_3 (raw first second out xs : List Bool) :
    update (saved raw first second out) 3 xs = saved raw first second xs := by
  funext k
  fin_cases k <;> rfl

private abbrev emptyLocal (M : FinTM2) : ∀ k, List (M.Γ k) := fun _ => []

private abbrev external (pc : Phase) (localBank : ∀ k, List (M.Γ k))
    (raw first second out : List Bool) : (machine M eIn eOut).Cfg :=
  atLabel (.inr pc) M.initialState (pack localBank (saved raw first second out))

private theorem foldMap {A B : Type} (f : A → B) (xs : List A) :
    (xs.flatMap fun a => [f a]) = xs.map f :=
  List.flatMap_pure_eq_map f xs

private theorem frame_append (xs ys : List Bool) :
    (xs.flatMap fun b => [true, b]) ++ false :: ys = delimit xs ++ ys := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, delimit, ih]

private theorem cfg_eq {a b : (machine M eIn eOut).Cfg} (hl : a.l = b.l) (hr : a.var = b.var)
    (hs : a.stk = b.stk) : a = b := by
  cases a
  cases b
  congr

private theorem start_cfg (xs : List Bool) :
    initList (machine M eIn eOut) xs = external M eIn eOut 0 (emptyLocal M) xs [] [] [] := by
  apply cfg_eq
  · rfl
  · rfl
  · rw (config := { transparency := .default }) [initList_stacks]
    funext k
    cases k with
    | inl k =>
      exact only_other (A := Bank M Slot) (i := .inr 0) (k := .inl k) Sum.inl_ne_inr xs
    | inr k => fin_cases k <;> rfl

private theorem stop_step (xs : List Bool) :
    (machine M eIn eOut).step (external M eIn eOut 9 (emptyLocal M) [] [] [] xs) =
      some (haltList (machine M eIn eOut) xs) := by
  apply congrArg some
  apply cfg_eq
  · rfl
  · rfl
  · rw (config := { transparency := .default }) [haltList_stacks]
    funext k
    cases k with
    | inl k =>
      exact (only_other (A := Bank M Slot) (i := .inr 3) (k := .inl k) Sum.inl_ne_inr xs).symm
    | inr k => fin_cases k <;> rfl

private theorem terminator_step (first out : List Bool) :
    (machine M eIn eOut).step (external M eIn eOut 7 (emptyLocal M) [] first [] out) =
      some (external M eIn eOut 8 (emptyLocal M) [] first [] (false :: out)) := by
  change some (stepAux (code M eIn eOut (.inr 7)) (M.initialState, none)
    (pack (emptyLocal M) (saved [] first [] out))) = _
  change some (atLabel (Sum.inr 8 : Label M Phase) M.initialState
    (update (pack (emptyLocal M) (saved [] first [] out)) (.inr 3) (false :: out))) = _
  rw (config := { transparency := .default }) [right_update, saved_3]
  rfl

private theorem slots_ne {a b : Slot} (h : a ≠ b) :
    (Sum.inr a : M.K ⊕ Slot) ≠ Sum.inr b := fun e => h (Sum.inr.inj e)

private theorem foldBool (slot : Slot) (xs : List Bool) :
    (xs.flatMap fun a => word (A := Bank M Slot) (dst := Sum.inr slot) id none (id a)) = xs :=
  List.flatMap_singleton' xs

private abbrev stepper := (machine M eIn eOut).step

private def timed {C : Type} (f : C → Option C) (n : ℕ) (a : C) (b : Option C)
    (h : (flip Option.bind f)^[n] (some a) = b) : EvalsToInTime f a b n :=
  ⟨⟨n, h⟩, le_rfl⟩

private def prepare (xs ys : List Bool) :
    EvalsToInTime (stepper M eIn eOut) (initList (machine M eIn eOut) (delimit xs ++ ys))
      (some (entering M (Extra Slot) (saved [] [] ys.reverse []) false (ret false)
        (xs.map eIn.symm))) (xs.length + 1 + (ys.length + 1 + (xs.length + 1))) := by
  let f := stepper M eIn eOut
  let base := pack (emptyLocal M) (saved [] [] [] [])
  have initial := MachinePairTransfer.run_unframe (A := Bank M Slot)
    (src := Sum.inr 0) (dst := Sum.inr 1) (slots_ne M (by decide)) (Equiv.refl Bool) id (.inr 0) (.inr 1)
    (code M eIn eOut) rfl M.initialState base xs ys []
  have h₀ : (flip Option.bind f)^[xs.length + 1]
      (some (initList (machine M eIn eOut) (delimit xs ++ ys))) =
      some (external M eIn eOut 1 (emptyLocal M) ys xs.reverse [] []) := by
    rw (config := { transparency := .default }) [start_cfg]
    have hm : (delimit xs).map (Equiv.refl Bool).symm = delimit xs := List.map_id _
    simp only [base, place] at initial
    repeat rw (config := { transparency := .default }) [right_update] at initial
    rw (config := { transparency := .default })
      [hm, List.map_id, List.append_nil, saved_0, saved_1, saved_0, saved_1] at initial
    exact initial
  have buffer := MachinePairTransfer.run (A := Bank M Slot)
    (src := Sum.inr 0) (dst := Sum.inr 2) (slots_ne M (by decide)) id id none (.inr 1) (.inr 2)
    (code M eIn eOut) rfl M.initialState (pack (emptyLocal M) (saved [] xs.reverse [] [])) ys []
  have h₁ : (flip Option.bind f)^[ys.length + 1]
      (some (external M eIn eOut 1 (emptyLocal M) ys xs.reverse [] [])) =
      some (external M eIn eOut 2 (emptyLocal M) [] xs.reverse ys.reverse []) := by
    simp only [place] at buffer
    repeat rw (config := { transparency := .default }) [right_update] at buffer
    rw (config := { transparency := .default })
      [foldBool M 2, List.append_nil, saved_0, saved_2, saved_0, saved_2] at buffer
    exact buffer
  have load := MachinePairTransfer.run (A := Bank M Slot)
    (src := Sum.inr 1) (dst := Sum.inl M.k₀) Sum.inr_ne_inl id eIn.symm none
    (.inr 2) (.inl (false, M.main)) (code M eIn eOut) rfl M.initialState
    (pack (emptyLocal M) (saved [] [] ys.reverse [])) xs.reverse []
  have h₂ : (flip Option.bind f)^[xs.length + 1]
      (some (external M eIn eOut 2 (emptyLocal M) [] xs.reverse ys.reverse [])) =
      some (entering M (Extra Slot) (saved [] [] ys.reverse []) false (ret false)
        (xs.map eIn.symm)) := by
    have start :
        place (A := Bank M Slot) (.inr 1) (.inl M.k₀)
          (pack (emptyLocal M) (saved [] [] ys.reverse [])) xs.reverse [] =
        pack (emptyLocal M) (saved [] xs.reverse ys.reverse []) := by
      rw (config := { transparency := .default }) [place, right_update, left_update, saved_1, update_eq_self]
    have stop :
        place (A := Bank M Slot) (.inr 1) (.inl M.k₀)
          (pack (emptyLocal M) (saved [] [] ys.reverse [])) [] (xs.map eIn.symm) =
          pack (initList M (xs.map eIn.symm)).stk (saved [] [] ys.reverse []) := by
      rw (config := { transparency := .default })
        [place, right_update, left_update, saved_1, initList_stacks, only_eq_update]
      rfl
    have map : (xs.reverse.reverse.flatMap fun a =>
        word (A := Bank M Slot) (dst := Sum.inl M.k₀) eIn.symm none (id a)) = xs.map eIn.symm :=
      by rw [List.reverse_reverse]; exact foldMap eIn.symm xs
    rw (config := { transparency := .default }) [start, map, List.append_nil, stop] at load
    rw (config := { transparency := .default }) [List.length_reverse] at load
    exact load
  exact EvalsToInTime.trans _ _ _ _ _ _
    (EvalsToInTime.trans _ _ _ _ _ _ (timed _ _ _ _ h₀) (timed _ _ _ _ h₁)) (timed _ _ _ _ h₂)

private def finish (first : List Bool) (second : List (M.Γ M.k₁)) :
    EvalsToInTime (stepper M eIn eOut)
      (returned M (Extra Slot) (saved [] first.reverse [] []) true (ret true) second)
      (some (haltList (machine M eIn eOut) (delimit first ++ second.map eOut)))
      (1 + (first.length + 1 + (1 + (second.length + 1 + (second.length + 1))))) := by
  let f := stepper M eIn eOut
  let rawSecond := second.map eOut
  have transfer := MachinePairTransfer.run (A := Bank M Slot)
    (src := Sum.inl M.k₁) (dst := Sum.inr 2) Sum.inl_ne_inr eOut id none
    (.inr 5) (.inr 6) (code M eIn eOut) rfl M.initialState
    (pack (emptyLocal M) (saved [] first.reverse [] [])) second []
  have h₅ : (flip Option.bind f)^[second.length + 1]
      (some (returned M (Extra Slot) (saved [] first.reverse [] []) true (ret true) second)) =
      some (external M eIn eOut 6 (emptyLocal M) [] first.reverse rawSecond.reverse []) := by
    have start : returned M (Extra Slot) (saved [] first.reverse [] []) true (ret true) second =
        atLabel (Sum.inr 5 : Label M Phase) M.initialState
          (place (A := Bank M Slot) (.inl M.k₁) (.inr 2)
            (pack (emptyLocal M) (saved [] first.reverse [] [])) second []) := by
      change atLabel (Sum.inr 5 : Label M Phase) M.initialState
        (pack (haltList M second).stk (saved [] first.reverse [] [])) = _
      rw (config := { transparency := .default })
        [haltList_stacks, only_eq_update, place, left_update, right_update, saved_2]
      rfl
    have stop : place (A := Bank M Slot) (.inl M.k₁) (.inr 2)
        (pack (emptyLocal M) (saved [] first.reverse [] [])) [] rawSecond.reverse =
        pack (emptyLocal M) (saved [] first.reverse rawSecond.reverse []) := by
      rw (config := { transparency := .default })
        [place, left_update, right_update, saved_2, update_eq_self]
    have map : (second.reverse.flatMap fun a =>
        word (A := Bank M Slot) (dst := Sum.inr 2) id none (eOut a)) = rawSecond.reverse := by
      change (second.reverse.flatMap fun a => [eOut a]) = (second.map eOut).reverse
      rw [foldMap, List.map_reverse]
    rw (config := { transparency := .default }) [← start, map, List.append_nil, stop] at transfer
    exact transfer
  have dump := MachinePairTransfer.run (A := Bank M Slot)
    (src := Sum.inr 2) (dst := Sum.inr 3) (slots_ne M (by decide)) id id none (.inr 6) (.inr 7)
    (code M eIn eOut) rfl M.initialState (pack (emptyLocal M) (saved [] first.reverse [] []))
    rawSecond.reverse []
  have h₆ : (flip Option.bind f)^[second.length + 1]
      (some (external M eIn eOut 6 (emptyLocal M) [] first.reverse rawSecond.reverse [])) =
      some (external M eIn eOut 7 (emptyLocal M) [] first.reverse [] rawSecond) := by
    simp only [place] at dump
    repeat rw (config := { transparency := .default }) [right_update] at dump
    rw (config := { transparency := .default })
      [foldBool M 3, List.append_nil, List.reverse_reverse, List.length_reverse,
       saved_2, saved_3, saved_2, saved_3] at dump
    rw (config := { transparency := .default }) [show rawSecond.length = second.length from List.length_map _] at dump
    exact dump
  have frame := MachinePairTransfer.run (A := Bank M Slot)
    (src := Sum.inr 1) (dst := Sum.inr 3) (slots_ne M (by decide)) id id (some true) (.inr 8) (.inr 9)
    (code M eIn eOut) rfl M.initialState (pack (emptyLocal M) (saved [] [] [] []))
    first.reverse (false :: rawSecond)
  have h₈ : (flip Option.bind f)^[first.length + 1]
      (some (external M eIn eOut 8 (emptyLocal M) [] first.reverse [] (false :: rawSecond))) =
      some (external M eIn eOut 9 (emptyLocal M) [] [] [] (delimit first ++ rawSecond)) := by
    have map : (first.reverse.reverse.flatMap (fun a =>
        word (A := Bank M Slot) (dst := Sum.inr 3) id (some true) (id a)) : List Bool) ++ false :: rawSecond =
        delimit first ++ rawSecond := by
      rw [List.reverse_reverse]
      exact frame_append first rawSecond
    simp only [place] at frame
    repeat rw (config := { transparency := .default }) [right_update] at frame
    rw (config := { transparency := .default })
      [map, List.length_reverse, saved_1, saved_3, saved_1, saved_3] at frame
    exact frame
  have h₇ := terminator_step M eIn eOut first.reverse rawSecond
  have h₉ := stop_step M eIn eOut (delimit first ++ rawSecond)
  exact EvalsToInTime.trans _ _ _ _ _ _
    (EvalsToInTime.trans _ _ _ _ _ _
      (EvalsToInTime.trans _ _ _ _ _ _
        (EvalsToInTime.trans _ _ _ _ _ _ (timed _ _ _ _ h₅) (timed _ _ _ _ h₆))
        (timed _ 1 _ _ h₇))
      (timed _ _ _ _ h₈))
    (timed _ 1 _ _ h₉)

private def callBoth (xs ys : List Bool) (us vs : List (M.Γ M.k₁))
    (s t : ℕ) (first : TM2OutputsInTime M (xs.map eIn.symm) (some us) s)
    (second : TM2OutputsInTime M (ys.map eIn.symm) (some vs) t) :
    EvalsToInTime (stepper M eIn eOut)
      (entering M (Extra Slot) (saved [] [] ys.reverse []) false (ret false) (xs.map eIn.symm))
      (some (returned M (Extra Slot) (saved [] (us.map eOut).reverse [] []) true (ret true) vs))
      (t + ((ys.length + 1 + (us.length + 1)) + s)) := by
  have run := MachinePairMapCalls.run_pair M eIn eOut (E := Slot) 1 2 (by decide) ret
    4 (caller M eIn eOut) rfl rfl (saved [] [] ys.reverse []) (ys₂ := vs) (t₂ := t) first
  have call := run (by
    change TM2OutputsInTime M (ys.reverse.reverse.map eIn.symm) (some vs) t
    rw [List.reverse_reverse]
    exact second)
  have h₁ : (saved [] [] ys.reverse []) 1 = [] := rfl
  have h₂ : (saved [] [] ys.reverse []) 2 = ys.reverse := rfl
  rw (config := { transparency := .default })
    [h₁, List.append_nil, List.map_reverse, saved_1, saved_2, h₂, List.length_reverse] at call
  exact call

/-- From an encoded pair, run the transformer on both independent words,
then produce both transformed words in exactly the official pair framing. -/
noncomputable def outputs (xs ys : List Bool) (us vs : List (M.Γ M.k₁))
    (s t : ℕ) (first : TM2OutputsInTime M (xs.map eIn.symm) (some us) s)
    (second : TM2OutputsInTime M (ys.map eIn.symm) (some vs) t) :
    TM2OutputsInTime (machine M eIn eOut) (delimit xs ++ ys)
      (some (delimit (us.map eOut) ++ vs.map eOut))
      (2*xs.length + 2*ys.length + 2*us.length + 2*vs.length + s + t + 10) := by
  have run := EvalsToInTime.trans (stepper M eIn eOut) _ _ _ _ _
    (EvalsToInTime.trans (stepper M eIn eOut) _ _ _ _ _
      (prepare M eIn eOut xs ys) (callBoth M eIn eOut xs ys us vs s t first second))
    (finish M eIn eOut (us.map eOut) vs)
  refine ⟨run.toEvalsTo, run.steps_le_m.trans ?_⟩
  simp only [List.length_map]
  omega

/-- Pair encoding used by the statement: frame the first word, then append the second. -/
def pairEncoding {X : Type} (e : X → List Bool) (p : X × X) : List Bool :=
  delimit (e p.1) ++ e p.2

private theorem recode {V : Type} (e : V ≃ Bool) (xs : List Bool) :
    (xs.map e.symm).map e = xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [ih]

private theorem polynomial_mono (p : Polynomial ℕ) {n m : ℕ} (h : n ≤ m) :
    p.eval n ≤ p.eval m := by
  simp only [Polynomial.eval_eq_sum, Polynomial.sum]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

/-- Apply a polynomial-time Bool-word transformer independently to both
components of a framed pair. Only the transformer's guarantee on valid
single-component encodings is used. -/
noncomputable def computePairs {D Y : Type} {ea : D → List Bool} {eb : Y → List Bool}
    {f : D → Y} (h : TM2ComputableInPolyTime ea eb f) :
    TM2ComputableInPolyTime (pairEncoding ea) (pairEncoding eb) (fun p => (f p.1, f p.2)) where
  tm := machine h.tm h.inputAlphabet h.outputAlphabet
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := C 4 * X + C (4 * GraphIsoResearch.MachineGrowth.stepBound h.tm + 2) * h.time + C 10
  outputsFun p := by
    let l := (pairEncoding ea p).length
    let B := GraphIsoResearch.MachineGrowth.stepBound h.tm
    let a := (ea p.1).length
    let b := (ea p.2).length
    let u := (eb (f p.1)).length
    let v := (eb (f p.2)).length
    let s := h.time.eval a
    let t := h.time.eval b
    let pTime := h.time.eval l
    have run := outputs h.tm h.inputAlphabet h.outputAlphabet (ea p.1) (ea p.2)
      ((eb (f p.1)).map h.outputAlphabet.symm) ((eb (f p.2)).map h.outputAlphabet.symm)
      s t (h.outputsFun p.1) (h.outputsFun p.2)
    change TM2OutputsInTime (machine h.tm h.inputAlphabet h.outputAlphabet)
      ((delimit (ea p.1) ++ ea p.2).map id)
      (some ((delimit (eb (f p.1)) ++ eb (f p.2)).map id))
      ((C 4 * X + C (4 * B + 2) * h.time + C 10 : Polynomial ℕ).eval l)
    rw (config := { transparency := .default }) [List.map_id, List.map_id]
    rw (config := { transparency := .default }) [recode, recode] at run
    simp only [List.length_map] at run
    refine ⟨run.toEvalsTo, run.steps_le_m.trans ?_⟩
    have hl : a + b ≤ l := by
      change (ea p.1).length + (ea p.2).length ≤ (delimit (ea p.1) ++ ea p.2).length
      rw [List.length_append, delimit_length]
      omega
    have hs : s ≤ pTime := polynomial_mono _ (by omega)
    have ht : t ≤ pTime := polynomial_mono _ (by omega)
    have hu : u ≤ a + s * B := GraphIsoResearch.MachineGrowth.poly_output_length h p.1
    have hv : v ≤ b + t * B := GraphIsoResearch.MachineGrowth.poly_output_length h p.2
    have hsB := Nat.mul_le_mul_right B hs
    have htB := Nat.mul_le_mul_right B ht
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    change 2*a + 2*b + 2*u + 2*v + s + t + 10 ≤ 4*l + (4*B+2)*pTime + 10
    have rate : (4*B+2)*pTime = 4*(pTime*B) + 2*pTime := by ring
    rw [rate]
    omega

/-- Pair closure for exactly the graph encodings of the open conjecture. -/
noncomputable def computeGraphPairs
    {f : OMA.S_wpc_graph_isomorphism_in_p.FiniteGraph →
      OMA.S_wpc_graph_isomorphism_in_p.FiniteGraph}
    (h : TM2ComputableInPolyTime OMA.S_wpc_graph_isomorphism_in_p.encodeGraph
      OMA.S_wpc_graph_isomorphism_in_p.encodeGraph f) :
    TM2ComputableInPolyTime OMA.S_wpc_graph_isomorphism_in_p.encodeGraphPair
      OMA.S_wpc_graph_isomorphism_in_p.encodeGraphPair (fun p => (f p.1, f p.2)) :=
  computePairs h

end GraphIsoResearch.MachinePairDriver


/- bundled MachineBoolAnd -/




/-! A one-step conjunction continuation for two results on a shared input. -/

namespace GraphIsoResearch.MachineBoolAnd

open Turing Turing.TM2 Polynomial
open Computability (encodeBool)

/-- The first test's result occupies the head of the two-bit word. -/
def encodeResults (p : Bool × Bool) : List Bool := [p.1, p.2]

def conjunction (p : Bool × Bool) : Bool := p.1 && p.2

/-- Read both test results and leave their conjunction in one transition. -/
def machine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := fun _ =>
    .pop false (fun _ b => b.getD false)
      (.pop false (fun a b => a && b.getD false)
        (.push true id (.load (fun _ => false) .halt)))

theorem step (a b : Bool) :
    machine.step (initList machine [a, b]) = some (haltList machine [a && b]) := by
  have ext {x y : machine.Cfg} (hl : x.l = y.l) (hv : x.var = y.var)
      (hs : x.stk = y.stk) : x = y := by
    cases x; cases y; congr
  apply congrArg some
  apply ext
  · rfl
  · rfl
  · funext k
    cases k <;> rfl

noncomputable def compute :
    TM2ComputableInPolyTime encodeResults encodeBool conjunction where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun p := by
    refine ⟨⟨1, ?_⟩, by simp⟩
    change machine.step (initList machine [p.1, p.2]) =
      some (haltList machine [p.1 && p.2])
    exact step p.1 p.2

/-- A retained-input caller that returns the two test bits supplies the only
additional machine needed to take conjunction. -/
noncomputable def ofGather {X A : Type} {encode : X → List A} {P a : X → Bool}
    (gather : TM2ComputableInPolyTime encode encodeResults (fun x => (P x, a x))) :
    TM2ComputableInPolyTime encode encodeBool (fun x => P x && a x) :=
  MachineComposition.compose gather compute

section TwoCalls

open MachinePorts GraphIsomorphismResearch.MachineSimulation StateTransition Turing.MachineStacks

variable (M N : FinTM2) (A : Type)

abbrev Index := M.K ⊕ (N.K ⊕ Fin 3)

def Alphabet : Index M N → Type
  | .inl k => M.Γ k
  | .inr (.inl k) => N.Γ k
  | .inr (.inr k) => if k.val = 0 then A else Bool

abbrev Label (C : Type) := M.Λ ⊕ (N.Λ ⊕ (Bool ⊕ C))
abbrev Reg := (M.σ × N.σ) × Option Bool

def banks (xs : ∀ k, List (M.Γ k)) (ys : ∀ k, List (N.Γ k))
    (raw : List A) (scratch out : List Bool) : ∀ k, List (Alphabet M N A k)
  | .inl k => xs k
  | .inr (.inl k) => ys k
  | .inr (.inr k) => if h : k.val = 0 then by simpa [Alphabet, h] using raw
    else by simpa [Alphabet, h] using (if k.val = 1 then scratch else out)

private def leftPorts : Ports M.Γ (Alphabet M N A) where
  index := Function.Embedding.inl
  symbol := fun _ => Equiv.refl _

private def rightPorts : Ports N.Γ (Alphabet M N A) where
  index := Function.Embedding.inl.trans Function.Embedding.inr
  symbol := fun _ => Equiv.refl _

variable {C : Type}

abbrev Code := C → Stmt (Alphabet M N A) (Label M N C) (Reg M N)

private def leftLabel : M.Λ ↪ Label M N C := Function.Embedding.inl

private def rightLabel : N.Λ ↪ Label M N C :=
  Function.Embedding.inl.trans Function.Embedding.inr

def joint (afterRight : Bool) : Label M N C := .inr (.inr (.inl afterRight))

def reg (m : M.σ) (n : N.σ) : Reg M N := ((m, n), none)

noncomputable def leftContext (bank : ∀ k, List (Alphabet M N A k)) :
    Context M.Γ (Alphabet M N A) M.Λ (Label M N C) M.σ (Reg M N) :=
  (leftPorts M N A).context bank (leftLabel M N) (some (joint M N false))
    (fun m => reg M N m N.initialState) (fun v => v.1.1)
    (fun _ m => reg M N m N.initialState) (fun _ => rfl) (fun _ _ => rfl)

noncomputable def rightContext (bank : ∀ k, List (Alphabet M N A k)) :
    Context N.Γ (Alphabet M N A) N.Λ (Label M N C) N.σ (Reg M N) :=
  (rightPorts M N A).context bank (rightLabel M N) (some (joint M N true))
    (fun n => reg M N M.initialState n) (fun v => v.1.2)
    (fun _ n => reg M N M.initialState n) (fun _ => rfl) (fun _ _ => rfl)

noncomputable def program (mOut : M.Γ M.k₁ → Bool) (nOut : N.Γ N.k₁ → Bool)
    (copyCode : Code M N A (C := C)) :
    Label M N C → Stmt (Alphabet M N A) (Label M N C) (Reg M N)
  | .inl m => (leftContext M N A (fun _ => [])).compile (M.m m)
  | .inr (.inl n) => (rightContext M N A (fun _ => [])).compile (N.m n)
  | .inr (.inr (.inl false)) =>
      .load (fun _ => reg M N M.initialState N.initialState)
        (.goto (fun _ => .inr (.inl N.main)))
  | .inr (.inr (.inl true)) =>
      .pop (.inl M.k₁) (fun v a => (v.1, a.map mOut))
        (.pop (.inr (.inl N.k₁)) (fun v b => (v.1, some (v.2.getD false && (b.map nOut).getD false)))
          (.push (.inr (.inr 2)) (fun v => v.2.getD false)
            (.load (fun _ => reg M N M.initialState N.initialState) .halt)))
  | .inr (.inr (.inr c)) => copyCode c

private theorem left_install (xs : ∀ k, List (M.Γ k)) (ys : ∀ k, List (N.Γ k))
    (raw : List A) (scratch out : List Bool) :
    (leftPorts M N A).install xs (banks M N A (fun _ => []) ys raw scratch out) =
      banks M N A xs ys raw scratch out := by
  apply (leftPorts M N A).install_eq
  · intro k
    change (xs k).map id = xs k
    exact List.map_id _
  · intro j hj
    cases j with
    | inl k => exact (hj ⟨k, rfl⟩).elim
    | inr j => cases j <;> rfl

private theorem right_install (xs : ∀ k, List (M.Γ k)) (ys : ∀ k, List (N.Γ k))
    (raw : List A) (scratch out : List Bool) :
    (rightPorts M N A).install ys (banks M N A xs (fun _ => []) raw scratch out) =
      banks M N A xs ys raw scratch out := by
  apply (rightPorts M N A).install_eq
  · intro k
    change (ys k).map id = ys k
    exact List.map_id _
  · intro j hj
    cases j with
    | inl k => rfl
    | inr j =>
      cases j with
      | inl k => exact (hj ⟨k, rfl⟩).elim
      | inr k => rfl

def atBank (label : Option (Label M N C)) (bank : ∀ k, List (Alphabet M N A k)) :
    Cfg (Alphabet M N A) (Label M N C) (Reg M N) where
  l := label
  var := reg M N M.initialState N.initialState
  stk := bank

private theorem cfg_ext {x y : Cfg (Alphabet M N A) (Label M N C) (Reg M N)}
    (hl : x.l = y.l) (hv : x.var = y.var) (hs : x.stk = y.stk) : x = y := by
  cases x; cases y; congr

noncomputable def calls (mOut : M.Γ M.k₁ ≃ Bool) (nOut : N.Γ N.k₁ ≃ Bool)
    (copyCode : Code M N A (C := C))
    {xs : List (M.Γ M.k₀)} {ys : List (N.Γ N.k₀)} {a b : Bool} {t u : ℕ}
    (hx : TM2OutputsInTime M xs (some [mOut.symm a]) t)
    (hy : TM2OutputsInTime N ys (some [nOut.symm b]) u) :
    EvalsToInTime (TM2.step (program M N A mOut nOut copyCode))
      (atBank M N A (some (.inl M.main)) (banks M N A (initList M xs).stk (initList N ys).stk [] [] []))
      (some (atBank M N A none (banks M N A (fun _ => []) (fun _ => []) [] [] [a && b])))
      (1 + (u + (1 + t))) := by
  let Prog := program M N A mOut nOut copyCode
  let savedL := banks M N A (fun _ => []) (initList N ys).stk [] [] []
  let savedR := banks M N A (haltList M [mOut.symm a]).stk (fun _ => []) [] [] []
  let L := leftContext M N A (C := C) savedL
  let R := rightContext M N A (C := C) savedR
  have runL := L.simulate_eval (M' := Prog) (M := M.m)
    (fun l => (leftPorts M N A).compile_saved _ _ _ _ _ _ _ _ _ (M.m l)) hx
  have runR := R.simulate_eval (M' := Prog) (M := N.m)
    (fun l => (rightPorts M N A).compile_saved _ _ _ _ _ _ _ _ _ (N.m l)) hy
  let afterM := banks M N A (haltList M [mOut.symm a]).stk (initList N ys).stk [] [] []
  let afterN := banks M N A (haltList M [mOut.symm a]).stk (haltList N [nOut.symm b]).stk [] [] []
  have eL₁ : L.cfg (initList M xs) =
      atBank M N A (some (.inl M.main)) (banks M N A (initList M xs).stk (initList N ys).stk [] [] []) :=
    cfg_ext M N A rfl rfl (left_install M N A _ _ _ _ _)
  have eL₂ : L.cfg (haltList M [mOut.symm a]) = atBank M N A (some (joint M N false)) afterM :=
    cfg_ext M N A rfl rfl (left_install M N A _ _ _ _ _)
  have eR₁ : R.cfg (initList N ys) = atBank M N A (some (.inr (.inl N.main))) afterM :=
    cfg_ext M N A rfl rfl (right_install M N A _ _ _ _ _)
  have eR₂ : R.cfg (haltList N [nOut.symm b]) = atBank M N A (some (joint M N true)) afterN :=
    cfg_ext M N A rfl rfl (right_install M N A _ _ _ _ _)
  rw [eL₁,eL₂] at runL
  rw [eR₁,eR₂] at runR
  have mid : TM2.step Prog (atBank M N A (some (joint M N false)) afterM) =
      some (atBank M N A (some (.inr (.inl N.main))) afterM) := rfl
  have finish : TM2.step Prog (atBank M N A (some (joint M N true)) afterN) =
      some (atBank M N A none (banks M N A (fun _ => []) (fun _ => []) [] [] [a && b])) := by
    simp only [Prog, atBank, joint, TM2.step, program, TM2.stepAux]
    apply congrArg some
    apply cfg_ext M N A
    · rfl
    · rfl
    · funext k
      unfold afterN
      rw [haltList_stacks, haltList_stacks]
      cases k with
      | inl k =>
        by_cases h : k = M.k₁
        · subst k
          (simp [banks]; rfl)
        · (simp [banks, h]; rfl)
      | inr j =>
        cases j with
        | inl k =>
          by_cases h : k = N.k₁
          · subst k
            (simp [banks]; rfl)
          · (simp [banks, h]; rfl)
        | inr k =>
          fin_cases k <;> simp [banks]
          change [mOut (mOut.symm a) && nOut (nOut.symm b)] = [a && b]
          rw [mOut.apply_symm_apply, nOut.apply_symm_apply]
  exact EvalsToInTime.trans _ _ _ _ _ _
    (EvalsToInTime.trans _ _ _ _ _ _
      (EvalsToInTime.trans _ _ _ _ _ _ runL ⟨⟨1, mid⟩, le_rfl⟩) runR)
    ⟨⟨1, finish⟩, le_rfl⟩

noncomputable def combined [Fintype A] [Fintype C] (start : C)
    (mOut : M.Γ M.k₁ ≃ Bool) (nOut : N.Γ N.k₁ ≃ Bool)
    (copyCode : Code M N A (C := C)) : FinTM2 where
  K := Index M N
  kFin := by
    letI := M.kFin
    letI := N.kFin
    infer_instance
  k₀ := .inr (.inr 0)
  k₁ := .inr (.inr 2)
  Γ := Alphabet M N A
  Λ := Label M N C
  main := .inr (.inr (.inr start))
  ΛFin := by
    letI := M.ΛFin
    letI := N.ΛFin
    infer_instance
  σ := Reg M N
  initialState := reg M N M.initialState N.initialState
  σFin := by
    letI := M.σFin
    letI := N.σFin
    infer_instance
  Γk₀Fin := inferInstanceAs (Fintype A)
  m := program M N A mOut nOut copyCode

private theorem combined_init [Fintype A] [Fintype C] (start : C)
    (mOut : M.Γ M.k₁ ≃ Bool) (nOut : N.Γ N.k₁ ≃ Bool)
    (copyCode : Code M N A (C := C)) (xs : List A) :
    initList (combined M N A start mOut nOut copyCode) xs =
    atBank M N A (some (.inr (.inr (.inr start))))
      (banks M N A (fun _ => []) (fun _ => []) xs [] []) := by
  apply cfg_ext M N A
  · rfl
  · rfl
  · rw (config := {transparency := .default}) [initList_stacks]
    funext k
    rcases k with k | k
    · (simp [combined, atBank, banks, only]; rfl)
    rcases k with k | k
    · (simp [combined, atBank, banks, only]; rfl)
    fin_cases k <;> (simp [combined, atBank, banks, only]; rfl)

private theorem combined_halt [Fintype A] [Fintype C] (start : C)
    (mOut : M.Γ M.k₁ ≃ Bool) (nOut : N.Γ N.k₁ ≃ Bool)
    (copyCode : Code M N A (C := C)) (ys : List Bool) :
    haltList (combined M N A start mOut nOut copyCode) ys =
    atBank M N A none (banks M N A (fun _ => []) (fun _ => []) [] [] ys) := by
  apply cfg_ext M N A
  · rfl
  · rfl
  · rw (config := {transparency := .default}) [haltList_stacks]
    funext k
    rcases k with k | k
    · (simp [combined, atBank, banks, only]; rfl)
    rcases k with k | k
    · (simp [combined, atBank, banks, only]; rfl)
    fin_cases k <;> (simp [combined, atBank, banks, only]; rfl)

end TwoCalls

open StateTransition

/-- The precise entry contract for a copy loop feeding two independently
compiled tests. The tests themselves need no assumptions about their ports. -/
noncomputable def withCopy {X A C : Type} [Fintype A] [Fintype C]
    {encode : X → List A} {P a : X → Bool}
    (m : TM2ComputableInPolyTime encode encodeBool P)
    (n : TM2ComputableInPolyTime encode encodeBool a) (start : C)
    (copyCode : Code m.tm n.tm A (C := C)) (copyTime : Polynomial ℕ)
    (copy : ∀ xs : List A,
      EvalsToInTime (TM2.step (program m.tm n.tm A m.outputAlphabet n.outputAlphabet copyCode))
        (atBank m.tm n.tm A (some (.inr (.inr (.inr start))))
          (banks m.tm n.tm A (fun _ => []) (fun _ => []) xs [] []))
        (some (atBank m.tm n.tm A (some (.inl m.tm.main))
          (banks m.tm n.tm A
            (initList m.tm (xs.map m.inputAlphabet.symm)).stk
            (initList n.tm (xs.map n.inputAlphabet.symm)).stk [] [] [])))
        (copyTime.eval xs.length)) :
    TM2ComputableInPolyTime encode encodeBool (fun x => P x && a x) where
  tm := combined m.tm n.tm A start m.outputAlphabet n.outputAlphabet copyCode
  inputAlphabet := Equiv.refl A
  outputAlphabet := Equiv.refl Bool
  time := (1 + (n.time + (1 + m.time))) + copyTime
  outputsFun x := by
    have hfirst := m.outputsFun x
    have hsecond := n.outputsFun x
    have joined := calls m.tm n.tm A m.outputAlphabet n.outputAlphabet copyCode hfirst hsecond
    have h := EvalsToInTime.trans _ _ _ _ _ _ (copy (encode x)) joined
    rw (config := {transparency := .default})
      [← combined_init m.tm n.tm A start m.outputAlphabet n.outputAlphabet copyCode,
       ← combined_halt m.tm n.tm A start m.outputAlphabet n.outputAlphabet copyCode] at h
    change TM2OutputsInTime (combined m.tm n.tm A start m.outputAlphabet n.outputAlphabet copyCode)
      ((encode x).map id) (some [(P x && a x)]) _
    rw (config := {transparency := .default}) [List.map_id]
    simp only [TM2OutputsInTime, Polynomial.eval_add, Polynomial.eval_one]
    exact h


end GraphIsoResearch.MachineBoolAnd


/- bundled MachineBoolCopy -/


namespace GraphIsoResearch.MachineBoolCopy

open Turing Turing.TM2 StateTransition Function Turing.MachineStacks Polynomial
open MachineBoolAnd

variable (M N : FinTM2)

private abbrev raw : MachineBoolAnd.Index M N := .inr (.inr 0)
private abbrev scratch : MachineBoolAnd.Index M N := .inr (.inr 1)
private abbrev left : MachineBoolAnd.Index M N := .inl M.k₀
private abbrev right : MachineBoolAnd.Index M N := .inr (.inl N.k₀)
private abbrev label (phase : Bool) : Label M N Bool := .inr (.inr (.inr phase))

/-- Reverse the shared input onto scratch, then distribute it in forward order. -/
def copyCode (mIn : Bool → M.Γ M.k₀) (nIn : Bool → N.Γ N.k₀) : Code M N Bool (C := Bool)
  | false => MachinePairTransfer.code (raw M N) (scratch M N) id id none
      (label M N false) (label M N true)
  | true => MachineDuplicate.code (scratch M N) (left M N) (right M N) id
      mIn nIn (label M N true) (.inl M.main)

private theorem staged (xs : List Bool) :
    update (fun k => ([] : List (Alphabet M N Bool k))) (raw M N) xs =
      banks M N Bool (fun _ => []) (fun _ => []) xs [] [] := by
  funext k
  rcases k with k | (k | k)
  · rfl
  · rfl
  · fin_cases k <;> rfl

private theorem ready (xs : List (M.Γ M.k₀)) (ys : List (N.Γ N.k₀)) :
    update (update (fun k => ([] : List (Alphabet M N Bool k))) (left M N) xs)
      (right M N) ys =
      banks M N Bool (initList M xs).stk (initList N ys).stk [] [] [] := by
  rw [initList_stacks, initList_stacks]
  funext k
  rcases k with k | (k | k)
  · by_cases h : k = M.k₀
    · subst k
      (simp [banks, left, right, Function.update]; rfl)
    · (simp [banks, left, right, Function.update, h]; rfl)
  · by_cases h : k = N.k₀
    · subst k
      (simp [banks, right, Function.update]; rfl)
    · (simp [banks, left, right, Function.update, h]; rfl)
  · fin_cases k <;> rfl

/-- Copying does not touch either controller register or any other stack. -/
theorem run_copy (mIn : Bool → M.Γ M.k₀) (nIn : Bool → N.Γ N.k₀)
    (mOut : M.Γ M.k₁ → Bool) (nOut : N.Γ N.k₁ → Bool) (xs : List Bool) :
    (flip Option.bind (TM2.step (program M N Bool mOut nOut (copyCode M N mIn nIn))))^[
      (xs.length+1)+(xs.length+1)]
      (some (atBank M N Bool (some (label M N false))
        (banks M N Bool (fun _ => []) (fun _ => []) xs [] []))) =
      some (atBank M N Bool (some (.inl M.main))
        (banks M N Bool (initList M (xs.map mIn)).stk (initList N (xs.map nIn)).stk [] [] [])) := by
  have ht : raw M N ≠ scratch M N := by
    intro h
    have h' := Sum.inr.inj (Sum.inr.inj h)
    exact (by decide : (0 : Fin 3) ≠ 1) h'
  have hl : scratch M N ≠ left M N := by intro h; cases h
  have hr : scratch M N ≠ right M N := by intro h; cases Sum.inr.inj h
  have hd : left M N ≠ right M N := by intro h; cases h
  have h := MachineDuplicate.install ht hl hr hd
    (Equiv.refl Bool) (Equiv.refl Bool) mIn nIn
    (label M N false) (label M N true) (.inl M.main)
    (program M N Bool mOut nOut (copyCode M N mIn nIn))
    rfl rfl (M.initialState, N.initialState) xs
  change (flip Option.bind (TM2.step (program M N Bool mOut nOut (copyCode M N mIn nIn))))^[
      (xs.length+1)+(xs.length+1)]
      (some (atBank M N Bool (some (label M N false))
        (update (fun k => ([] : List (Alphabet M N Bool k))) (raw M N) (xs.map id)))) =
      some (atBank M N Bool (some (.inl M.main))
        (update (update (fun k => ([] : List (Alphabet M N Bool k))) (left M N)
          (xs.map mIn)) (right M N) (xs.map nIn))) at h
  rw (config := { transparency := .default }) [List.map_id, staged, ready] at h
  exact h

/-- Run two polynomial-time Boolean predicates on copies of the same encoded
input and halt with the official Boolean encoding of their conjunction. -/
noncomputable def computeAnd {X : Type} {encode : X → List Bool} {P Q : X → Bool}
    (m : TM2ComputableInPolyTime encode Computability.encodeBool P)
    (n : TM2ComputableInPolyTime encode Computability.encodeBool Q) :
    TM2ComputableInPolyTime encode Computability.encodeBool (fun x => P x && Q x) := by
  refine withCopy m n false (copyCode m.tm n.tm m.inputAlphabet.symm n.inputAlphabet.symm)
    (C 2 * Polynomial.X + C 2) (fun xs => ?_)
  exact ⟨⟨(xs.length+1)+(xs.length+1),
    run_copy m.tm n.tm m.inputAlphabet.symm n.inputAlphabet.symm
      m.outputAlphabet n.outputAlphabet xs⟩, by
        simp only [eval_add, eval_mul, eval_C, eval_X]
        omega⟩

end GraphIsoResearch.MachineBoolCopy


/- bundled MachineFiniteExceptions -/


namespace GraphIsoResearch.MachineFiniteExceptions
open Turing Turing.TM2 Polynomial
open Computability (encodeBool)

/-- One transition negates one encoded Boolean and clears the input stack. -/
def notMachine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  m := fun _ => .pop false (fun _ bit => !bit.getD false)
    (.push true id (.load (fun _ => false) .halt))

theorem not_step (b : Bool) :
    notMachine.step (initList notMachine [b]) = some (haltList notMachine [!b]) := by
  have ext {x y : notMachine.Cfg} (hl : x.l = y.l) (hv : x.var = y.var)
      (hs : x.stk = y.stk) : x = y := by cases x; cases y; congr
  apply congrArg some
  apply ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

noncomputable def notCompute : TM2ComputableInPolyTime encodeBool encodeBool Bool.not where
  tm := notMachine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun b := by
    refine ⟨⟨1, ?_⟩, by simp⟩
    change notMachine.step (initList notMachine [b]) = some (haltList notMachine [!b])
    exact not_step b

noncomputable def complement {X : Type} {enc : X → List Bool} {P : X → Bool}
    (h : TM2ComputableInPolyTime enc encodeBool P) :
    TM2ComputableInPolyTime enc encodeBool (fun x => !(P x)) :=
  MachineComposition.compose h notCompute

noncomputable def disjoin {X : Type} {enc : X → List Bool} {P Q : X → Bool}
    (p : TM2ComputableInPolyTime enc encodeBool P)
    (q : TM2ComputableInPolyTime enc encodeBool Q) :
    TM2ComputableInPolyTime enc encodeBool (fun x => P x || Q x) := by
  have h := complement (MachineBoolCopy.computeAnd (complement p) (complement q))
  simpa only [Bool.not_and, Bool.not_not] using h

/-- Given polynomial singleton recognizers, every fixed finite collection is
recognized in polynomial time. The list is fixed when the machine is built. -/
noncomputable def finiteMembership
    (single : ∀ word : List Bool, TM2ComputableInPolyTime (id : List Bool → List Bool)
      encodeBool (fun input => decide (input = word)))
    (words : List (List Bool)) :
    TM2ComputableInPolyTime (id : List Bool → List Bool) encodeBool
      (fun input => decide (input ∈ words)) := by
  induction words with
  | nil =>
    have c := MachineBoolCopy.computeAnd (single []) (complement (single []))
    simpa using c
  | cons w ws ih =>
    have c := disjoin (single w) ih
    have he : (fun x : List Bool => decide (x = w) || decide (x ∈ ws)) =
        (fun x => decide (x ∈ w :: ws)) := by
      funext x
      by_cases h : x = w <;> simp [h]
    rw [he] at c
    exact c

namespace Singleton

def S (word : List Bool) := {xs : List Bool // xs ∈ word.tails.toFinset}

instance (word : List Bool) : Fintype (S word) := inferInstanceAs (Fintype {xs : List Bool // xs ∈ word.tails.toFinset})

def start (word : List Bool) : S word := ⟨word, by simp [List.mem_tails]⟩

def tail (word : List Bool) (p : S word) : S word := ⟨p.val.tail, by
  have hp : p.val <:+ word := by simpa [List.mem_tails] using p.property
  simp only [List.mem_toFinset, List.mem_tails]
  exact (List.tail_suffix p.val).trans hp⟩

def advance (word : List Bool) (p : Option (S word)) (b : Bool) : Option (S word) :=
  match p with
  | none => none
  | some q => if q.val.head? = some b then some (tail word q) else none

def accept (word : List Bool) (p : Option (S word)) : Bool :=
  match p with | none => false | some q => decide (q.val = [])

def machine (word : List Bool) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Option Bool × Option (S word)
  initialState := (none, some (start word))
  m := fun _ => .pop false (fun r b => (b,r.2))
    (.branch (fun r => r.1.isNone)
      (.push true (fun r => accept word r.2)
        (.load (fun _ => (none,some (start word))) .halt))
      (.load (fun r => (none,advance word r.2 (r.1.getD false))) (.goto (fun _ => ()))))

def scanning (word : List Bool) (xs : List Bool) (p : Option (S word)) : (machine word).Cfg where
  l := some ()
  var := (none,p)
  stk | false => xs | true => []

private theorem cfg_eq {word : List Bool} {a b : (machine word).Cfg}
    (hl : a.l = b.l) (hv : a.var = b.var) (hs : a.stk = b.stk) : a = b := by
  cases a; cases b; congr

private theorem scan_init (word xs : List Bool) :
    scanning word xs (some (start word)) = initList (machine word) xs := by
  apply cfg_eq <;> try rfl
  funext k; cases k <;> rfl

private theorem step_cons (word : List Bool) (b : Bool) (xs : List Bool) (p : Option (S word)) :
    (machine word).step (scanning word (b::xs) p) = some (scanning word xs (advance word p b)) := by
  apply congrArg some; apply cfg_eq <;> try rfl
  funext k; cases k <;> rfl

private theorem step_nil (word : List Bool) (p : Option (S word)) :
    (machine word).step (scanning word [] p) = some (haltList (machine word) [accept word p]) := by
  apply congrArg some; apply cfg_eq <;> try rfl
  funext k; cases k <;> rfl

def accepts (word : List Bool) (p : Option (S word)) (xs : List Bool) : Bool :=
  match p with | none => false | some q => decide (q.val = xs)

theorem accepts_nil (word : List Bool) (p : Option (S word)) :
    accepts word p [] = accept word p := by cases p <;> rfl

theorem accepts_cons (word : List Bool) (p : Option (S word)) (b : Bool) (xs : List Bool) :
    accepts word p (b::xs) = accepts word (advance word p b) xs := by
  cases p with
  | none => rfl
  | some q =>
    rcases q with ⟨pending, hp⟩
    cases pending with
    | nil => simp [accepts, advance]
    | cons a rest =>
      cases a <;> cases b <;> simp [accepts, advance, tail]

theorem run (word xs : List Bool) (p : Option (S word)) :
    (flip Option.bind (machine word).step)^[xs.length+1] (some (scanning word xs p)) =
      some (haltList (machine word) [accepts word p xs]) := by
  induction xs generalizing p with
  | nil =>
    change (machine word).step (scanning word [] p) = _
    rw [step_nil, accepts_nil]
  | cons b xs ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change (flip Option.bind (machine word).step)^[xs.length+1]
      ((machine word).step (scanning word (b::xs) p)) = _
    rw [step_cons, ih, accepts_cons]

noncomputable def compute (word : List Bool) :
    TM2ComputableInPolyTime (id : List Bool → List Bool) encodeBool
      (fun input => decide (input = word)) where
  tm := machine word
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := X + 1
  outputsFun xs := by
    change TM2OutputsInTime (machine word) (xs.map id) (some ([decide (xs = word)].map id)) _
    rw (config := { transparency := .default }) [List.map_id, List.map_id]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    refine ⟨⟨xs.length+1, ?_⟩, le_rfl⟩
    rw [← scan_init]
    change (flip Option.bind (machine word).step)^[xs.length+1]
      (some (scanning word xs (some (start word)))) =
      some (haltList (machine word) [decide (xs = word)])
    have he : decide (word = xs) = decide (xs = word) := by
      by_cases h : xs = word
      · subst xs; rfl
      · have h' : word ≠ xs := Ne.symm h
        simp [h, h']
    have hr := run word xs (some (start word))
    change (flip Option.bind (machine word).step)^[xs.length+1]
      (some (scanning word xs (some (start word)))) =
      some (haltList (machine word) [decide (word = xs)]) at hr
    rw [he] at hr
    exact hr

end Singleton

/-- Unconditional polynomial-time recognition of any fixed finite word list. -/
noncomputable def computeFinite (words : List (List Bool)) :
    TM2ComputableInPolyTime (id : List Bool → List Bool) encodeBool
      (fun input => decide (input ∈ words)) := finiteMembership Singleton.compute words

/-- Arbitrary finite insertions and deletions preserve polynomial-time decidability.
Insertion takes precedence if the two fixed lists overlap. -/
noncomputable def finiteChanges {P : List Bool → Bool}
    (hP : TM2ComputableInPolyTime (id : List Bool → List Bool) encodeBool P)
    (inserted deleted : List (List Bool)) :
    TM2ComputableInPolyTime (id : List Bool → List Bool) encodeBool
      (fun input => decide (input ∈ inserted) || (P input && !(decide (input ∈ deleted)))) :=
  disjoin (computeFinite inserted)
    (MachineBoolCopy.computeAnd hP (complement (computeFinite deleted)))

end GraphIsoResearch.MachineFiniteExceptions


/- bundled TriangleDispatch -/


namespace GraphIsoResearch.TriangleDispatch

open Turing MachinePairDriver
open OMA.S_wpc_graph_isomorphism_in_p (encodeBool)

/-- Recognize a constant pair of classification bits in the official framing. -/
private noncomputable def constantPair (b : Bool) :
    TM2ComputableInPolyTime (pairEncoding encodeBool) encodeBool
      (fun p => decide (p = (b,b))) := by
  let enc := pairEncoding encodeBool
  let m := MachineFiniteExceptions.Singleton.compute (enc (b,b))
  refine { tm := m.tm, time := m.time, inputAlphabet := m.inputAlphabet,
           outputAlphabet := m.outputAlphabet, outputsFun := ?_ }
  rintro ⟨u,v⟩
  have h := m.outputsFun (enc (u,v))
  cases u <;> cases v <;> cases b <;> exact h

/-- Run the appropriate branch test if the two classifications agree and reject
mixed classifications. The classifier and both branch tests can use different machines. -/
noncomputable def compute {X : Type} {enc : X → List Bool} {q : X → Bool}
    {a b : X × X → Bool} (c : TM2ComputableInPolyTime enc encodeBool q)
    (m : TM2ComputableInPolyTime (pairEncoding enc) encodeBool a)
    (n : TM2ComputableInPolyTime (pairEncoding enc) encodeBool b) :
    TM2ComputableInPolyTime (pairEncoding enc) encodeBool
      (fun p => if q p.1 then (if q p.2 then a p else false)
                else (if q p.2 then false else b p)) := by
  let test := fun bit => MachineComposition.compose (computePairs c) (constantPair bit)
  have run := MachineFiniteExceptions.disjoin (MachineBoolCopy.computeAnd (test true) m)
    (MachineBoolCopy.computeAnd (test false) n)
  have eq : (fun p : X × X =>
      (decide ((q p.1,q p.2) = (true,true)) && a p) ||
      (decide ((q p.1,q p.2) = (false,false)) && b p)) =
      (fun p => if q p.1 then (if q p.2 then a p else false)
                else (if q p.2 then false else b p)) := by
    funext p
    cases h : q p.1 <;> cases k : q p.2 <;> simp
  exact eq ▸ run

end GraphIsoResearch.TriangleDispatch


/- bundled TriangleClassification -/



namespace GraphIsoResearch.TriangleClassification

open Turing OMA.S_wpc_graph_isomorphism_in_p

noncomputable def classify (g : FiniteGraph) : Bool :=
  TriangleMatrixScan.free g.n (adjBits g)

/-- A machine deciding the matrix scan from a unary order and adjacency payload
suffices for the entire classification and branch-dispatch hypothesis. -/
theorem dispatch_of_scan
    (scan : TM2ComputableInPolyTime TriangleInput.encoding encodeBool classify) :
    ∃ q : FiniteGraph → Bool,
      Nonempty (TM2ComputableInPolyTime encodeGraph encodeBool q) ∧
      (∀ g, q g = true ↔ g.graph.CliqueFree 3) ∧
      ∀ a b : FiniteGraph × FiniteGraph → Bool,
        Nonempty (TM2ComputableInPolyTime encodeGraphPair encodeBool a) →
        Nonempty (TM2ComputableInPolyTime encodeGraphPair encodeBool b) →
        Nonempty (TM2ComputableInPolyTime encodeGraphPair encodeBool
          (fun p => if q p.1 then (if q p.2 then a p else false)
                    else (if q p.2 then false else b p))) := by
  let m : TM2ComputableInPolyTime encodeGraph encodeBool classify :=
    MachineComposition.compose TriangleInput.compute scan
  refine ⟨classify,⟨m⟩,TriangleMatrixScan.correct,?_⟩
  rintro a b ⟨ha⟩ ⟨hb⟩
  exact ⟨TriangleDispatch.compute m ha hb⟩

end GraphIsoResearch.TriangleClassification


/- bundled TriangleCleanup -/



namespace GraphIsoResearch.TriangleCleanup

open Turing.TM2 Function

variable {I L R : Type} [DecidableEq I]
variable (output : I) (entry : Finset I → L) (read : Option Bool → R) (empty : R → Bool)
variable (idle : R) (answer : Bool)

/-- Each cleanup label handles one fixed finite set of remaining physical stacks.
The selected stack index is part of the finite control table. -/
noncomputable def code (s : Finset I) : Stmt (fun _ : I => Bool) L R :=
  if h : s.Nonempty then
    let i := h.choose
    .pop i (fun _ b => read b)
      (.branch empty (.load (fun _ => idle) (.goto (fun _ => entry (s.erase i))))
        (.load (fun _ => idle) (.goto (fun _ => entry s))))
  else .push output (fun _ => answer) (.load (fun _ => idle) .halt)

private def cfg (l : Option L) (stk : I → List Bool) : Cfg (fun _ : I => Bool) L R :=
  ⟨l,idle,stk⟩

variable (prog : L → Stmt (fun _ : I => Bool) L R)
variable (installed : ∀ s, prog (entry s) = code output entry read empty idle answer s)
variable (test : ∀ x, empty (read x) = x.isNone)
include installed test

private theorem drain (s : Finset I) (h : s.Nonempty) (old : I → List Bool) (xs : List Bool) :
    (flip Option.bind (step prog))^[xs.length+1]
      (some (cfg idle (some (entry s)) (update old h.choose xs))) =
      some (cfg idle (some (entry (s.erase h.choose))) (update old h.choose [])) := by
  induction xs with
  | nil =>
    change some (stepAux (prog (entry s)) _ _) = _
    rw [installed]
    simp [code,h,stepAux,cfg,test]
  | cons b bs ih =>
    have one : step prog (cfg idle (some (entry s)) (update old h.choose (b::bs))) =
        some (cfg idle (some (entry s)) (update old h.choose bs)) := by
      change some (stepAux (prog (entry s)) _ _) = _
      rw [installed]
      simp [code,h,stepAux,cfg,test]
    rw [List.length_cons,Nat.add_succ,Function.iterate_succ_apply]
    exact (congrArg ((flip Option.bind (step prog))^[bs.length+1]) one).trans ih

def cleared (s : Finset I) (old : I → List Bool) (i : I) : List Bool :=
  if i ∈ s then [] else old i

/-- Clock includes all data erasures, all empty-stack tests and the output step. -/
theorem run (s : Finset I) (old : I → List Bool) :
    (flip Option.bind (step prog))^[1 + ∑ i ∈ s, ((old i).length+1)]
      (some (cfg idle (some (entry s)) old)) =
      some (cfg idle none (update (cleared s old) output (answer :: cleared s old output))) := by
  induction s using Finset.strongInductionOn generalizing old
  rename_i s ih
  by_cases hn : s.Nonempty
  · let i := hn.choose
    have hi : i ∈ s := hn.choose_spec
    let later := s.erase i
    let next := update old i ([] : List Bool)
    have d := drain output entry read empty idle answer prog installed test s hn old (old i)
    change (flip Option.bind (step prog))^[((old i).length+1)]
      (some (cfg idle (some (entry s)) (update old i (old i)))) =
      some (cfg idle (some (entry later)) next) at d
    rw [update_eq_self] at d
    have h := ih later (Finset.erase_ssubset hi) next
    have sum_eq : (∑ j ∈ later, ((next j).length+1)) = ∑ j ∈ later, ((old j).length+1) := by
      apply Finset.sum_congr rfl
      intro j hj
      have ne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [next,ne]
    have c : cleared later next = cleared s old := by
      funext j
      by_cases eq : j = i
      · subst j; simp [cleared,later,next,hi]
      · simp [cleared,later,next,eq]
    rw [c,sum_eq] at h
    have total := Finset.sum_erase_add s (fun j => (old j).length+1) hi
    change _ + _ = _ at total
    rw [← total,← Nat.add_assoc,Function.iterate_add_apply,d,h]
  · have hz : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    subst s
    simp only [Finset.sum_empty,Nat.add_zero,Function.iterate_one]
    change some (stepAux (prog (entry ∅)) _ _) = _
    rw [installed]
    have ec : cleared ∅ old = old := by funext j; simp [cleared]
    simp [code,stepAux,cfg,ec]

omit installed test in
/-- Bound the final sweep uniformly without inspecting the individual working
counters of the decision procedure. -/
theorem time_bound (tm : Turing.FinTM2) [Fintype tm.K] (xs : List (tm.Γ tm.k₀)) (t : ℕ) (d : tm.Cfg)
    (exec : (flip Option.bind tm.step)^[t] (some (Turing.initList tm xs)) = some d) :
    1 + ∑ i : tm.K, ((d.stk i).length+1) ≤
      1 + Fintype.card tm.K * (xs.length + t*MachineGrowth.stepBound tm + 1) := by
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _i : tm.K, (xs.length + t*MachineGrowth.stepBound tm + 1) := by
      apply Finset.sum_le_sum
      intro i _
      have h := MachineGrowth.iterate_stack_length tm t _ d i exec
      have init : ((Turing.initList tm xs).stk i).length ≤ xs.length := by
        by_cases hi : i = tm.k₀
        · subst i; simp [Turing.initList]
        · simp [Turing.initList,hi]
      omega
    _ = _ := by simp

end GraphIsoResearch.TriangleCleanup


/- bundled TriangleDecisionClock -/


namespace GraphIsoResearch.TriangleDecisionClock

open Turing Polynomial

/-- Convert a decision available in finite control into a clean encoded Boolean
output when the continuation sweeps the working stacks and writes the answer. -/
noncomputable def package {X : Type} (enc : X → List Bool) (accept : X → Bool)
    (tm : FinTM2) [Fintype tm.K] (eIn : tm.Γ tm.k₀ ≃ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool)
    (p : Polynomial ℕ)
    (core : ∀ x, ∃ t : ℕ, ∃ d : tm.Cfg,
      t ≤ p.eval (enc x).length ∧
      (flip Option.bind tm.step)^[t] (some (initList tm ((enc x).map eIn.symm))) = some d ∧
      (flip Option.bind tm.step)^[1 + ∑ i : tm.K, ((d.stk i).length+1)] (some d) =
        some (haltList tm [eOut.symm (accept x)])) :
    TM2ComputableInPolyTime enc Computability.encodeBool accept where
  tm := tm
  inputAlphabet := eIn
  outputAlphabet := eOut
  time := 1 + C (Fintype.card tm.K) * (Polynomial.X + p * C (MachineGrowth.stepBound tm) + 1) + p
  outputsFun x := by
    let t := (core x).choose
    let d := (core x).choose_spec.choose
    obtain ⟨ht,run,finish⟩ := (core x).choose_spec.choose_spec
    change t ≤ _ at ht
    change (flip Option.bind tm.step)^[t] (some (initList tm ((enc x).map eIn.symm))) = some d at run
    let sweep := 1 + ∑ i : tm.K, ((d.stk i).length+1)
    refine ⟨⟨sweep+t,?_⟩,?_⟩
    · change (flip Option.bind tm.step)^[sweep+t] (some (initList tm ((enc x).map eIn.symm))) =
        some (haltList tm [eOut.symm (accept x)])
      rw [Function.iterate_add_apply,run]
      exact finish
    · have bound := TriangleCleanup.time_bound tm _ t d run
      simp only [List.length_map] at bound
      have hs : sweep ≤ 1 + Fintype.card tm.K *
          ((enc x).length + (p.eval (enc x).length)*MachineGrowth.stepBound tm + 1) := by
        refine bound.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _)
        exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _) _
      simpa only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,Polynomial.eval_C,
        Polynomial.eval_X] using Nat.add_le_add hs ht

end GraphIsoResearch.TriangleDecisionClock


/- bundled TriangleInputPort -/

namespace GraphIsoResearch.TriangleInputPort

open Turing.TM2 Function

variable {I L R : Type} [DecidableEq I]
variable (input size : I) (loop next : L) (read : Option Bool → R) (bit : R → Bool) (idle : R)

def code : Stmt (fun _ : I => Bool) L R :=
  .pop input (fun _ x => read x)
    (.branch bit
      (.push size (fun _ => true) (.load (fun _ => idle) (.goto (fun _ => loop))))
      (.load (fun _ => idle) (.goto (fun _ => next))))

def state (l : L) (s : I → List Bool) : Cfg (fun _ : I => Bool) L R := ⟨some l,idle,s⟩

def bank (base : I → List Bool) (bits : List Bool) (n : ℕ) : I → List Bool :=
  update (update base input bits) size (List.replicate n true)

variable (p : L → Stmt (fun _ : I => Bool) L R)
variable (install : p loop = code input size loop next read bit idle)
variable (separate : input ≠ size) (valid : ∀ b, bit (read (some b)) = b)
include install separate valid

theorem run (base : I → List Bool) (bits : List Bool) (n k : ℕ) :
    (flip Option.bind (step p))^[n+1]
      (some (state idle loop (bank input size base (List.replicate n true ++ false::bits) k))) =
    some (state idle next (bank input size base bits (n+k))) := by
  induction n generalizing k with
  | zero =>
    change some (stepAux (p loop) _ _) = _
    rw [install]
    simp [code, stepAux, bank, state, update_of_ne separate, valid, ← update_comm separate, update_idem]
  | succ n ih =>
    rw [Nat.succ_add, Function.iterate_succ_apply]
    have one : step p (state idle loop (bank input size base
        (List.replicate (n+1) true ++ false::bits) k)) =
        some (state idle loop (bank input size base (List.replicate n true ++ false::bits) (k+1))) := by
      change some (stepAux (p loop) _ _) = _
      rw [install]
      simp [code, stepAux, bank, state, List.replicate_succ, update_of_ne separate, valid,
        ← update_comm separate, update_idem]
    change (flip Option.bind (step p))^[n+1] (step p (state idle loop (bank input size base
      (List.replicate (n+1) true ++ false::bits) k))) = _
    rw [one,ih]
    rw [Nat.succ_add, Nat.add_succ]

end GraphIsoResearch.TriangleInputPort


/- bundled TriangleController -/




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


/- bundled TriangleClassifierMachine -/


namespace GraphIsoResearch.TriangleClassifierMachine

open Turing TriangleCounterProgram TriangleCounterSimulation TriangleController
open scoped Classical

private abbrev LocalLabels := Labels program

private noncomputable def body : Body LocalLabels :=
  compile (TriangleCounterBackend.backend []) program internal finish

private def first : Label LocalLabels := entry program internal finish

private noncomputable def matrixClassifier :
    TM2ComputableInPolyTime TriangleInput.encoding
      Computability.encodeBool TriangleClassification.classify :=
  TriangleController.compute body first (by
      intro bits s
      let p := control body first
      apply simulate (TriangleCounterBackend.backend bits) bits p
        (TriangleCounterBackend.sound bits p) program program_valid internal finish _ s
      intro l
      change compile (TriangleCounterBackend.backend []) program internal finish l =
        compile (TriangleCounterBackend.backend bits) program internal finish l
      exact TriangleCounterBackend.compile_eq _ _ _ _ _ _)

open OMA.S_wpc_graph_isomorphism_in_p

/-- Classify each component and dispatch two arbitrary polynomial-time branch
tests, with a clean Boolean rejection on mixed triangle status. -/
theorem decides :
    ∃ q : FiniteGraph → Bool,
      Nonempty (TM2ComputableInPolyTime encodeGraph encodeBool q) ∧
      (∀ g, q g = true ↔ g.graph.CliqueFree 3) ∧
      ∀ a b : FiniteGraph × FiniteGraph → Bool,
        Nonempty (TM2ComputableInPolyTime encodeGraphPair encodeBool a) →
        Nonempty (TM2ComputableInPolyTime encodeGraphPair encodeBool b) →
        Nonempty (TM2ComputableInPolyTime encodeGraphPair encodeBool
          (fun p => if q p.1 then (if q p.2 then a p else false)
                    else (if q p.2 then false else b p))) :=
  TriangleClassification.dispatch_of_scan matrixClassifier

end GraphIsoResearch.TriangleClassifierMachine


theorem OMA.solution : OMA.R_wpc_graph_isomorphism_in_p_R1_H2_R1.H3 :=
  GraphIsoResearch.TriangleClassifierMachine.decides

