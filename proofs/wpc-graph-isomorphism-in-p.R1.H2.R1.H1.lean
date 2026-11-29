import OMAReductions.R_wpc_graph_isomorphism_in_p_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.FiveWheelLike
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.Set.Finite.List
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Option
import Mathlib.Tactic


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


/- bundled MachineFramedEquality -/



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


/- bundled MachineOrderGuard -/




namespace GraphIsoResearch.MachineOrderGuard

open Turing Turing.TM2 Polynomial
open OMA.S_wpc_graph_isomorphism_in_p
open GraphIsoResearch.MachinePairDriver (pairEncoding)

def orderWord (n : ℕ) : List Bool := (Computability.encodeNat n).reverse

theorem orderWord_injective : Function.Injective orderWord := by
  intro n m h
  have b := congrArg (fun bits => Computability.decodeNat bits.reverse) h
  simpa [orderWord, Computability.decode_encodeNat] using b

private def scan : Stmt (fun _ : Bool => Bool) Bool (Option Bool) :=
  .pop false (fun _ bit => bit)
    (.branch (fun r => r.getD false)
      (.pop false (fun _ bit => bit)
        (.push true (fun r => r.getD false)
          (.load (fun _ => none) (.goto (fun _ => false)))))
      (.load (fun _ => none) (.goto (fun _ => true))))

private def drain : Stmt (fun _ : Bool => Bool) Bool (Option Bool) :=
  .pop false (fun _ bit => bit)
    (.branch Option.isNone .halt
      (.load (fun _ => none) (.goto (fun _ => true))))

/-- Read and reverse the framed order field, then discard the adjacency bits. -/
def singleMachine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := fun _ => Bool
  Λ := Bool
  main := false
  σ := Option Bool
  initialState := none
  m := fun phase => if phase then drain else scan

private def cfg (phase : Bool) (input output : List Bool) : singleMachine.Cfg where
  l := some phase
  var := none
  stk | false => input | true => output

private theorem cfg_ext {x y : singleMachine.Cfg} (hl : x.l = y.l)
    (hr : x.var = y.var) (hs : x.stk = y.stk) : x = y := by
  cases x; cases y; congr

private theorem init_cfg (input : List Bool) : initList singleMachine input = cfg false input [] :=
  cfg_ext rfl rfl (funext fun k => by cases k <;> rfl)

private theorem step_scan_bit (b : Bool) (rest acc : List Bool) :
    singleMachine.step (cfg false (true :: b :: rest) acc) =
      some (cfg false rest (b :: acc)) :=
  congrArg some (cfg_ext rfl rfl (funext fun k => by cases k <;> rfl))

private theorem step_scan_end (rest acc : List Bool) :
    singleMachine.step (cfg false (false :: rest) acc) =
      some (cfg true rest acc) :=
  congrArg some (cfg_ext rfl rfl (funext fun k => by cases k <;> rfl))

private theorem step_drain_bit (b : Bool) (rest acc : List Bool) :
    singleMachine.step (cfg true (b :: rest) acc) = some (cfg true rest acc) :=
  congrArg some (cfg_ext rfl rfl (funext fun k => by cases k <;> rfl))

private theorem step_drain_end (acc : List Bool) :
    singleMachine.step (cfg true [] acc) = some (haltList singleMachine acc) :=
  congrArg some (cfg_ext rfl rfl (funext fun k => by cases k <;> rfl))

private theorem run_drain (rest acc : List Bool) :
    (flip Option.bind singleMachine.step)^[rest.length + 1] (some (cfg true rest acc)) =
      some (haltList singleMachine acc) := by
  induction rest with
  | nil => exact step_drain_end acc
  | cons b rest ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change (flip Option.bind singleMachine.step)^[rest.length + 1]
      (singleMachine.step (cfg true (b :: rest) acc)) = _
    rw [step_drain_bit, ih]

private theorem run_scan (header rest acc : List Bool) :
    (flip Option.bind singleMachine.step)^[(rest.length + 1) + (header.length + 1)]
      (some (cfg false (delimit header ++ rest) acc)) =
      some (haltList singleMachine (header.reverse ++ acc)) := by
  induction header generalizing acc with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_succ_apply]
    change (flip Option.bind singleMachine.step)^[rest.length + 1]
      (singleMachine.step (cfg false (false :: rest) acc)) =
      some (haltList singleMachine acc)
    rw [step_scan_end, run_drain]
  | cons b header ih =>
    rw [List.length_cons, Nat.add_succ, Nat.add_succ, Function.iterate_succ_apply]
    change (flip Option.bind singleMachine.step)^[(rest.length + 1) + (header.length + 1)]
      (singleMachine.step (cfg false (true :: b :: (delimit header ++ rest)) acc)) = _
    rw [step_scan_bit, ih, List.reverse_cons, List.append_assoc, List.singleton_append]

/-- Single graph projection takes one step per header symbol, one per discarded
matrix bit, and two transitions at the boundaries. -/
noncomputable def singleOutputs (g : FiniteGraph) :
    TM2OutputsInTime singleMachine (encodeGraph g) (some (orderWord g.n))
      ((encodeGraph g).length + 1) where
  steps := ((adjBits g).length + 1) + ((Computability.encodeNat g.n).length + 1)
  evals_in_steps := by
    rw [init_cfg]
    change (flip Option.bind singleMachine.step)^[((adjBits g).length + 1) +
      ((Computability.encodeNat g.n).length + 1)]
      (some (cfg false (encodeGraph g) [])) = some (haltList singleMachine (orderWord g.n))
    simpa only [orderWord, encodeGraph, List.append_nil] using
      run_scan (Computability.encodeNat g.n) (adjBits g) []
  steps_le_m := by
    simp only [encodeGraph, List.length_append, delimit_length]
    omega

noncomputable def single : TM2ComputableInPolyTime encodeGraph orderWord (fun g : FiniteGraph => g.n) where
  tm := singleMachine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := X + C 1
  outputsFun g := by
    change TM2OutputsInTime singleMachine ((encodeGraph g).map id)
      (some ((orderWord g.n).map id)) ((X + C 1 : Polynomial ℕ).eval (encodeGraph g).length)
    rw (config := { transparency := .default }) [List.map_id, List.map_id]
    simpa only [eval_add, eval_X, eval_C] using singleOutputs g

noncomputable def projectOrders :
    TM2ComputableInPolyTime encodeGraphPair (pairEncoding orderWord)
      (fun p => (p.1.n, p.2.n)) :=
  MachinePairDriver.computePairs single

def equalOrder (p : FiniteGraph × FiniteGraph) : Bool := decide (p.1.n = p.2.n)

/-- A comparator for the framed words becomes a comparator for graph orders. -/
noncomputable def composeOrderEquality
    (compare : TM2ComputableInPolyTime
      (pairEncoding (id : List Bool → List Bool)) id
      (fun p : List Bool × List Bool => [decide (p.1 = p.2)])) :
    TM2ComputableInPolyTime encodeGraphPair Computability.encodeBool equalOrder := by
  let projected : TM2ComputableInPolyTime (pairEncoding orderWord) Computability.encodeBool
      (fun p : ℕ × ℕ => decide (p.1 = p.2)) := {
    compare with
    outputsFun := fun p => by
      have h := compare.outputsFun (orderWord p.1, orderWord p.2)
      have eq : decide (orderWord p.1 = orderWord p.2) = decide (p.1 = p.2) :=
        decide_eq_decide.mpr orderWord_injective.eq_iff
      simpa only [pairEncoding, Computability.encodeBool, List.pure_def, eq, id_eq] using h
  }
  exact MachineComposition.compose projectOrders projected

/-- Deterministic polynomial-time equality of the two official order headers. -/
noncomputable def compute :
    TM2ComputableInPolyTime encodeGraphPair Computability.encodeBool equalOrder :=
  composeOrderEquality MachineFramedEquality.compute

end GraphIsoResearch.MachineOrderGuard


/- bundled BipartiteMatching -/

/-! A bipartite graph with a unique missing cross-neighbor at each vertex is a crown. -/

namespace GraphIsomorphismResearch.BipartiteMatching

variable {L R : Type*}

def crown (L : Type*) : SimpleGraph (L ⊕ L) where
  Adj u v := match u, v with
    | .inl x, .inr y => x ≠ y
    | .inr x, .inl y => y ≠ x
    | _, _ => False
  symm := by constructor; intro u v; cases u <;> cases v <;> exact id
  loopless := by constructor; intro u; cases u <;> exact id

variable (G : SimpleGraph (L ⊕ R))
variable (left : ∀ l : L, ∃! r : R, ¬ G.Adj (.inl l) (.inr r))
variable (right : ∀ r : R, ∃! l : L, ¬ G.Adj (.inl l) (.inr r))

noncomputable def matching : L ≃ R where
  toFun l := (left l).choose
  invFun r := (right r).choose
  left_inv l := ((right ((left l).choose)).choose_spec.2 l (left l).choose_spec.1).symm
  right_inv r := ((left ((right r).choose)).choose_spec.2 r (right r).choose_spec.1).symm

theorem matching_eq_iff (l : L) (r : R) :
    matching G left right l = r ↔ ¬ G.Adj (.inl l) (.inr r) := by
  constructor
  · rintro rfl
    exact (left l).choose_spec.1
  · intro h
    exact ((left l).choose_spec.2 r h).symm

noncomputable def crownIso
    (noLeft : ∀ x y : L, ¬ G.Adj (.inl x) (.inl y))
    (noRight : ∀ x y : R, ¬ G.Adj (.inr x) (.inr y)) :
    crown L ≃g G where
  toEquiv := Equiv.sumCongr (Equiv.refl L) (matching G left right)
  map_rel_iff' := by
    intro u v
    cases u with
    | inl x =>
      cases v with
      | inl y => exact iff_false_intro (noLeft x y)
      | inr y =>
        change G.Adj (.inl x) (.inr (matching G left right y)) ↔ x ≠ y
        classical
        rw [← not_iff_not, ← matching_eq_iff G left right]
        simp
    | inr x =>
      cases v with
      | inl y =>
        change G.Adj (.inr (matching G left right x)) (.inl y) ↔ y ≠ x
        rw [G.adj_comm]
        classical
        rw [← not_iff_not, ← matching_eq_iff G left right]
        simp
      | inr y => exact iff_false_intro (noRight _ _)

end GraphIsomorphismResearch.BipartiteMatching


/- bundled BipartiteBalance -/


namespace GraphIsoResearch.BipartiteBalance

/-- A finite biregular relation of the same positive degree has equally
many vertices on its two sides. -/
theorem equal_sides {L R : Type*} [Fintype L] [Fintype R]
    (E : L → R → Prop) [DecidableRel E] (d : ℕ) (hd : 0 < d)
    (left : ∀ x, (Finset.univ.filter (E x)).card = d)
    (right : ∀ y, (Finset.univ.filter (fun x => E x y)).card = d) :
    Fintype.card L = Fintype.card R := by
  classical
  have count : Fintype.card L * d = Fintype.card R * d := by
    calc
      _ = ∑ x : L, (Finset.univ.filter (E x)).card := by simp [left]
      _ = ∑ x : L, ∑ y : R, if E x y then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro x hx
        simp
      _ = ∑ y : R, ∑ x : L, if E x y then 1 else 0 := Finset.sum_comm
      _ = ∑ y : R, (Finset.univ.filter (fun x => E x y)).card := by
        apply Finset.sum_congr rfl
        intro y hy
        simp
      _ = _ := by simp [right]
  exact Nat.eq_of_mul_eq_mul_right hd count

/-- The half-order degree condition then forces both sides to have d+1 vertices. -/
theorem side_size {L R : Type*} [Fintype L] [Fintype R]
    (E : L → R → Prop) [DecidableRel E] (d : ℕ) (hd : 0 < d)
    (left : ∀ x, (Finset.univ.filter (E x)).card = d)
    (right : ∀ y, (Finset.univ.filter (fun x => E x y)).card = d)
    (half : 2 * (d + 1) = Fintype.card L + Fintype.card R) :
    Fintype.card L = d + 1 ∧ Fintype.card R = d + 1 := by
  have eq := equal_sides E d hd left right
  omega

section SumGraph
variable {L R : Type*} [Fintype L] [Fintype R]
variable (G : SimpleGraph (L ⊕ R)) [DecidableRel G.Adj]
variable (noLeft : ∀ x y : L, ¬ G.Adj (.inl x) (.inl y))
variable (noRight : ∀ x y : R, ¬ G.Adj (.inr x) (.inr y))

include noLeft in
theorem left_degree (x : L) :
    (Finset.univ.filter (fun y : R => G.Adj (.inl x) (.inr y))).card = G.degree (.inl x) := by
  classical
  rw [← G.card_neighborFinset_eq_degree]
  apply Finset.card_bij (fun y _ => Sum.inr y)
  · intro y hy
    simpa using hy
  · intro a ha b hb hab
    exact Sum.inr.inj hab
  · intro z hz
    cases z with
    | inl a =>
      have h : G.Adj (.inl x) (.inl a) := by simpa using hz
      exact (noLeft x a h).elim
    | inr b =>
      refine ⟨b, ?_, rfl⟩
      simpa using hz

include noRight in
theorem right_degree (y : R) :
    (Finset.univ.filter (fun x : L => G.Adj (.inl x) (.inr y))).card = G.degree (.inr y) := by
  classical
  rw [← G.card_neighborFinset_eq_degree]
  apply Finset.card_bij (fun x _ => Sum.inl x)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simpa [SimpleGraph.adj_comm] using hx
  · intro a ha b hb hab
    exact Sum.inl.inj hab
  · intro z hz
    cases z with
    | inl a =>
      refine ⟨a, ?_, rfl⟩
      simpa [SimpleGraph.adj_comm] using hz
    | inr b =>
      have h : G.Adj (.inr y) (.inr b) := by simpa using hz
      exact (noRight y b h).elim

include noLeft noRight in
/-- A positive-degree regular half-order bipartite graph has equally sized
sides, each of size one more than the degree. -/
theorem sum_side_size (l : L) (positive : 0 < G.degree (.inl l))
    (regular : ∀ x, 2 * (G.degree x + 1) = Fintype.card (L ⊕ R)) :
    Fintype.card L = G.degree (.inl l) + 1 ∧ Fintype.card R = G.degree (.inl l) + 1 := by
  let d := G.degree (.inl l)
  have deg (x : L ⊕ R) : G.degree x = d := by
    have h := regular x
    have h' := regular (.inl l)
    dsimp [d]
    omega
  apply side_size (fun x y => G.Adj (.inl x) (.inr y)) d positive
  · intro x
    rw [left_degree G noLeft, deg]
  · intro y
    rw [right_degree G noRight, deg]
  · simpa [Fintype.card_sum] using regular (.inl l)

include noLeft noRight in
/-- Each vertex misses exactly one vertex in the opposite part. -/
theorem unique_nonneighbors (l : L) (positive : 0 < G.degree (.inl l))
    (regular : ∀ x, 2 * (G.degree x + 1) = Fintype.card (L ⊕ R)) :
    (∀ x : L, ∃! y : R, ¬ G.Adj (.inl x) (.inr y)) ∧
    (∀ y : R, ∃! x : L, ¬ G.Adj (.inl x) (.inr y)) := by
  classical
  obtain ⟨hl, hr⟩ := sum_side_size G noLeft noRight l positive regular
  have deg (x : L ⊕ R) : G.degree x = G.degree (.inl l) := by
    have h := regular x
    have h' := regular (.inl l)
    omega
  constructor
  · intro x
    let s : Finset R := Finset.univ.filter (fun y => ¬ G.Adj (.inl x) (.inr y))
    have hs : s.card = 1 := by
      dsimp [s]
      have c := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun y : R => G.Adj (.inl x) (.inr y))
      rw [left_degree G noLeft, deg, Finset.card_univ, hr] at c
      omega
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hs
    refine ⟨y, ?_, ?_⟩
    · have : y ∈ s := by rw [hy]; simp
      simpa [s] using this
    · intro z hz
      have : z ∈ s := by simpa [s] using hz
      rw [hy, Finset.mem_singleton] at this
      exact this
  · intro y
    let s : Finset L := Finset.univ.filter (fun x => ¬ G.Adj (.inl x) (.inr y))
    have hs : s.card = 1 := by
      dsimp [s]
      have c := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun x : L => G.Adj (.inl x) (.inr y))
      rw [right_degree G noRight, deg, Finset.card_univ, hl] at c
      omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hs
    refine ⟨x, ?_, ?_⟩
    · have : x ∈ s := by rw [hx]; simp
      simpa [s] using this
    · intro z hz
      have : z ∈ s := by simpa [s] using hz
      rw [hx, Finset.mem_singleton] at this
      exact this

end SumGraph
end GraphIsoResearch.BipartiteBalance


/- bundled BipartiteCrown -/





namespace GraphIsoResearch.BipartiteCrown

open GraphIsomorphismResearch.BipartiteMatching

def relabel {L R : Type*} (e : L ≃ R) : crown L ≃g crown R where
  toEquiv := Equiv.sumCongr e e
  map_rel_iff' := by
    intro x y
    cases x <;> cases y <;> simp [crown, e.injective.eq_iff]

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

open scoped Classical in
theorem split (conn : G.Connected) (half : ∀ x, 2 * (G.degree x + 1) = Fintype.card V)
    (bip : G.IsBipartite) :
    Nonempty (crown (Fin (Fintype.card V / 2)) ≃g G) := by
  classical
  obtain ⟨c⟩ := bip
  let L := {x : V // c x = 0}
  let R := {x : V // ¬ c x = 0}
  let e : L ⊕ R ≃ V := Equiv.sumCompl (fun x => c x = 0)
  let B := SimpleGraph.comap e G
  let f : B ≃g G := SimpleGraph.Iso.comap e G
  have noL (x y : L) : ¬ B.Adj (.inl x) (.inl y) := fun h =>
    c.valid (show G.Adj x.val y.val from h) (x.property.trans y.property.symm)
  have noR (x y : R) : ¬ B.Adj (.inr x) (.inr y) := by
    intro h
    apply c.valid (show G.Adj x.val y.val from h)
    have hx := x.property
    have hy := y.property
    omega
  have equalDegree (x) : B.degree x = G.degree (f x) := by
    rw [← B.card_neighborSet_eq_degree, ← G.card_neighborSet_eq_degree]
    exact Fintype.card_congr (f.toEquiv.subtypeEquiv (fun y => f.map_rel_iff.symm))
  have reg (x) : 2 * (B.degree x + 1) = Fintype.card (L ⊕ R) := by
    rw [equalDegree, half, Fintype.card_congr e]
  obtain ⟨x⟩ := conn.nonempty
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by have := half x; omega)
  have pos (y) : 0 < B.degree y := by
    rw [equalDegree, G.degree_pos]
    obtain ⟨z,h⟩ := conn.preconnected.exists_adj_of_nontrivial (f y)
    exact fun isolated => isolated z h
  have hasLeft : Nonempty L := by
    cases e.symm x with
    | inl l => exact ⟨l⟩
    | inr r =>
      have cb := f.connected_iff.mpr conn
      have : Nontrivial (L ⊕ R) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_congr e]; have := half x; omega)
      obtain ⟨z, hz⟩ := cb.preconnected.exists_adj_of_nontrivial (.inr r)
      cases z with
      | inl l => exact ⟨l⟩
      | inr s => exact (noR r s hz).elim
  obtain ⟨l⟩ := hasLeft
  obtain ⟨left,right⟩ := BipartiteBalance.unique_nonneighbors B noL noR l (pos (.inl l)) reg
  let iso := (crownIso B left right noL noR).trans f
  have card := Fintype.card_congr iso.toEquiv
  simp only [Fintype.card_sum] at card
  let labels : Fin (Fintype.card V / 2) ≃ L := Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin]; omega)
  exact ⟨(relabel labels).trans iso⟩

open scoped Classical in
theorem iso_iff_order {W : Type*} [Fintype W] (H : SimpleGraph W)
    (cg : G.Connected) (ch : H.Connected)
    (dg : ∀ x, 2 * (G.degree x + 1) = Fintype.card V)
    (dh : ∀ y, 2 * (H.degree y + 1) = Fintype.card W)
    (bg : G.IsBipartite) (bh : H.IsBipartite) :
    Nonempty (G ≃g H) ↔ Fintype.card V = Fintype.card W := by
  constructor
  · exact fun ⟨e⟩ => e.card_eq
  · intro size
    obtain ⟨g⟩ := split G cg dg bg
    obtain ⟨h⟩ := split H ch dh bh
    exact ⟨(g.symm.trans (relabel (finCongr (by rw [size])))).trans h⟩

end GraphIsoResearch.BipartiteCrown


/- bundled TriangleFreeCrown -/



namespace GraphIsoResearch.TriangleFreeCrown

/-- Every triangle-free half-order regular graph of order greater than ten is
bipartite, by the Andrásfai–Erdős–Sós theorem. Connectedness is unnecessary. -/
theorem bipartite_of_large {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (triangleFree : G.CliqueFree 3)
    (regular : ∀ v, 2 * (G.degree v + 1) = Fintype.card V)
    (large : 10 < Fintype.card V) : G.IsBipartite := by
  classical
  let : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  have hr := regular v
  rw [← hv] at hr
  have hd : (3 * 2 - 4) * Fintype.card V / (3 * 2 - 1) < G.minDegree := by omega
  exact G.colorable_of_cliqueFree_lt_minDegree (r := 2) triangleFree hd

/-- A nonbipartite triangle-free graph satisfying the H2 degree equation has
at most ten vertices. -/
theorem nonbipartite_order_le_ten {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (triangleFree : G.CliqueFree 3)
    (regular : ∀ v, 2 * (G.degree v + 1) = Fintype.card V)
    (nonbipartite : ¬ G.IsBipartite) : Fintype.card V ≤ 10 := by
  by_contra h
  exact nonbipartite (bipartite_of_large G triangleFree regular (by omega))

end GraphIsoResearch.TriangleFreeCrown


/- bundled CrownPromiseMachine -/




namespace GraphIsoResearch.CrownPromiseMachine

open OMA.S_wpc_graph_isomorphism_in_p

theorem equalOrder_bipartite (g h : FiniteGraph)
    (cg : g.graph.Connected) (ch : h.graph.Connected)
    (dg : ∀ u, 2 * (Nat.card (g.graph.neighborSet u) + 1) = g.n)
    (dh : ∀ v, 2 * (Nat.card (h.graph.neighborSet v) + 1) = h.n) (bg : g.graph.IsBipartite) (bh : h.graph.IsBipartite) :
    MachineOrderGuard.equalOrder (g,h) = isIsomorphic (g,h) := by
  classical
  have iso := BipartiteCrown.iso_iff_order g.graph h.graph cg ch
    (fun u => by
      have d := dg u
      rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree] at d
      simpa using d)
    (fun v => by
      have d := dh v
      rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree] at d
      simpa using d) bg bh
  simp [MachineOrderGuard.equalOrder, isIsomorphic, iso]

theorem equalOrder_large (g h : FiniteGraph)
    (cg : g.graph.Connected) (ch : h.graph.Connected)
    (dg : ∀ u, 2 * (Nat.card (g.graph.neighborSet u) + 1) = g.n)
    (dh : ∀ v, 2 * (Nat.card (h.graph.neighborSet v) + 1) = h.n)
    (lg : 10 < g.n) (lh : 10 < h.n) (fg : g.graph.CliqueFree 3) (fh : h.graph.CliqueFree 3) :
    MachineOrderGuard.equalOrder (g,h) = isIsomorphic (g,h) := by
  classical
  have classify (g : FiniteGraph) (d : ∀ u, 2 * (Nat.card (g.graph.neighborSet u)+1) = g.n)
      (large : 10 < g.n) (free : g.graph.CliqueFree 3) : g.graph.IsBipartite := by
    apply TriangleFreeCrown.bipartite_of_large g.graph free
    · intro u
      have h := d u
      rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree] at h
      simpa using h
    · simpa using large
  exact equalOrder_bipartite g h cg ch dg dh (classify g dg lg fg) (classify h dh lh fh)

/-- A polynomial-time machine on the official encoding suffices for the entire
promise in which both half-regular connected input graphs are bipartite. -/
theorem bipartite :
    ∃ a : FiniteGraph × FiniteGraph → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime encodeGraphPair encodeBool a) ∧
      ∀ g h : FiniteGraph, g.graph.Connected → h.graph.Connected →
        (∀ u, 2 * (Nat.card (g.graph.neighborSet u) + 1) = g.n) →
        (∀ v, 2 * (Nat.card (h.graph.neighborSet v) + 1) = h.n) →
        g.graph.IsBipartite → h.graph.IsBipartite → a (g,h) = isIsomorphic (g,h) :=
  ⟨MachineOrderGuard.equalOrder, ⟨MachineOrderGuard.compute⟩, equalOrder_bipartite⟩

theorem triangle_free_large :
    ∃ a : FiniteGraph × FiniteGraph → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime encodeGraphPair encodeBool a) ∧
      ∀ g h : FiniteGraph, g.graph.Connected → h.graph.Connected →
        (∀ u, 2 * (Nat.card (g.graph.neighborSet u) + 1) = g.n) →
        (∀ v, 2 * (Nat.card (h.graph.neighborSet v) + 1) = h.n) →
        10 < g.n → 10 < h.n → g.graph.CliqueFree 3 → h.graph.CliqueFree 3 →
        a (g,h) = isIsomorphic (g,h) :=
  ⟨MachineOrderGuard.equalOrder, ⟨MachineOrderGuard.compute⟩, equalOrder_large⟩

end GraphIsoResearch.CrownPromiseMachine


/- bundled SmallPairExceptions -/



namespace GraphIsoResearch.SmallPairExceptions

open OMA.S_wpc_graph_isomorphism_in_p

def bad : Set (List Bool) :=
  {word | ∃ p : FiniteGraph × FiniteGraph,
    encodeGraphPair p = word ∧ p.1.n ≤ 10 ∧ p.2.n ≤ 10 ∧ isIsomorphic p = false}

private def headerBound := (Finset.range 11).sup (fun i => (Computability.encodeNat i).length)

theorem finite_bad : bad.Finite := by
  apply (List.finite_length_le Bool (304 + 6*headerBound)).subset
  rintro word ⟨p,rfl,hg,hh,_⟩
  change (encodeGraphPair p).length ≤ _
  rw [encodeGraphPair_length]
  have header (i : ℕ) (hi : i ≤ 10) : (Computability.encodeNat i).length ≤ headerBound :=
    Finset.le_sup (f := fun j => (Computability.encodeNat j).length)
      (Finset.mem_range.mpr (by omega : i < 11))
  have g := header p.1.n hg
  have h := header p.2.n hh
  have g2 := Nat.pow_le_pow_left hg 2
  have h2 := Nat.pow_le_pow_left hh 2
  omega

noncomputable def exceptions : Finset (List Bool) := finite_bad.toFinset

theorem mem_iff (p : FiniteGraph × FiniteGraph) :
    encodeGraphPair p ∈ exceptions ↔ p.1.n ≤ 10 ∧ p.2.n ≤ 10 ∧ isIsomorphic p = false := by
  rw [exceptions, Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨q,eq,rest⟩
    exact encodeGraphPair_injective eq ▸ rest
  · exact fun h => ⟨p,rfl,h⟩

noncomputable def corrected (p : FiniteGraph × FiniteGraph) : Bool := by
  classical
  exact MachineOrderGuard.equalOrder p && decide (encodeGraphPair p ∉ exceptions)

theorem correct (g h : FiniteGraph) (cg : g.graph.Connected) (ch : h.graph.Connected)
    (dg : ∀ u, 2 * (Nat.card (g.graph.neighborSet u) + 1) = g.n)
    (dh : ∀ v, 2 * (Nat.card (h.graph.neighborSet v) + 1) = h.n)
    (fg : g.graph.CliqueFree 3) (fh : h.graph.CliqueFree 3) :
    corrected (g,h) = isIsomorphic (g,h) := by
  classical
  by_cases size : g.n = h.n
  · by_cases small : g.n ≤ 10
    · have small' : h.n ≤ 10 := size ▸ small
      cases correct : isIsomorphic (g,h) <;>
        simp [corrected, MachineOrderGuard.equalOrder, mem_iff, small', size, correct]
    · have large : 10 < g.n := by omega
      have eq := CrownPromiseMachine.equalOrder_large g h cg ch dg dh large (size ▸ large) fg fh
      simpa [corrected, mem_iff, small] using eq
  · have noIso : ¬ Nonempty (g.graph ≃g h.graph) := fun ⟨e⟩ =>
      size (by simpa using e.card_eq)
    simp [corrected,MachineOrderGuard.equalOrder,size,isIsomorphic,noIso]

end GraphIsoResearch.SmallPairExceptions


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


/- bundled TriangleFreeMachine -/


namespace GraphIsoResearch.TriangleFreeMachine

open Turing OMA.S_wpc_graph_isomorphism_in_p SmallPairExceptions

private noncomputable def onEncoding {X : Type} (enc : X → List Bool) {accept : List Bool → Bool}
    (machine : TM2ComputableInPolyTime (id : List Bool → List Bool) encodeBool accept) :
    TM2ComputableInPolyTime enc encodeBool (fun x => accept (enc x)) where
  tm := machine.tm
  time := machine.time
  inputAlphabet := machine.inputAlphabet
  outputAlphabet := machine.outputAlphabet
  outputsFun x := machine.outputsFun (enc x)

private noncomputable def of_finite_check
    (mem : TM2ComputableInPolyTime (id : List Bool → List Bool) encodeBool
      (fun word => decide (word ∈ exceptions.toList))) :
    TM2ComputableInPolyTime encodeGraphPair encodeBool corrected := by
  classical
  let guard := MachineFiniteExceptions.complement (onEncoding encodeGraphPair mem)
  have combined := MachineBoolCopy.computeAnd MachineOrderGuard.compute guard
  have eq : (fun p => MachineOrderGuard.equalOrder p &&
      !decide (encodeGraphPair p ∈ exceptions.toList)) = corrected := by
    funext p
    by_cases h : encodeGraphPair p ∈ exceptions <;> simp [corrected,h]
  exact eq ▸ combined

/-- The finite exception set and its machine are fixed independently of the input. -/
noncomputable def compute :
    TM2ComputableInPolyTime encodeGraphPair encodeBool corrected :=
  of_finite_check (MachineFiniteExceptions.computeFinite exceptions.toList)

/-- Exact polynomial-time decision on the official pair encoding whenever both
input graphs satisfy the triangle-free subpromise, at every vertex count. -/
theorem decides :
    ∃ a : FiniteGraph × FiniteGraph → Bool,
      Nonempty (TM2ComputableInPolyTime encodeGraphPair encodeBool a) ∧
      ∀ g h : FiniteGraph, g.graph.Connected → h.graph.Connected →
        (∀ u, 2 * (Nat.card (g.graph.neighborSet u) + 1) = g.n) →
        (∀ v, 2 * (Nat.card (h.graph.neighborSet v) + 1) = h.n) →
        g.graph.CliqueFree 3 → h.graph.CliqueFree 3 → a (g,h) = isIsomorphic (g,h) :=
  ⟨corrected, ⟨compute⟩, correct⟩

end GraphIsoResearch.TriangleFreeMachine


theorem OMA.solution : OMA.R_wpc_graph_isomorphism_in_p_R1_H2_R1.H1 :=
  GraphIsoResearch.TriangleFreeMachine.decides

