import MachinePorts
import MachineRetain
import LiftGraphStart
import LiftCounterMachine

namespace GraphIsoResearch.ConeHeaderCount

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
  main := .inl 1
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
    let output := (delimit (Computability.encodeNat (g.n+1))).reverse ++ prior
    (flip Option.bind machine.step)^[LiftCounterMachine.clock bits.reverse 0 + (bits.length+1)]
      (some ((headContext (fun _ => [])).cfg
        (LiftGraphStart.cfg (some 1) false (encodeGraph g ++ suffix) [] prior))) =
      some ((countContext (savedMatrix matrix output)).cfg
        (haltList Count (List.replicate g.n ()))) := by
  dsimp only
  rw [Function.iterate_add_apply]
  have a := iterate_some (headContext (fun _ => [])).cfg
    (g := machine.step) (fun {_ _} h => (headContext (fun _ => [])).simulate_step
      (M' := machine.m) (fun _ => rfl) h) _ (LiftGraphStart.scan (Computability.encodeNat g.n) true false (adjBits g ++ suffix) [] prior)
  simp only [List.append_nil] at a
  change (flip Option.bind machine.step)^[(Computability.encodeNat g.n).length+1]
    (some ((headContext (fun _ => [])).cfg
      (LiftGraphStart.cfg (some 1) false
        (delimit (Computability.encodeNat g.n) ++ (adjBits g ++ suffix)) [] prior))) =
    some ((headContext (fun _ => [])).cfg
      (LiftGraphStart.cfg none false (adjBits g ++ suffix) (Computability.encodeNat g.n).reverse
        ((delimit (LiftHeader.increment (Computability.encodeNat g.n))).reverse ++ prior))) at a
  rw [LiftHeader.increment_encode, ← List.append_assoc,
    show delimit (Computability.encodeNat g.n) ++ adjBits g = encodeGraph g from rfl] at a
  change (flip Option.bind machine.step)^[(Computability.encodeNat g.n).length+1]
    (some ((headContext (fun _ => [])).cfg
      (LiftGraphStart.cfg (some 1) false (encodeGraph g ++ suffix) [] prior))) = _ at a
  rw (config := { transparency := .default }) [a, splice]
  let ctx := countContext (savedMatrix (adjBits g ++ suffix)
    ((delimit (Computability.encodeNat (g.n+1))).reverse ++ prior))
  have code (l : Count.Λ) : machine.m (ctx.label l) = ctx.compile (Count.m l) :=
    countPort.compile_saved _ _ _ _ _ _ _ _ _ _
  have b := iterate_some ctx.cfg (g := machine.step)
    (fun {_ _} h => ctx.simulate_step code h) _
    (LiftCounterMachine.msbRun (Computability.encodeNat g.n).reverse 0)
  rw (config := {transparency := .default}) [LiftCounterMachine.value_encodeNat] at b
  exact b

def headerOutput (g : FiniteGraph) :=
  (delimit (Computability.encodeNat (g.n+1))).reverse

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
    (headContext (fun _ => [])).cfg (LiftGraphStart.cfg (some 1) false xs [] []) =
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
    (flip Option.bind machine.step)^[(LiftCounterMachine.clock bits.reverse 0)+(bits.length+1)]
      (some (initList machine (encodeGraph g))) =
      some (MachineRetain.endState machine (bank g [] [])) := by
  have h := run g [] []
  dsimp only at h ⊢
  rw [List.append_nil, start_clean] at h
  exact h

end GraphIsoResearch.ConeHeaderCount

namespace GraphIsoResearch.ConeHeaderStart

open Turing Turing.TM2 MachineStacks GraphIsomorphismResearch.MachineSimulation
open OMA.S_wpc_graph_isomorphism_in_p

private noncomputable abbrev M := ConeHeaderCount.machine
private abbrev Label := M.Λ ⊕ Bool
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

private def program : Bool → Stmt'
  | false => .push (.inl 0) (fun _ => false) (.goto (fun _ => .inr true))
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
  m := Sum.elim (fun l => context.compile (M.m l)) program

def bank (raw header : List Bool) (unary : List Unit) : Stacks M.Γ
  | .inl i => match i.val with
    | 0 => raw
    | 2 => header
    | _ => []
  | .inr false => unary
  | .inr true => []

def state (l : Option Bool) (raw header : List Bool) (unary : List Unit)
    (reg : Bool × Bool) : machine.Cfg where
  l := l.map Sum.inr
  var := reg
  stk := bank raw header unary

private theorem cfg_eq {a b : machine.Cfg} (hl : a.l = b.l) (hv : a.var = b.var)
    (hs : a.stk = b.stk) : a = b := by cases a; cases b; congr

private theorem finish (bits header : List Bool) (unary : List Unit) (reg : M.σ) :
    (flip Option.bind machine.step)^[unary.length+1]
      (some (state (some true) bits header unary reg)) =
      some (state none (List.replicate unary.length true ++ bits) header [] (false,false)) := by
  induction unary generalizing bits reg with
  | nil =>
    apply congrArg some
    apply cfg_eq <;> try rfl
    funext k; rcases k with k | k
    · fin_cases k <;> rfl
    · cases k <;> rfl
  | cons x xs ih =>
    cases x
    have one : machine.step (state (some true) bits header (()::xs) reg) =
        some (state (some true) (true::bits) header xs (false,false)) := by
      apply congrArg some; apply cfg_eq <;> try rfl
      funext k; rcases k with k | k
      · fin_cases k <;> rfl
      · cases k <;> rfl
    rw [List.length_cons,Nat.add_succ,Function.iterate_succ_apply]
    change (flip Option.bind machine.step)^[xs.length+1]
      (machine.step (state (some true) bits header (()::xs) reg)) = _
    rw (config := {transparency := .default}) [one,ih]
    congr 2
    rw [← List.replicate_append_replicate (a := true) (n := xs.length) (m := 1)]
    simp

private theorem start (bits header : List Bool) (unary : List Unit) (reg : M.σ) :
    machine.step (state (some false) bits header unary reg) =
      some (state (some true) (false::bits) header unary reg) := by
  apply congrArg some; apply cfg_eq <;> try rfl
  funext k; rcases k with k | k
  · fin_cases k <;> rfl
  · cases k <;> rfl

def clock (g : FiniteGraph) :=
  (g.n+2) + (LiftCounterMachine.clock (Computability.encodeNat g.n).reverse 0 +
    ((Computability.encodeNat g.n).length+1))

private theorem initial_match (xs : List Bool) :
    context.cfg (initList M xs) = initList machine xs := by
  apply cfg_eq <;> rfl

private theorem resume (g : FiniteGraph) :
    context.cfg (MachineRetain.endState M (ConeHeaderCount.bank g [] [])) =
      state (some false) (adjBits g) (ConeHeaderCount.headerOutput g) (List.replicate g.n ())
        M.initialState := by
  apply cfg_eq <;> try rfl
  change ConeHeaderCount.bank g [] [] = _
  rw [ConeHeaderCount.bank_exact]
  simp only [List.append_nil]
  funext k; rcases k with k | k
  · fin_cases k <;> rfl
  · cases k <;> rfl

theorem run (g : FiniteGraph) :
    (flip Option.bind machine.step)^[clock g] (some (initList machine (encodeGraph g))) =
      some (state none (List.replicate g.n true ++ false :: adjBits g)
        ((delimit (Computability.encodeNat (g.n+1))).reverse) [] (false,false)) := by
  have hcount := iterate_some context.cfg (g := machine.step)
    (fun {_ _} h => context.simulate_step (M' := machine.m) (fun _ => rfl) h) _
    (ConeHeaderCount.run_clean g)
  rw [initial_match, resume] at hcount
  have hf := finish (false::adjBits g) (ConeHeaderCount.headerOutput g) (List.replicate g.n ()) (false,false)
  rw [List.length_replicate] at hf
  rw (config := {transparency := .default}) [clock, Function.iterate_add_apply _ (g.n+2), hcount]
  rw (config := {transparency := .default}) [show g.n+2 = (g.n+1)+1 by omega,
    Function.iterate_add_apply _ (g.n+1)]
  change (flip Option.bind machine.step)^[g.n+1]
    (machine.step (state (some false) (adjBits g) (ConeHeaderCount.headerOutput g)
      (List.replicate g.n ()) (false,false))) = _
  rw (config := {transparency := .default}) [start, hf]
  rfl

def inputAlphabet : machine.Γ machine.k₀ ≃ Bool := Equiv.refl _
def outputAlphabet : machine.Γ machine.k₁ ≃ Bool := Equiv.refl _
def headerPort : machine.K := .inl 2
def headerAlphabet : machine.Γ headerPort ≃ Bool := Equiv.refl _
theorem distinct : headerPort ≠ machine.k₁ := by decide

/-- Final bank in the standard retained-stack composition interface. -/
theorem state_eq_retained (raw header : List Bool) :
    state none raw header [] (false,false) =
      MachineRetain.endState machine
        (Function.update (haltList machine (raw.map outputAlphabet.symm)).stk headerPort
          (header.map headerAlphabet.symm)) := by
  apply cfg_eq <;> try rfl
  change bank raw header [] = Function.update
    (haltList machine (raw.map outputAlphabet.symm)).stk headerPort (header.map headerAlphabet.symm)
  rw [MachineStacks.haltList_stacks]
  change bank raw header [] = Function.update (MachineStacks.only (.inl 0) (raw.map id))
    (.inl 2) (header.map id)
  rw (config := {transparency := .default}) [List.map_id, List.map_id]
  funext k
  rcases k with i | b
  · fin_cases i <;> rfl
  · cases b <;> rfl

/-- Exact complete start-stage execution in the retained-stack interface. -/
theorem run_retained (g : FiniteGraph) :
    (flip Option.bind machine.step)^[clock g] (some (initList machine (encodeGraph g))) =
      some (MachineRetain.endState machine
        (Function.update
          (haltList machine ((List.replicate g.n true ++ false :: adjBits g).map outputAlphabet.symm)).stk
          headerPort (((delimit (Computability.encodeNat (g.n+1))).reverse).map headerAlphabet.symm))) := by
  rw [run, state_eq_retained]

theorem clock_bound (g : FiniteGraph) : clock g ≤ 8 * (encodeGraph g).length + 4 := by
  have hc := LiftCounterMachine.clock_bound (Computability.encodeNat g.n).reverse 0
  simp only [LiftCounterMachine.value_encodeNat, List.length_reverse, Nat.mul_zero,
    Nat.add_zero] at hc
  have hlen := LiftCounterMachine.length_encodeNat_le g.n
  have hn : g.n ≤ g.n ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_self _
  have hinput : g.n ^ 2 ≤ (encodeGraph g).length := by
    simp [encodeGraph, adjBits_length]
  unfold clock
  omega

end GraphIsoResearch.ConeHeaderStart
