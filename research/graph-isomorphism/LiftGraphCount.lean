import MachinePorts
import MachineRetain
import LiftGraphStart
import LiftCounterMachine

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
