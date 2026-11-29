import LiftGraphCount
import LiftWholeClock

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
