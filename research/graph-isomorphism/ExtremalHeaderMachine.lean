import ExtremalHeader
import LiftGraphCount
import LiftWholeClock

/-! Emit a unary count for the extremal query's order. -/

namespace GraphIsoResearch.ExtremalHeaderMachine

open Turing Turing.TM2 MachineStacks GraphIsomorphismResearch.MachineSimulation
open OMA.S_wpc_graph_isomorphism_in_p

private noncomputable abbrev M := LiftGraphCount.machine
private abbrev Phase := Fin 3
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
  finish := some (.inr 0)

private def emit : ℕ → Stmt' → Stmt'
  | 0, q => q
  | k+1, q => .push (.inr true) (fun _ => ()) (emit k q)

private def clearHeader : Stmt' :=
  .pop (.inl 2) (fun _ x => (x.isNone, false))
    (.branch Prod.fst (emit 18 (.goto (fun _ => .inr 1))) (.goto (fun _ => .inr 0)))

private def expandOrder : Stmt' :=
  .pop (.inr false) (fun _ x => (x.isNone, false))
    (.branch Prod.fst (.goto (fun _ => .inr 2)) (emit 14 (.goto (fun _ => .inr 1))))

private def countEdges : Stmt' :=
  .pop (.inl 0) (fun _ x => (x.isNone, x.getD false))
    (.branch Prod.fst (.load (fun _ => (false, false)) .halt)
      (.branch Prod.snd (emit 2 (.goto (fun _ => .inr 2))) (.goto (fun _ => .inr 2))))

noncomputable def machine : FinTM2 where
  K := M.K
  kFin := M.kFin
  kDecidableEq := M.kDecidableEq
  k₀ := M.k₀
  k₁ := .inr true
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
    (fun p => if p = 0 then clearHeader else if p = 1 then expandOrder else countEdges)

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

private theorem clear_cons (raw : List Bool) (x : Bool) (xs : List Bool)
    (unary out : List Unit) (reg : Bool × Bool) :
    machine.step (atPhase 0 raw (x::xs) unary out reg) =
      some (atPhase 0 raw xs unary out (false,false)) := by
  apply congrArg some
  apply cfg_eq <;> try rfl
  funext k
  rcases k with k | k
  · fin_cases k <;> rfl
  · cases k <;> rfl

private theorem clear_nil (raw : List Bool) (unary out : List Unit) (reg : Bool × Bool) :
    machine.step (atPhase 0 raw [] unary out reg) =
      some (atPhase 1 raw [] unary (List.replicate 18 () ++ out) (true,false)) := by
  apply congrArg some
  apply cfg_eq <;> try rfl
  funext k
  rcases k with k | k
  · fin_cases k <;> rfl
  · cases k <;> rfl

private theorem expand_cons (raw : List Bool) (xs out : List Unit) (reg : Bool × Bool) :
    machine.step (atPhase 1 raw [] (()::xs) out reg) =
      some (atPhase 1 raw [] xs (List.replicate 14 () ++ out) (false,false)) := by
  apply congrArg some
  apply cfg_eq <;> try rfl
  funext k
  rcases k with k | k
  · fin_cases k <;> rfl
  · cases k <;> rfl

private theorem expand_nil (raw : List Bool) (out : List Unit) (reg : Bool × Bool) :
    machine.step (atPhase 1 raw [] [] out reg) =
      some (atPhase 2 raw [] [] out (true,false)) := by
  apply congrArg some
  apply cfg_eq <;> try rfl
  funext k
  rcases k with k | k
  · fin_cases k <;> rfl
  · cases k <;> rfl

private theorem count_cons (x : Bool) (raw : List Bool) (out : List Unit) (reg : Bool × Bool) :
    machine.step (atPhase 2 (x::raw) [] [] out reg) =
      some (atPhase 2 raw [] [] (List.replicate (if x then 2 else 0) () ++ out) (false,x)) := by
  cases x
  all_goals
    apply congrArg some
    apply cfg_eq <;> try rfl
    funext k
    rcases k with k | k
    · fin_cases k <;> rfl
    · cases k <;> rfl

private theorem count_nil (out : List Unit) (reg : Bool × Bool) :
    machine.step (atPhase 2 [] [] [] out reg) = some (haltList machine out) := by
  apply congrArg some
  apply cfg_eq <;> try rfl
  funext k
  rcases k with k | k
  · fin_cases k <;> rfl
  · cases k <;> rfl

private theorem clearRun (raw oldHeader : List Bool) (unary out : List Unit) (reg : Bool × Bool) :
    (flip Option.bind machine.step)^[oldHeader.length+1]
      (some (atPhase 0 raw oldHeader unary out reg)) =
      some (atPhase 1 raw [] unary (List.replicate 18 () ++ out) (true,false)) := by
  induction oldHeader generalizing reg with
  | nil => exact clear_nil raw unary out reg
  | cons x xs ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change (flip Option.bind machine.step)^[xs.length+1]
      (machine.step (atPhase 0 raw (x::xs) unary out reg)) = _
    rw [clear_cons, ih]

private theorem expandRun (raw : List Bool) (unary out : List Unit) (reg : Bool × Bool) :
    (flip Option.bind machine.step)^[unary.length+1]
      (some (atPhase 1 raw [] unary out reg)) =
      some (atPhase 2 raw [] [] (List.replicate (14 * unary.length) () ++ out) (true,false)) := by
  induction unary generalizing reg out with
  | nil => exact expand_nil raw out reg
  | cons x xs ih =>
    cases x
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change (flip Option.bind machine.step)^[xs.length+1]
      (machine.step (atPhase 1 raw [] (()::xs) out reg)) = _
    rw [expand_cons, ih, ← List.append_assoc, ← List.replicate_add]
    rfl

private theorem countRun (bits : List Bool) (out : List Unit) (reg : Bool × Bool) :
    (flip Option.bind machine.step)^[bits.length+1]
      (some (atPhase 2 bits [] [] out reg)) =
      some (haltList machine (List.replicate (2 * bits.count true) () ++ out)) := by
  induction bits generalizing reg out with
  | nil => exact count_nil out reg
  | cons x xs ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    change (flip Option.bind machine.step)^[xs.length+1]
      (machine.step (atPhase 2 (x::xs) [] [] out reg)) = _
    rw [count_cons, ih, ← List.append_assoc, ← List.replicate_add]
    cases x <;> simp [Nat.mul_add]

/-- The exact target count from the matrix and source order. -/
noncomputable def queryOrder (g : FiniteGraph) := 2*(adjBits g).count true + 14*g.n + 18

def clock (g : FiniteGraph) :=
  (g.n^2 + 1) + ((g.n + 1) +
    ((LiftGraphCount.headerOutput g).length + 1 + LiftWholeClock.phaseA g.n))

private theorem initial_match (xs : List Bool) :
    context.cfg (initList M xs) = initList machine xs := by
  apply cfg_eq <;> rfl

private theorem resume (g : FiniteGraph) :
    context.cfg (MachineRetain.endState M (LiftGraphCount.bank g [] [])) =
      atPhase 0 (adjBits g) (LiftGraphCount.headerOutput g) (List.replicate g.n ()) []
        M.initialState := by
  apply cfg_eq <;> try rfl
  change LiftGraphCount.bank g [] [] = _
  rw [LiftGraphCount.bank_exact]
  simp only [List.append_nil]
  funext k
  rcases k with k | k
  · fin_cases k <;> rfl
  · cases k <;> rfl

/-- Starting from the official single-graph word, the machine halts with a
clean unary output and all private stacks empty. -/
theorem run (g : FiniteGraph) :
    (flip Option.bind machine.step)^[clock g] (some (initList machine (encodeGraph g))) =
      some (haltList machine (List.replicate (queryOrder g) ())) := by
  have hcount := iterate_some context.cfg (g := machine.step)
    (fun {_ _} h => context.simulate_step (M' := machine.m) (fun _ => rfl) h) _
    (LiftGraphCount.run_clean g)
  change (flip Option.bind machine.step)^[LiftWholeClock.phaseA g.n]
    (some (context.cfg (initList M (encodeGraph g)))) = _ at hcount
  rw [initial_match, resume] at hcount
  have hclear := clearRun (adjBits g) (LiftGraphCount.headerOutput g) (List.replicate g.n ()) []
    M.initialState
  have hexpand := expandRun (adjBits g) (List.replicate g.n ()) (List.replicate 18 () ++ [])
    (true,false)
  rw [List.length_replicate] at hexpand
  rw (config := {transparency := .default}) [clock, ← adjBits_length g,
    Function.iterate_add_apply _ ((adjBits g).length + 1),
    Function.iterate_add_apply _ (g.n + 1),
    Function.iterate_add_apply _ ((LiftGraphCount.headerOutput g).length + 1),
    hcount, hclear, hexpand, countRun]
  simp only [List.append_nil, ← List.replicate_add, queryOrder, Nat.add_assoc]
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

/-- Polynomial-time standalone unary header transducer on the official graph encoding. -/
noncomputable def compute :
    TM2ComputableInPolyTime encodeGraph (id : List Unit → List Unit)
      (fun g => List.replicate (queryOrder g) ()) where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Unit
  time := time
  outputsFun g := by
    change TM2OutputsInTime machine ((encodeGraph g).map id)
      (some ((List.replicate (queryOrder g) ()).map id)) _
    rw (config := {transparency := .default}) [List.map_id, List.map_id]
    refine ⟨⟨clock g, run g⟩, ?_⟩
    simpa only [time, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] using clock_bound g

/-- The output represents the order of the actual numbered graph query. -/
noncomputable def computeQueryOrder :
    TM2ComputableInPolyTime encodeGraph (id : List Unit → List Unit)
      (fun g => List.replicate (ExtremalQuery.query g).n ()) := by
  simpa only [ExtremalHeader.query_order, queryOrder] using compute

end GraphIsoResearch.ExtremalHeaderMachine
