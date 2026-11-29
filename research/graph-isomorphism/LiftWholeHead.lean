import LiftWholeGraph

namespace GraphIsoResearch.LiftWholeHead

open Turing Turing.TM2 MachineStacks GraphIsomorphismResearch.MachineSimulation
open LiftWholeGraph OMA.S_wpc_graph_isomorphism_in_p

private theorem eq_cfg {a b : machine.Cfg} (hl : a.l = b.l) (hv : a.var = b.var)
    (hs : a.stk = b.stk) : a = b := by cases a; cases b; congr

private theorem begin (xs : List Bool) :
    (ca empty).cfg (initList A xs) = initList machine xs := by
  apply eq_cfg <;> try rfl
  change portA.install (initList A xs).stk empty = _
  rw (config := { transparency := .default }) [initList_stacks A, initList_stacks machine]
  apply portA.install_eq
  · intro k
    change Fin 3 ⊕ Bool at k
    rcases k with i|b
    · fin_cases i
      · change xs.map id = xs
        exact List.map_id xs
      · rfl
      · rfl
    · cases b <;> rfl
  · intro j hj
    cases j <;> first | rfl | exact (hj ⟨Sum.inl 0,rfl⟩).elim

private noncomputable def unaryBank (g : FiniteGraph) : Stores
  | .count => List.replicate g.n ()
  | k => baseSaved g k

private theorem unary_A (g : FiniteGraph) :
    portA.install (LiftGraphCount.bank g [] []) empty = unaryBank g := by
  apply portA.install_eq
  · intro k
    rw [LiftGraphCount.bank_exact]
    change Fin 3 ⊕ Bool at k
    rcases k with i|b
    · fin_cases i
      · change ((adjBits g) ++ []).map id = adjBits g
        simp
      · rfl
      · change ((LiftGraphCount.headerOutput g) ++ []).map id = LiftGraphCount.headerOutput g
        simp
    · cases b
      · exact List.map_id _
      · rfl
  · intro j hj
    cases j <;> first | rfl | exact (hj ⟨Sum.inl 0,rfl⟩).elim |
      exact (hj ⟨Sum.inl 2,rfl⟩).elim | exact (hj ⟨Sum.inr false,rfl⟩).elim

private theorem unary_B (g : FiniteGraph) :
    portB.install (initList B (List.replicate g.n ())).stk (baseSaved g) = unaryBank g := by
  apply portB.install_eq
  · intro k
    change Fin 3 at k
    fin_cases k
    · exact List.map_id _
    · rfl
    · rfl
  · intro j hj
    cases j <;> first | rfl | exact (hj ⟨(0 : Fin 3),rfl⟩).elim

theorem handoff_AB (g : FiniteGraph) :
    (ca empty).cfg (MachineRetain.endState A (LiftGraphCount.bank g [] [])) =
      (cb (baseSaved g)).cfg (initList B (List.replicate g.n ())) := by
  apply eq_cfg <;> try rfl
  exact (unary_A g).trans (unary_B g).symm

def clock (g : FiniteGraph) :=
  (2*g.n+2) + (LiftCounterMachine.clock (Computability.encodeNat g.n).reverse 0 +
    ((Computability.encodeNat g.n).length+2))

theorem run (g : FiniteGraph) :
    (flip Option.bind machine.step)^[clock g] (some (initList machine (encodeGraph g))) =
      some ((cb (baseSaved g)).cfg (haltList B (LiftVertexMachine.vertices g.n))) := by
  have ha := iterate_some (ca empty).cfg (g := machine.step)
    (fun {_ _} h => (ca empty).simulate_step (M' := machine.m) (fun _ => rfl) h) _
    (LiftGraphCount.run_clean g)
  let vb := LiftVertexMachine.outputs (List.replicate g.n ())
  have hb : (flip Option.bind B.step)^[2*g.n+2] (some (initList B (List.replicate g.n ()))) =
      some (haltList B (LiftVertexMachine.vertices g.n)) := by
    have tr := vb.evals_in_steps
    change (flip Option.bind B.step)^[2*(List.replicate g.n ()).length+2] _ = _ at tr
    rw (config := {transparency := .default}) [List.length_replicate] at tr
    exact tr
  have bc (l : B.Λ) : machine.m ((cb (baseSaved g)).label l) = (cb (baseSaved g)).compile (B.m l) :=
    portB.compile_saved _ _ _ _ _ _ _ _ _ _
  have hv := iterate_some (cb (baseSaved g)).cfg (g := machine.step)
    (fun {_ _} h => (cb (baseSaved g)).simulate_step (M' := machine.m) bc h) _ hb
  rw [begin, handoff_AB] at ha
  rw (config := {transparency := .default}) [clock, Function.iterate_add_apply, ha]
  exact hv

end GraphIsoResearch.LiftWholeHead
