import LiftWholeGraph

/-! Stack handoffs and complete execution of the table and matrix stages of the
global graph controller. -/
namespace GraphIsoResearch.LiftWholeTail

open Turing MachinePorts GraphIsomorphismResearch.MachineSimulation
open LiftWholeGraph
open LiftVertexMachine (vertices)
open LiftTableEval (encodeSchedules tableRows)
open OMA.S_wpc_graph_isomorphism_in_p
open CompleteLift (query)

private theorem cfg_eq {a b : machine.Cfg} (hl : a.l = b.l) (hv : a.var = b.var)
    (hs : a.stk = b.stk) : a = b := by
  cases a
  cases b
  congr

private theorem b_halted_bank (g : FiniteGraph) :
    portB.install (haltList B (vertices g.n)).stk (baseSaved g) = layoutBank g (vertices g.n) := by
  apply portB.install_eq
  · intro k
    change Fin 3 at k
    fin_cases k
    · rfl
    · rfl
    · exact List.map_id _
  · intro j hj
    cases j <;> try rfl
    exact (hj ⟨(2 : Fin 3), rfl⟩).elim

private theorem c_entered_bank (g : FiniteGraph) :
    portC.install (initList C (vertices g.n)).stk (baseSaved g) = layoutBank g (vertices g.n) := by
  apply portC.install_eq
  · intro k
    change Fin 4 at k
    fin_cases k
    · exact List.map_id _
    · rfl
    · rfl
    · rfl
  · intro j hj
    cases j <;> try rfl
    exact (hj ⟨(0 : Fin 4), rfl⟩).elim

/-- The layout phase's output is exactly the table phase's input. -/
theorem handoff_bc (g : FiniteGraph) :
    (cb (baseSaved g)).cfg (haltList B (vertices g.n)) =
      (cc (baseSaved g)).cfg (initList C (vertices g.n)) := by
  apply cfg_eq
  · rfl
  · rfl
  · exact (b_halted_bank g).trans (c_entered_bank g).symm

private theorem c_halted_bank (g : FiniteGraph) :
    portC.install (haltList C (encodeSchedules (tableRows g.n))).stk (baseSaved g) =
      tableBank g (encodeSchedules (tableRows g.n)) := by
  apply portC.install_eq
  · intro k
    change Fin 4 at k
    fin_cases k
    · rfl
    · rfl
    · rfl
    · exact List.map_id _
  · intro j hj
    cases j <;> try rfl
    exact (hj ⟨(3 : Fin 4), rfl⟩).elim

private theorem header_eq (g : FiniteGraph) :
    (LiftFinishMatrix.resizedHeader g).reverse = LiftGraphCount.headerOutput g := by
  simp [LiftFinishMatrix.resizedHeader, LiftGraphCount.headerOutput, (CompleteLift.query_promise g).1]

private theorem d_entered_bank (g : FiniteGraph) :
    portD.install (LiftFinishMatrix.starting (encodeSchedules (tableRows g.n))
      (adjBits g) (LiftFinishMatrix.resizedHeader g).reverse).stk empty =
      tableBank g (encodeSchedules (tableRows g.n)) := by
  apply portD.install_eq
  · intro k
    change Option (Option (Bool × Bool)) at k
    rcases k with (_ | (_ | ⟨a,b⟩))
    · rfl
    · exact List.map_id _
    · cases a <;> cases b
      · rfl
      · exact List.map_id _
      · exact (List.map_id _).trans (header_eq g)
      · rfl
  · intro j hj
    cases j <;> try rfl
    case source => exact (hj ⟨some (some (false,true)), rfl⟩).elim
    case header => exact (hj ⟨some (some (true,false)), rfl⟩).elim
    case table => exact (hj ⟨some none, rfl⟩).elim

/-- The generated tape shares the preserved adjacency and resized header with
the exact matrix machine. -/
theorem handoff_cd (g : FiniteGraph) :
    (cc (baseSaved g)).cfg (haltList C (encodeSchedules (tableRows g.n))) =
      (cd empty).cfg (LiftFinishMatrix.starting (encodeSchedules (tableRows g.n))
        (adjBits g) (LiftFinishMatrix.resizedHeader g).reverse) := by
  apply cfg_eq
  · rfl
  · rfl
  · exact (c_halted_bank g).trans (d_entered_bank g).symm

/-- A clean matrix-machine halt is a clean global halt. -/
theorem handoff_final (word : List Bool) :
    (cd empty).cfg (haltList D word) = haltList machine word := by
  apply cfg_eq
  · rfl
  · rfl
  · change portD.install (haltList D word).stk empty = (haltList machine word).stk
    apply portD.install_eq
    · intro k
      change Option (Option (Bool × Bool)) at k
      rcases k with (_ | (_ | ⟨a,b⟩))
      · exact List.map_id _
      · rfl
      · cases a <;> cases b <;> rfl
    · intro j hj
      cases j <;> try rfl
      exact (hj ⟨none, rfl⟩).elim

/-- Runtime of generating the padded table from the vertex layout. -/
def generationClock (g : FiniteGraph) : ℕ :=
  2 * (4*(g.n+1)+3)^2 + 5*(4*(g.n+1)+3) + 3

theorem generationClock_le (g : FiniteGraph) : generationClock g ≤ 164*g.n^2+136 := by
  have hn := Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) g.n
  have h : generationClock g = 32*g.n^2 + 132*g.n + 136 := by
    unfold generationClock
    ring
  rw [h]
  omega

theorem generationClock_pair (g h : FiniteGraph) :
    generationClock g + generationClock h ≤ 164 * (encodeGraphPair (g,h)).length := by
  have hg := generationClock_le g
  have hh := generationClock_le h
  have hl := encodeGraphPair_length (g,h)
  change (encodeGraphPair (g,h)).length =
    2*g.n^2 + h.n^2 + 4*(Computability.encodeNat g.n).length +
      2*(Computability.encodeNat h.n).length + 4 at hl
  omega

private theorem c_code (g : FiniteGraph) (l : C.Λ) :
    machine.m ((cc (baseSaved g)).label l) = (cc (baseSaved g)).compile (C.m l) := by
  change (cc empty).compile (C.m l) = (cc (baseSaved g)).compile (C.m l)
  exact portC.compile_saved empty (baseSaved g) lC (some (lD D.main)) rC
    (fun r => r.2.2.1) (fun _ => rC) (fun _ => rfl) (fun _ _ => rfl) (C.m l)

private theorem run_c (g : FiniteGraph) :
    (flip Option.bind machine.step)^[generationClock g]
      (some ((cc (baseSaved g)).cfg (initList C (vertices g.n)))) =
      some ((cc (baseSaved g)).cfg (haltList C (encodeSchedules (tableRows g.n)))) := by
  have h := LiftTableGen.run_full (vertices g.n)
  simp only [LiftVertexMachine.vertices_length, LiftTableGen.schedules_vertices] at h
  exact iterate_some (cc (baseSaved g)).cfg (f := C.step) (g := machine.step)
    (fun {_ _} h => (cc (baseSaved g)).simulate_step (M := C.m) (M' := machine.m) (c_code g) h)
    (generationClock g) h

private theorem run_d (g : FiniteGraph) :
    (flip Option.bind machine.step)^[LiftFinishMatrix.clock g]
      (some ((cd empty).cfg (LiftFinishMatrix.starting (encodeSchedules (tableRows g.n))
        (adjBits g) (LiftFinishMatrix.resizedHeader g).reverse))) =
      some ((cd empty).cfg (haltList D (encodeGraph (query g)))) := by
  exact iterate_some (cd empty).cfg (f := D.step) (g := machine.step)
    (fun {_ _} h => (cd empty).simulate_step (M := D.m) (M' := machine.m) (fun _ => rfl) h)
    (LiftFinishMatrix.clock g) (LiftFinishMatrix.clean_graph g)

/-- From a generated vertex layout, the global controller generates the
schedule tape and outputs the clean, forward resized graph encoding. -/
theorem tail_run (g : FiniteGraph) :
    (flip Option.bind machine.step)^[LiftFinishMatrix.clock g + generationClock g]
      (some ((cb (baseSaved g)).cfg (haltList B (vertices g.n)))) =
      some (haltList machine (encodeGraph (query g))) := by
  rw [Function.iterate_add_apply, handoff_bc]
  have hc := run_c g
  have hd := run_d g
  rw [handoff_cd] at hc
  rw [handoff_final] at hd
  exact (congrArg ((flip Option.bind machine.step)^[LiftFinishMatrix.clock g]) hc).trans hd

end GraphIsoResearch.LiftWholeTail
