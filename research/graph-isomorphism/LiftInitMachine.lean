import LiftCounterMachine
import LiftVertexMachine
import Encoding

namespace GraphIsoResearch.LiftInitMachine

open Turing Turing.MachineStacks
open OMA.S_wpc_graph_isomorphism_in_p Computability
open LiftVertexMachine (vertices)

private noncomputable abbrev counter := LiftCounterMachine.machine
private abbrev layout := LiftVertexMachine.machine

private noncomputable def bridge : counter.Γ counter.k₁ ≃ layout.Γ layout.k₀ :=
  LiftCounterMachine.outputAlphabet

noncomputable def machine := MachineComposition.machine counter layout bridge

noncomputable def inputAlphabet : machine.Γ machine.k₀ ≃ Bool :=
  (leftAlphabet counter layout counter.k₀).symm.trans LiftCounterMachine.inputAlphabet

noncomputable def outputAlphabet : machine.Γ machine.k₁ ≃ LiftVertexMachine.VertexType :=
  (rightAlphabet counter layout bridge layout.k₁).symm

/-- Binary order field to the entire traversal layout, with a clock linear
in the vertex count. The field consists of unframed little-endian bits. -/
noncomputable def outputs (n : ℕ) :
    TM2OutputsInTime machine ((encodeNat n).map inputAlphabet.invFun)
      (some ((vertices n).map outputAlphabet.invFun)) (9*n+4) := by
  let unary := (List.replicate n ()).map LiftCounterMachine.outputAlphabet.invFun
  have h : unary.map bridge = List.replicate n () := by
    simp [unary, bridge]
    congr 1
  have hl : TM2OutputsInTime layout (unary.map bridge) (some (vertices n)) (2*n+2) := by
    rw [h]
    simpa using LiftVertexMachine.outputs (List.replicate n ())
  have run := MachineComposition.outputs counter layout bridge (LiftCounterMachine.outputs n) hl
  have hi : (encodeNat n).map inputAlphabet.invFun =
      ((encodeNat n).map LiftCounterMachine.inputAlphabet.invFun).map
        (leftAlphabet counter layout counter.k₀) := by rw [List.map_map]; rfl
  rw [hi]
  refine ⟨run.toEvalsTo, run.steps_le_m.trans ?_⟩
  omega

theorem pair_clock (g h : FiniteGraph) :
    (9*g.n+4) + (9*h.n+4) ≤ 9*(encodeGraphPair (g,h)).length := by
  simp only [encodeGraphPair_length]
  have hs (x : ℕ) : x ≤ x^2 := by
    cases x with
    | zero => decide
    | succ x => rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  have := hs g.n
  have := hs h.n
  omega

end GraphIsoResearch.LiftInitMachine
