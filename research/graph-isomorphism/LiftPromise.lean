import CompleteLift
import MachineComposition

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
