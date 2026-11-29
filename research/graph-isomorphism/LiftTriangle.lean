import CompleteLift

namespace GraphIsoResearch.LiftTriangle

open LiftCancellation LiftOverlap CompleteLift
open OMA.S_wpc_graph_isomorphism_in_p

/-- All padding vertices on one sheet form a clique. -/
def paddingClique {n : ℕ} (G : SimpleGraph (Fin (n+1))) :
    (⊤ : SimpleGraph (Fin (3*(n+1)+2))) ↪g encode G where
  toEmbedding := {
    toFun := fun i => (indexEquiv n (.inr i), false)
    inj' := fun i j eq => Sum.inr.inj ((indexEquiv n).injective (congrArg Prod.fst eq))
  }
  map_rel_iff' := by
    intro i j
    change ((indexEquiv n (.inr i) ≠ indexEquiv n (.inr j)) ∧
      ((false : Bool) ≠ false ↔ (signGraph G).Adj (indexEquiv n (.inr i)) (indexEquiv n (.inr j)))) ↔
      i ≠ j
    have h : ¬ (signGraph G).Adj (indexEquiv n (.inr i)) (indexEquiv n (.inr j)) := by
      change ¬ (paddedCone G _).Adj
        ((indexEquiv n).symm (indexEquiv n (.inr i)))
        ((indexEquiv n).symm (indexEquiv n (.inr j)))
      simp [paddedCone]
    simp [h, (indexEquiv n).injective.eq_iff]

/-- The official query contains the full clique on its padding vertices. -/
def query_clique (G : FiniteGraph) :
    (⊤ : SimpleGraph (Fin (3*G.n+5))) ↪g (query G).graph := by
  let e : (query G).graph ≃g embed G.graph := SimpleGraph.Iso.comap _ _
  let f := paddingClique (inputCone G.graph)
  let c : Fin (3*G.n+5) ≃ Fin (3*(G.n+1)+2) := finCongr (by omega)
  exact ⟨⟨fun i => e.symm (f (c i)),
      fun i j h => c.injective (f.injective (e.symm.injective h))⟩,
    fun {i j} => e.symm.map_rel_iff.trans (f.map_rel_iff.trans c.injective.ne_iff)⟩

/-- The official H1 conversion always produces a triangle, even on empty input. -/
theorem query_triangle (G : FiniteGraph) :
    ∃ x y z, (query G).graph.Adj x y ∧ (query G).graph.Adj x z ∧ (query G).graph.Adj y z := by
  let f := query_clique G
  let i : Fin (3*G.n+5) := ⟨0, by omega⟩
  let j : Fin (3*G.n+5) := ⟨1, by omega⟩
  let k : Fin (3*G.n+5) := ⟨2, by omega⟩
  have hij : i ≠ j := by intro h; have hv := congrArg Fin.val h; simp [i, j] at hv
  have hik : i ≠ k := by intro h; have hv := congrArg Fin.val h; simp [i, k] at hv
  have hjk : j ≠ k := by intro h; have hv := congrArg Fin.val h; simp [j, k] at hv
  exact ⟨f i, f j, f k, f.map_rel_iff.mpr hij, f.map_rel_iff.mpr hik, f.map_rel_iff.mpr hjk⟩

end GraphIsoResearch.LiftTriangle
