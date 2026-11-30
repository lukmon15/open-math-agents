import CompleteLift
import LiftAntipodes

namespace GraphIsoResearch.ConeQuery

open OMA.S_wpc_graph_isomorphism_in_p

/-- Number the universal apex first and the source vertices in their input order. -/
def query (g : FiniteGraph) : FiniteGraph := ⟨g.n+1,CompleteLift.inputCone g.graph⟩

noncomputable def rows (g : FiniteGraph) : List (List Bool) := by
  classical
  exact (List.finRange g.n).map fun u => (List.finRange g.n).map fun v => decide (g.graph.Adj u v)

theorem rows_count (g : FiniteGraph) : (rows g).length = g.n := by simp [rows]
theorem rows_width (g : FiniteGraph) : ∀ row ∈ rows g, row.length = g.n := by simp [rows]
theorem rows_flatten (g : FiniteGraph) : (rows g).flatten = adjBits g := rfl

def matrix (n : ℕ) (rs : List (List Bool)) : List Bool :=
  (false :: List.replicate n true) ++ rs.flatMap (fun row => true :: row)

private noncomputable def cell (g : FiniteGraph) (u v : Fin (g.n+1)) : Bool :=
  @decide ((query g).graph.Adj u v) (Classical.propDecidable _)

private theorem cell_zero (g : FiniteGraph) : cell g 0 0 = false := by
  classical
  unfold cell
  exact decide_eq_false ((query g).graph.loopless.irrefl _)

private theorem cell_apex (g : FiniteGraph) (v : Fin g.n) : cell g 0 v.succ = true := by
  classical
  unfold cell
  apply decide_eq_true
  change (GraphCone.cone g.graph).Adj ((finSuccEquiv _) 0) ((finSuccEquiv _) v.succ)
  simp [GraphCone.cone]

private theorem cell_source (g : FiniteGraph) (v : Fin g.n) : cell g v.succ 0 = true := by
  classical
  unfold cell
  apply decide_eq_true
  apply SimpleGraph.adj_symm
  exact of_decide_eq_true (cell_apex g v)

open scoped Classical in
private theorem cell_old (g : FiniteGraph) (u v : Fin g.n) :
    cell g u.succ v.succ = decide (g.graph.Adj u v) := by
  apply decide_eq_decide.mpr
  change (GraphCone.cone g.graph).Adj ((finSuccEquiv _) u.succ) ((finSuccEquiv _) v.succ) ↔ _
  simp [GraphCone.cone]

theorem matrix_correct (g : FiniteGraph) : adjBits (query g) = matrix g.n (rows g) := by
  classical
  change (List.finRange (g.n+1)).flatMap (fun u => (List.finRange (g.n+1)).map (cell g u)) = _
  simp [List.finRange_succ,List.flatMap_map,Function.comp_def,cell_zero,cell_apex,
    cell_old,cell_source,matrix,rows]

theorem word_correct (g : FiniteGraph) : encodeGraph (query g) =
    delimit (Computability.encodeNat (g.n+1)) ++ matrix g.n (rows g) := by
  rw [encodeGraph,matrix_correct]
  rfl

def numbered (g : FiniteGraph) : (query g).graph ≃g GraphCone.cone g.graph :=
  SimpleGraph.Iso.comap _ _

theorem correct (g h : FiniteGraph) : isIsomorphic (query g,query h) = isIsomorphic (g,h) := by
  classical
  apply decide_eq_decide.mpr
  rw [← GraphCone.cone_iso_iff g.graph h.graph]
  exact ⟨fun ⟨e⟩ => ⟨(numbered g).symm.trans (e.trans (numbered h))⟩,
    fun ⟨e⟩ => ⟨(numbered g).trans (e.trans (numbered h).symm)⟩⟩

def apex (g : FiniteGraph) : Fin (query g).n := (numbered g).symm none

theorem universal (g : FiniteGraph) : (query g).graph.IsUniversal (apex g) := by
  exact GraphCone.universal_image (numbered g).symm (GraphCone.cone_universal g.graph)

open scoped Classical in
theorem no_opposites (g : FiniteGraph) (x y : Fin (query g).n) :
    ¬ LiftAntipodes.Opposite (query g).graph x y := by
  have all (v : Fin (query g).n) : apex g ∈ LiftAntipodes.closedNeighbors (query g).graph v := by
    rw [LiftAntipodes.mem_closedNeighbors]
    by_cases h : apex g = v
    · exact Or.inl h
    · exact Or.inr ((universal g h).symm)
  exact fun h => ((h (apex g)).mp (all x)) (all y)

end GraphIsoResearch.ConeQuery
