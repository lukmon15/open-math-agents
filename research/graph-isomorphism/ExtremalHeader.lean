import ExtremalQuery
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

namespace GraphIsoResearch.ExtremalHeader
open OMA.S_wpc_graph_isomorphism_in_p

open scoped Classical in
/-- A row's number of true entries is the vertex degree. -/
theorem row_count (g : FiniteGraph) (u : Fin g.n) :
    ((List.finRange g.n).map fun v => decide (g.graph.Adj u v)).count true = g.graph.degree u := by
  classical
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  rw [← List.toFinset_card_of_nodup]
  · have he : ((List.finRange g.n).filter
        ((fun x : Bool => x == true) ∘ fun v => decide (g.graph.Adj u v))).toFinset =
        g.graph.neighborFinset u := by
      ext v
      simp [SimpleGraph.mem_neighborFinset, Function.comp_def]
    rw [he, SimpleGraph.card_neighborFinset_eq_degree]
  · exact List.Nodup.filter _ (List.nodup_finRange _)

open scoped Classical in
/-- The symmetric adjacency matrix counts each undirected edge twice. -/
theorem adjBits_count (g : FiniteGraph) :
    (adjBits g).count true = 2 * g.graph.edgeFinset.card := by
  classical
  unfold adjBits
  rw [List.count_flatMap]
  have he : (List.finRange g.n).map (fun u =>
      ((List.finRange g.n).map fun v => decide (g.graph.Adj u v)).count true) =
      (List.finRange g.n).map (fun u => g.graph.degree u) := by
    apply List.map_congr_left
    intro u hu
    exact row_count g u
  change ((List.finRange g.n).map (fun u =>
      ((List.finRange g.n).map fun v => decide (g.graph.Adj u v)).count true)).sum = _
  rw [he]
  rw [show List.finRange g.n = List.ofFn (id : Fin g.n → Fin g.n) from rfl]
  simp only [List.map_ofFn, Function.comp_apply, id_eq, List.sum_ofFn]
  exact g.graph.sum_degrees_eq_twice_card_edges

theorem query_order (g : FiniteGraph) :
    (ExtremalQuery.query g).n = 2 * (adjBits g).count true + 14 * g.n + 18 := by
  classical
  rw [ExtremalQuery.order, adjBits_count]
  omega

end GraphIsoResearch.ExtremalHeader
