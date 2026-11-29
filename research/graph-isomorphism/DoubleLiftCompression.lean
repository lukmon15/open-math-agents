import DoubleLiftRows
import TwinRankCompression

namespace GraphIsoResearch.DoubleLiftCompression

open OMA.S_wpc_graph_isomorphism_in_p
open CompleteLift DoubleLiftConnectivity DoubleLiftRows TrueTwinQuotient TwinWeightRanks
open scoped Classical

/-- The second lift realizes exactly two multiplicities, even for an empty input. -/
theorem spectrum (g : FiniteGraph) :
    observed (weight (queryTwice g).graph) = {1, 3*(query g).n+5} := by
  ext t
  simp only [observed, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨c,rfl⟩
    obtain ⟨⟨k,s⟩,rfl⟩ := (classes g).surjective c
    rw [class_weight]
    cases k <;> simp
  · rintro (rfl | rfl)
    · exact ⟨classes g (some none,false), class_weight g _⟩
    · exact ⟨classes g (none,false), class_weight g _⟩

private theorem copies_class (g : FiniteGraph) (k : RowKey g) :
    TwinRankCompression.copies (queryTwice g).graph (classes g k) =
      match k.1 with | none => 2 | some _ => 1 := by
  rw [TwinRankCompression.copies, rank, spectrum, class_weight]
  obtain ⟨k,s⟩ := k
  have lt : 1 < 3*(query g).n+5 := by omega
  cases k <;> simp [Finset.filter_insert, Finset.filter_singleton, lt.le]

/-- Exact order of the ordinary uncolored query after compressing the double lift. -/
theorem order (g : FiniteGraph) :
    Fintype.card (TwinRankCompression.Vertex (queryTwice g).graph) = 16*g.n+36 := by
  rw [TwinRankCompression.order, ← Equiv.sum_comp (classes g)]
  simp_rw [copies_class]
  rw [Fintype.sum_prod_type]
  simp [ConeCore, Fintype.sum_option, (query_promise g).1]
  omega

end GraphIsoResearch.DoubleLiftCompression
