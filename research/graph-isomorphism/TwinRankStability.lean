import TwinRankCompression

namespace GraphIsoResearch.TwinRankStability

open TrueTwinQuotient TwinRankCompression TwinWeightRanks

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem spectrum_image :
    observed (weight (graph G)) = (observed (weight G)).image (rank (weight G)) := by
  ext t
  simp only [observed, Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
  constructor
  · rintro ⟨c,rfl⟩
    obtain ⟨a,rfl⟩ := (cells G).surjective c
    exact ⟨a,(weight_cells G a).symm⟩
  · rintro ⟨a,rfl⟩
    exact ⟨cells G a,weight_cells G a⟩

/-- A second compression gives every class exactly its current weight. -/
theorem copies_stable (c : RowClass (graph G)) : copies (graph G) c = weight (graph G) c := by
  obtain ⟨a,rfl⟩ := (cells G).surjective c
  change rank (weight (graph G)) (weight (graph G) (cells G a)) = weight (graph G) (cells G a)
  rw [weight_cells G a]
  change ((observed (weight (graph G))).filter
    (· ≤ rank (weight G) (weight G a))).card =
    ((observed (weight G)).filter (· ≤ weight G a)).card
  rw [spectrum_image, Finset.filter_image]
  have same : ((observed (weight G)).filter
      (fun t => rank (weight G) t ≤ rank (weight G) (weight G a))) =
      (observed (weight G)).filter (· ≤ weight G a) := by
    apply Finset.filter_congr
    intro t ht
    exact (strictMonoOn_rank (weight G)).le_iff_le ht (mem_observed _ a)
  rw [same]
  apply Finset.card_image_of_injOn
  intro x hx y hy h
  exact (strictMonoOn_rank (weight G)).injOn (Finset.mem_filter.mp hx).1
    (Finset.mem_filter.mp hy).1 h

theorem idempotent : Nonempty (graph (graph G) ≃g graph G) := by
  apply (row_iso_iff _ _).mpr
  refine ⟨(cells (graph G)).symm, ?_, ?_⟩
  · intro c
    obtain ⟨a,rfl⟩ := (cells (graph G)).surjective c
    simpa only [Equiv.symm_apply_apply, weight_cells] using copies_stable G a
  · intro c d
    obtain ⟨a,rfl⟩ := (cells (graph G)).surjective c
    obtain ⟨b,rfl⟩ := (cells (graph G)).surjective d
    simpa only [Equiv.symm_apply_apply] using linked_cells (graph G) a b

end GraphIsoResearch.TwinRankStability
