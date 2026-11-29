import Encoding
import Mathlib.Data.Bool.Basic
import Mathlib.Data.List.Lex
import Mathlib.Data.Fintype.Perm

/-!
# Canonical words for the official finite graph encoding

The construction minimizes over all permutations of the vertex set. The resulting
criterion characterizes isomorphism. Enumerating all permutations uses a factorial
search space, and this construction gives no polynomial-time bound.
-/

namespace OMA.S_wpc_graph_isomorphism_in_p

/-- Relabel a graph by taking its adjacency along a permutation of the labels. -/
def relabel (G : FiniteGraph) (p : Equiv.Perm (Fin G.n)) : FiniteGraph :=
  ⟨G.n, G.graph.comap p⟩

private noncomputable def labelingWords (G : FiniteGraph) : Finset (List Bool) :=
  Finset.univ.image (fun p => encodeGraph (relabel G p))

private theorem mem_labelingWords (G : FiniteGraph) (w : List Bool) :
    w ∈ labelingWords G ↔ ∃ p : Equiv.Perm (Fin G.n), encodeGraph (relabel G p) = w := by
  simp [labelingWords]

private theorem labelingWords_nonempty (G : FiniteGraph) : (labelingWords G).Nonempty :=
  ⟨encodeGraph (relabel G (Equiv.refl _)), (mem_labelingWords _ _).2 ⟨Equiv.refl _, rfl⟩⟩

/-- The lexicographically least word for a labeling of a graph. -/
noncomputable def canWord (G : FiniteGraph) : List Bool :=
  (labelingWords G).min' (labelingWords_nonempty G)

private theorem canWord_realized (G : FiniteGraph) :
    ∃ K : FiniteGraph, encodeGraph K = canWord G ∧ Nonempty (K.graph ≃g G.graph) := by
  have h : canWord G ∈ labelingWords G := Finset.min'_mem _ _
  obtain ⟨p, hp⟩ := (mem_labelingWords _ _).1 h
  exact ⟨relabel G p, hp, ⟨SimpleGraph.Iso.comap p G.graph⟩⟩

private theorem labelingWords_subset_of_iso {n : ℕ} {G H : SimpleGraph (Fin n)} (e : G ≃g H) :
    labelingWords ⟨n, G⟩ ⊆ labelingWords ⟨n, H⟩ := by
  intro w hw
  obtain ⟨p, rfl⟩ := (mem_labelingWords _ _).1 hw
  have h : relabel ⟨n, H⟩ (p.trans e.toEquiv) = relabel ⟨n, G⟩ p := by
    change (⟨n, H.comap (p.trans e.toEquiv)⟩ : FiniteGraph) = ⟨n, G.comap p⟩
    congr 1
    ext u v
    exact e.map_rel_iff
  exact (mem_labelingWords _ _).2 ⟨p.trans e.toEquiv, congrArg encodeGraph h⟩

theorem canWord_eq_iff (G H : FiniteGraph) :
    canWord G = canWord H ↔ Nonempty (G.graph ≃g H.graph) := by
  constructor
  · intro h
    obtain ⟨A, ha, ⟨e⟩⟩ := canWord_realized G
    obtain ⟨B, hb, ⟨f⟩⟩ := canWord_realized H
    obtain rfl : A = B := encodeGraph_injective (ha.trans (h.trans hb.symm))
    exact ⟨e.symm.trans f⟩
  · rcases G with ⟨n, G⟩
    rcases H with ⟨m, H⟩
    rintro ⟨e⟩
    have hm := Fintype.card_congr e.toEquiv
    simp only [Fintype.card_fin] at hm
    subst m
    have words := Finset.Subset.antisymm (labelingWords_subset_of_iso e)
      (labelingWords_subset_of_iso e.symm)
    unfold canWord
    simp only [words]

end OMA.S_wpc_graph_isomorphism_in_p
