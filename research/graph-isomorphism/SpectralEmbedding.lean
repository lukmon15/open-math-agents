import SpectralGadget
import SpectralJoin
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! The spectral gadget join retains the isomorphism type of its input graph. -/

namespace GraphIsoResearch.SpectralEmbedding

open GraphIsoResearch.SpectralJoin
open GraphIsomorphismResearch.SpectralGadget (Vertex gadget gadgetAdj)

private def position {t : ℕ} [NeZero t] : Vertex t → Fin t
  | .inl v => v.1
  | .inr _ => 0

private def allowed {t : ℕ} [NeZero t] (u : Vertex t) :
    Fin 7 ⊕ (Fin t ⊕ Fin 2) → Vertex t
  | .inl j => .inl (position u, j)
  | .inr (.inl i) => .inl (i, 0)
  | .inr (.inr k) => .inr k

private theorem neighbor_in_range {t : ℕ} [NeZero t] {u v : Vertex t}
    (h : (gadget t).Adj u v) : v ∈ Set.range (allowed u) := by
  change gadgetAdj u v at h
  cases v with
  | inr v => exact ⟨.inr (.inr v), rfl⟩
  | inl v =>
    cases u with
    | inr u =>
      change v.1.val = 0 ∧ v.2 = 0 ∧ u.val = 0 at h
      exact ⟨.inr (.inl v.1), congrArg Sum.inl (Prod.ext rfl h.2.1.symm)⟩
    | inl u =>
      by_cases same : u.1 = v.1
      · exact ⟨.inl v.2, by simp [allowed, position, same]⟩
      · simp only [gadgetAdj, same, if_false] at h
        exact ⟨.inr (.inl v.1), congrArg Sum.inl (Prod.ext rfl h.2.1.symm)⟩

theorem gadget_degree_bound {t : ℕ} [NeZero t] (u : Vertex t) :
    (gadget t).degree u ≤ 7 + t + 2 := by
  classical
  have hsub : (gadget t).neighborFinset u ⊆ Finset.univ.image (allowed u) := by
    intro v hv
    obtain ⟨a, ha⟩ := neighbor_in_range ((SimpleGraph.mem_neighborFinset _ _ _).mp hv)
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩
  calc
    (gadget t).degree u = ((gadget t).neighborFinset u).card :=
      (SimpleGraph.card_neighborFinset_eq_degree _ _).symm
    _ ≤ (Finset.univ.image (allowed u)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin 7 ⊕ (Fin t ⊕ Fin 2))).card := Finset.card_image_le
    _ = 7 + t + 2 := by simp [Nat.add_assoc]

/-- Join the input to the gadget with two more spine positions than input vertices. -/
def embed {n : ℕ} (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n ⊕ Vertex (n + 2)) :=
  join G (gadget (n + 2))

/-- Two vertices in the same factor are joined through any vertex of the other. -/
theorem embed_walk_le_two {n : ℕ} (G : SimpleGraph (Fin n)) (positive : 0 < n)
    (u v : Fin n ⊕ Vertex (n + 2)) : ∃ p : (embed G).Walk u v, p.length ≤ 2 := by
  let a : Fin n := ⟨0, positive⟩
  let b : Vertex (n + 2) := .inr 0
  rcases u with u|u <;> rcases v with v|v
  · have h : (embed G).Adj (.inl u) (.inr b) := trivial
    have hv : (embed G).Adj (.inr b) (.inl v) := trivial
    exact ⟨.cons h (.cons hv .nil), by simp⟩
  · have h : (embed G).Adj (.inl u) (.inr v) := trivial
    exact ⟨.cons h .nil, by simp⟩
  · have h : (embed G).Adj (.inr u) (.inl v) := trivial
    exact ⟨.cons h .nil, by simp⟩
  · have h : (embed G).Adj (.inr u) (.inl a) := trivial
    have hv : (embed G).Adj (.inl a) (.inr v) := trivial
    exact ⟨.cons h (.cons hv .nil), by simp⟩

theorem embed_connected {n : ℕ} (G : SimpleGraph (Fin n)) (positive : 0 < n) :
    (embed G).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨.inl ⟨0, positive⟩, fun v => ?_⟩
  obtain ⟨p, _⟩ := embed_walk_le_two G positive (.inl ⟨0, positive⟩) v
  exact ⟨p⟩

theorem embed_degree_gap {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    DegreeGap G (gadget (n + 2)) := by
  intro a b
  rw [degree_inl, degree_inr]
  have bound := gadget_degree_bound b
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

theorem embed_iso_iff {n : ℕ} (G H : SimpleGraph (Fin n)) :
    Nonempty (embed G ≃g embed H) ↔ Nonempty (G ≃g H) := by
  classical
  have h := join_iso_iff rfl (embed_degree_gap G) (embed_degree_gap H)
  exact h.trans ⟨And.left, fun x => ⟨x, ⟨SimpleGraph.Iso.refl⟩⟩⟩

theorem embed_vertex_count (n : ℕ) :
    Fintype.card (Fin n ⊕ Vertex (n + 2)) = 8 * n + 16 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

theorem embed_iso_iff_any_order {n m : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)) :
    Nonempty (embed G ≃g embed H) ↔ Nonempty (G ≃g H) := by
  constructor
  · rintro ⟨f⟩
    have hn := Fintype.card_congr f.toEquiv
    rw [embed_vertex_count, embed_vertex_count] at hn
    obtain rfl : n = m := by omega
    exact (embed_iso_iff G H).1 ⟨f⟩
  · rintro ⟨f⟩
    have hn := Fintype.card_congr f.toEquiv
    simp only [Fintype.card_fin] at hn
    subst m
    exact (embed_iso_iff G H).2 ⟨f⟩

end GraphIsoResearch.SpectralEmbedding
