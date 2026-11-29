import Cone
import Bipartite

/-! Composing the cone and incidence graph yields connected bipartite graphs
while preserving and reflecting graph isomorphism. -/
namespace GraphIsoResearch.ConnectedBipartite

open GraphIsoResearch.Incidence
variable {V W : Type*}

lemma edge_reachable {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    (graph G).Reachable (.inl u) (.inl v) := by
  let w : Witness G := .inl ⟨(u, v), h⟩
  have hu : (graph G).Adj (.inl u) (.inr w) := Or.inl rfl
  have hv : (graph G).Adj (.inr w) (.inl v) := Or.inr rfl
  exact hu.reachable.trans hv.reachable

lemma vertices_reachable {G : SimpleGraph V} {u v : V} (h : G.Reachable u v) :
    (graph G).Reachable (.inl u) (.inl v) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact SimpleGraph.Reachable.rfl
  | tail _ hadj ih => exact ih.trans (edge_reachable hadj)

lemma witness_reachable (G : SimpleGraph V) (w : Witness G) :
    ∃ v : V, (graph G).Reachable (.inr w) (.inl v) := by
  cases w with
  | inl e => exact ⟨e.val.1, (show (graph G).Adj (.inr (.inl e)) (.inl e.val.1) from Or.inl rfl).reachable⟩
  | inr p => exact ⟨p.1, (show (graph G).Adj (.inr (.inr p)) (.inl p.1) from rfl).reachable⟩

lemma connected (G : SimpleGraph V) (hG : G.Connected) : (graph G).Connected := by
  obtain ⟨v⟩ := hG.nonempty
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨.inl v, ?_⟩
  rintro (u|w)
  · exact vertices_reachable (hG v u)
  · obtain ⟨u, hu⟩ := witness_reachable G w
    exact (vertices_reachable (hG v u)).trans hu.symm

abbrev encode (G : SimpleGraph V) := graph (GraphCone.cone G)

theorem encode_connected (G : SimpleGraph V) : (encode G).Connected :=
  connected _ (GraphCone.cone_connected G)

theorem encode_bipartite (G : SimpleGraph V) :
    ∃ color : Vertex (GraphCone.cone G) → Bool,
      ∀ x y, (encode G).Adj x y → color x ≠ color y :=
  bipartition _

theorem encode_iso_iff (G : SimpleGraph V) (H : SimpleGraph W) :
    Nonempty (encode G ≃g encode H) ↔ Nonempty (G ≃g H) :=
  (isomorphic_iff (G := GraphCone.cone G) (H := GraphCone.cone H)).symm.trans
    (GraphCone.cone_iso_iff G H)

theorem encode_vertex_count_le (G : SimpleGraph V) [Fintype V]
    [DecidableRel (GraphCone.cone G).Adj] :
    Fintype.card (Vertex (GraphCone.cone G)) ≤
      (Fintype.card V + 1) ^ 2 + 4 * (Fintype.card V + 1) := by
  classical
  simpa using vertex_count_le (GraphCone.cone G)

/-- Every original vertex is at distance at most two from the cone apex. -/
lemma original_short (G : SimpleGraph V) (v : Option V) :
    ∃ p : (encode G).Walk (.inl v) (.inl none), p.length ≤ 2 := by
  cases v with
  | none => exact ⟨.nil, by simp⟩
  | some v =>
    let e : Edge (GraphCone.cone G) := ⟨(some v, none), trivial⟩
    have h₁ : (encode G).Adj (.inl (some v)) (.inr (.inl e)) := Or.inl rfl
    have h₂ : (encode G).Adj (.inr (.inl e)) (.inl none) := Or.inr rfl
    exact ⟨.cons h₁ (.cons h₂ .nil), by simp⟩

/-- Every vertex of the encoding has a walk of length at most three to the apex. -/
theorem short_to_apex (G : SimpleGraph V) (x : Vertex (GraphCone.cone G)) :
    ∃ p : (encode G).Walk x (.inl none), p.length ≤ 3 := by
  cases x with
  | inl v =>
    obtain ⟨p, hp⟩ := original_short G v
    exact ⟨p, by omega⟩
  | inr w =>
    cases w with
    | inl e =>
      obtain ⟨p, hp⟩ := original_short G e.val.1
      have h : (encode G).Adj (.inr (.inl e)) (.inl e.val.1) := Or.inl rfl
      exact ⟨.cons h p, by simp; omega⟩
    | inr q =>
      obtain ⟨p, hp⟩ := original_short G q.1
      have h : (encode G).Adj (.inr (.inr q)) (.inl q.1) := rfl
      exact ⟨.cons h p, by simp; omega⟩

/-- Any two vertices have a walk of length at most six. -/
theorem short_between (G : SimpleGraph V) (x y : Vertex (GraphCone.cone G)) :
    ∃ p : (encode G).Walk x y, p.length ≤ 6 := by
  obtain ⟨p, hp⟩ := short_to_apex G x
  obtain ⟨q, hq⟩ := short_to_apex G y
  exact ⟨p.append q.reverse, by simp; omega⟩

end GraphIsoResearch.ConnectedBipartite
