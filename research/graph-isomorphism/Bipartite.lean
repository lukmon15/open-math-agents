import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Tactic

/-! A bipartite encoding that preserves and reflects simple graph isomorphism.
Each ordered edge gives an incidence vertex. Three private leaves distinguish
original vertices even when their degree in the input graph is small. -/

namespace GraphIsoResearch.Incidence

variable {V W : Type*}

abbrev Edge (G : SimpleGraph V) := {p : V × V // G.Adj p.1 p.2}
abbrev Witness (G : SimpleGraph V) := Edge G ⊕ (V × Fin 3)
abbrev Vertex (G : SimpleGraph V) := V ⊕ Witness G

theorem vertex_count_le (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    Fintype.card (Vertex G) ≤ Fintype.card V ^ 2 + 4 * Fintype.card V := by
  have h := Fintype.card_le_of_injective (Subtype.val : Edge G → V × V) Subtype.val_injective
  simp only [Fintype.card_prod] at h
  simp only [Vertex, Witness, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  nlinarith

def incident (G : SimpleGraph V) (v : V) : Witness G → Prop
  | .inl e => v = e.val.1 ∨ v = e.val.2
  | .inr p => v = p.1

def graph (G : SimpleGraph V) : SimpleGraph (Vertex G) where
  Adj
    | .inl v, .inr w | .inr w, .inl v => incident G v w
    | _, _ => False
  symm := ⟨by rintro (a|a) (b|b) h <;> exact h⟩
  loopless := ⟨by rintro (x|x) <;> simp⟩

theorem bipartition (G : SimpleGraph V) :
    ∃ color : Vertex G → Bool, ∀ x y, (graph G).Adj x y → color x ≠ color y := by
  refine ⟨Sum.elim (fun _ => false) (fun _ => true), ?_⟩
  rintro (x|x) (y|y) h <;> simp_all [graph]

def Original {X : Type*} (B : SimpleGraph X) (x : X) : Prop :=
  ∃ a b c, B.Adj x a ∧ B.Adj x b ∧ B.Adj x c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

theorem original_inl (G : SimpleGraph V) (v : V) : Original (graph G) (.inl v) := by
  refine ⟨.inr (.inr (v, 0)), .inr (.inr (v, 1)), .inr (.inr (v, 2)), ?_⟩
  simp [graph, incident]

private theorem neighbor_cases (G : SimpleGraph V) (w : Witness G) :
    ∃ u v : V, ∀ x, (graph G).Adj (.inr w) x → x = .inl u ∨ x = .inl v := by
  cases w with
  | inl e =>
    refine ⟨e.val.1, e.val.2, ?_⟩
    rintro (x|x) h
    · simpa [graph, incident] using h
    · exact h.elim
  | inr p =>
    refine ⟨p.1, p.1, ?_⟩
    rintro (x|x) h
    · simpa [graph, incident] using h
    · exact h.elim

theorem not_original_inr (G : SimpleGraph V) (w : Witness G) :
    ¬ Original (graph G) (.inr w) := by
  rintro ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩
  obtain ⟨u,v,h⟩ := neighbor_cases G w
  rcases h a ha with h₁|h₁ <;> rcases h b hb with h₂|h₂ <;>
    rcases h c hc with h₃|h₃ <;> grind

theorem original_map {A : SimpleGraph V} {B : SimpleGraph W} (e : A ≃g B)
    {v : V} (h : Original A v) : Original B (e v) := by
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := h
  exact ⟨e a, e b, e c, e.map_rel_iff.mpr ha, e.map_rel_iff.mpr hb, e.map_rel_iff.mpr hc,
    e.injective.ne hab, e.injective.ne hac, e.injective.ne hbc⟩

theorem adj_iff_common (G : SimpleGraph V) (u v : V) :
    G.Adj u v ↔ u ≠ v ∧ ∃ w, (graph G).Adj (.inl u) w ∧ (graph G).Adj (.inl v) w := by
  constructor
  · intro h
    exact ⟨h.ne, .inr (.inl ⟨(u,v), h⟩), Or.inl rfl, Or.inr rfl⟩
  · rintro ⟨hne, (x|e|p), hu, hv⟩
    · exact False.elim hu
    · change u = e.val.1 ∨ u = e.val.2 at hu
      change v = e.val.1 ∨ v = e.val.2 at hv
      rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;>
        first | exact (hne rfl).elim | exact e.property | exact e.property.symm
    · change u = p.1 at hu
      change v = p.1 at hv
      exact (hne (hu.trans hv.symm)).elim

variable {G : SimpleGraph V} {H : SimpleGraph W}

def edgeEquiv (f : G ≃g H) : Edge G ≃ Edge H where
  toFun e := ⟨(f e.val.1, f e.val.2), f.map_rel_iff.mpr e.property⟩
  invFun e := ⟨(f.symm e.val.1, f.symm e.val.2), f.symm.map_rel_iff.mpr e.property⟩
  left_inv := by rintro ⟨⟨u,v⟩,h⟩; simp
  right_inv := by rintro ⟨⟨u,v⟩,h⟩; simp

def lift (f : G ≃g H) : graph G ≃g graph H where
  toEquiv := f.toEquiv.sumCongr ((edgeEquiv f).sumCongr
    (f.toEquiv.prodCongr (Equiv.refl (Fin 3))))
  map_rel_iff' := by
    rintro (u|e|p) (v|d|q) <;> simp [graph, incident, edgeEquiv]

private theorem exists_image (f : graph G ≃g graph H) (v : V) :
    ∃ w : W, f (.inl v) = .inl w := by
  have h := original_map f (original_inl G v)
  cases hval : f (.inl v) with
  | inl w => exact ⟨w, rfl⟩
  | inr w => exact (not_original_inr H w (hval ▸ h)).elim

noncomputable def restrictVertices (f : graph G ≃g graph H) : V ≃ W where
  toFun v := (exists_image f v).choose
  invFun w := (exists_image f.symm w).choose
  left_inv v := by
    apply Sum.inl.inj (β := Witness G)
    rw [← (exists_image f.symm _).choose_spec, ← (exists_image f v).choose_spec]
    simp
  right_inv w := by
    apply Sum.inl.inj (β := Witness H)
    rw [← (exists_image f _).choose_spec, ← (exists_image f.symm w).choose_spec]
    simp

noncomputable def descend (f : graph G ≃g graph H) : G ≃g H where
  toEquiv := restrictVertices f
  map_rel_iff' := by
    intro u v
    rw [adj_iff_common, adj_iff_common, (restrictVertices f).injective.ne_iff]
    apply and_congr_right
    intro _
    have hu : f (.inl u) = .inl (restrictVertices f u) := (exists_image f u).choose_spec
    have hv : f (.inl v) = .inl (restrictVertices f v) := (exists_image f v).choose_spec
    rw [← hu, ← hv]
    constructor
    · rintro ⟨w, hw, hw'⟩
      obtain ⟨x,rfl⟩ := f.surjective w
      exact ⟨x, f.map_rel_iff.mp hw, f.map_rel_iff.mp hw'⟩
    · rintro ⟨w, hw, hw'⟩
      exact ⟨f w, f.map_rel_iff.mpr hw, f.map_rel_iff.mpr hw'⟩

theorem isomorphic_iff : Nonempty (G ≃g H) ↔ Nonempty (graph G ≃g graph H) :=
  ⟨Nonempty.map lift, Nonempty.map descend⟩

end GraphIsoResearch.Incidence
