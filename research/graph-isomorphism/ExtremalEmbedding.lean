import InflationCancellation
import ExteriorInflationSize
import PaddedCliqueConditions

namespace GraphIsoResearch.ExtremalEmbedding

open SparseExteriorPadding ExteriorInflation InflationCancellation PaddedCliqueConditions

variable {V W : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The fourth cone guarantees three isolated matching edges even for empty input. -/
def padding : ℕ := G.edgeFinset.card + 3 * Fintype.card V + 3

abbrev Base := Vert (Option V) (padding G)
abbrev baseGraph : SimpleGraph (Base G) := padded (GraphCone.cone G) (padding G)
abbrev Vertex := Copies (baseGraph G) ⊕ Base G
abbrev graph : SimpleGraph (Vertex G) := inflate (baseGraph G)

omit [DecidableEq V] in
theorem three : 3 ≤ padding G := by unfold padding; omega

omit [DecidableEq V] in
theorem positive (u : Base G) : 0 < (baseGraph G).degree u := by
  classical
  apply ((baseGraph G).degree_pos u).mpr
  intro isolated
  cases u with
  | inl x =>
    obtain ⟨a,_,_,ha,_⟩ := core_two_neighbors (GraphCone.cone G) x
    exact isolated (.inl a) ha
  | inr x =>
    obtain ⟨y,hy,_⟩ := matching_unique (padding G) x
    exact isolated (.inr y) hy

theorem edge_count : (baseGraph G).edgeFinset.card + 1 = Fintype.card (Base G) := by
  change ((tripleCone (GraphCone.cone G)) ⊕g matching (padding G)).edgeFinset.card + 1 = _
  rw [sum_edges, matching_edges]
  unfold tripleCone
  repeat rw [cone_edges]
  have card (t : ℕ) : Fintype.card (Vert (Option V) t) = Fintype.card V + 4 + 2*t := by
    simp only [Vert, Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
      Fintype.card_option]
    omega
  rw [card]
  simp only [Fintype.card_option, padding]
  omega

theorem bound (v : Base G) : (baseGraph G).degree v < Fintype.card (Copies (baseGraph G)) := by
  rw [copies_card _ (positive G) (edge_count G)]
  exact degree_lt (GraphCone.cone G) (padding G) (three G) v

omit [DecidableEq V] in
theorem connected : (graph G).Connected :=
  connected_of_compl_connected _ (complement_connected _ _ (by have := three G; omega))

theorem walks (u v : Vertex G) : ∃ p : (graph G).Walk u v, p.length ≤ 3 :=
  short_walks _ (positive G) (edge_count G)
    (complement_connected _ _ (by have := three G; omega)) u v

theorem exact_order : Fintype.card (Vertex G) = 4*G.edgeFinset.card + 14*Fintype.card V + 18 :=
  ExteriorInflationSize.four_cone_order G rfl (positive G) (edge_count G)

theorem order_bound : Fintype.card (Vertex G) ≤ 2*(Fintype.card V+3)^2 :=
  ExteriorInflationSize.four_cone_order_bound G rfl (positive G) (edge_count G)

instance : DecidableRel (graph G).Adj :=
  ExteriorInflation.instDecidableRelSumCopiesAdjInflateOfDecidableEq (baseGraph G)

theorem clique_degree (u : Vertex G) : (graph G).degree u = (inside (baseGraph G)).card := by
  have h := regular _ (positive G) (edge_count G) u
  rw [inside_card, copies_card _ (positive G) (edge_count G)]
  exact h

theorem unique (T : Finset (Vertex G)) (clique : (graph G).IsClique T)
    (size : (inside (baseGraph G)).card ≤ T.card) : T = inside (baseGraph G) :=
  unique_large _ (pairs _ (three G)) (paired _ _ (three G)) (bound G)
    (positive G) (edge_count G) T clique (by simpa using size)

variable [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]

theorem correct : Nonempty (graph G ≃g graph H) ↔ Nonempty (G ≃g H) := by
  rw [show Nonempty (graph G ≃g graph H) ↔ Nonempty (baseGraph G ≃g baseGraph H) from
    inflate_iso_iff _ _ (positive G) (positive H) (edge_count G) (edge_count H)
      (pairs _ (three G)) (pairs _ (three H)) (paired _ _ (three H)) (bound H)]
  constructor
  · rintro ⟨f⟩
    exact (GraphCone.cone_iso_iff G H).mp (cancel f)
  · rintro ⟨f⟩
    have ht : padding G = padding H := by unfold padding; rw [f.card_edgeFinset_eq, f.card_eq]
    have build (t s : ℕ) (eq : t=s) :
        Nonempty (padded (GraphCone.cone G) t ≃g padded (GraphCone.cone H) s) := by
      subst s
      exact (iso_iff _ _ _).mpr ⟨GraphCone.coneIso f⟩
    exact build _ _ ht

end GraphIsoResearch.ExtremalEmbedding
