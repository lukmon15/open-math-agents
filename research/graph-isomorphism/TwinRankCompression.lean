import TwinExpansion
import TwinWeightRanks

namespace GraphIsoResearch.TwinRankCompression

open TrueTwinQuotient TwinWeightRanks
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem row_surj : Function.Surjective (rowClass G) := by
  intro c
  obtain ⟨v,_,eq⟩ := Finset.mem_image.mp c.property
  exact ⟨v,Subtype.ext eq⟩

private theorem symmetric {a b : RowClass G} (h : linked G a b) : linked G b a := by
  obtain ⟨x,rfl⟩ := row_surj G a
  obtain ⟨y,rfl⟩ := row_surj G b
  rwa [linked_rows,eq_comm,G.adj_comm,← linked_rows] at h

private theorem reflexive (a : RowClass G) : linked G a a := by
  obtain ⟨x,rfl⟩ := row_surj G a
  exact (linked_rows _ _ _).mpr (Or.inl rfl)

private theorem separate (a b : RowClass G) (same : ∀ c, linked G a c ↔ linked G b c) : a = b := by
  obtain ⟨x,rfl⟩ := row_surj G a
  obtain ⟨y,rfl⟩ := row_surj G b
  apply (rowClass_eq_iff G x y).mpr
  intro z
  simpa only [linked_rows] using same (rowClass G z)

/-- Replace absolute class multiplicities by their one-based ranks. -/
def copies (a : RowClass G) := rank (weight G) (weight G a)
abbrev Vertex := TwinExpansion.Vertex (copies G)
def graph : SimpleGraph (Vertex G) := TwinExpansion.graph (linked G) (symmetric G) (copies G)
instance : DecidableRel (graph G).Adj :=
  inferInstanceAs (DecidableRel (TwinExpansion.graph (linked G) (symmetric G) (copies G)).Adj)

noncomputable def cells : RowClass G ≃ RowClass (graph G) :=
  TwinExpansion.cells (linked G) (symmetric G) (copies G) (reflexive G) (separate G)
    (rank_pos _)

theorem weight_cells (a : RowClass G) : weight (graph G) (cells G a) = copies G a :=
  TwinExpansion.weight_cell (linked G) (symmetric G) (copies G) (reflexive G) (separate G)
    (rank_pos _) a

theorem linked_cells (a b : RowClass G) :
    linked (graph G) (cells G a) (cells G b) ↔ linked G a b :=
  TwinExpansion.linked_cell (linked G) (symmetric G) (copies G) (reflexive G)
    (rank_pos _) a b

theorem order : Fintype.card (Vertex G) = ∑ a, copies G a := by
  simp [Vertex,TwinExpansion.Vertex,Fintype.card_sigma]

theorem total_weight : (∑ a, weight G a) = Fintype.card V := by
  classical
  simp_rw [weight_eq_card]
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv (rowClass G))

theorem positive (a : RowClass G) : 0 < weight G a := by
  obtain ⟨x,hx⟩ := row_surj G a
  exact Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrArg Subtype.val hx⟩⟩

theorem order_le : Fintype.card (Vertex G) ≤ Fintype.card V := by
  rw [order,← total_weight G]
  exact Finset.sum_le_sum fun a _ => rank_le_weight (weight G) (positive G) (weight G a)

variable (H : SimpleGraph W) [DecidableRel H.Adj]

private theorem spectrum_of_iso (f : G ≃g H) : observed (weight G) = observed (weight H) := by
  ext t
  simp only [observed,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨inducedRows G H f a,(inducedRows_weight G H f a).symm⟩
  · rintro ⟨b,rfl⟩
    obtain ⟨a,rfl⟩ := (inducedRows G H f).surjective b
    exact ⟨a,inducedRows_weight G H f a⟩

/-- Verify spectra and pass one smaller, ordinary uncolored GI instance.
The reverse implication recovers the original multiplicities from their ranks. -/
theorem correct : Nonempty (G ≃g H) ↔
    observed (weight G) = observed (weight H) ∧ Nonempty (graph G ≃g graph H) := by
  constructor
  · rintro ⟨f⟩
    have spectrum := spectrum_of_iso G H f
    let e := inducedRows G H f
    have sz (c : RowClass G) : copies G c = copies H (e c) :=
      (rank_eq_iff_of_observed_eq _ _ spectrum c (e c)).mpr (inducedRows_weight G H f c)
    let forward : Vertex G ≃ Vertex H := Equiv.sigmaCongr e (fun c => finCongr (sz c))
    refine ⟨spectrum,⟨⟨forward,?_⟩⟩⟩
    intro u v
    change (forward u ≠ forward v ∧ linked H (e u.1) (e v.1)) ↔
      (u ≠ v ∧ linked G u.1 v.1)
    exact and_congr forward.injective.ne_iff (inducedRows_linked G H f _ _).symm
  · rintro ⟨spec,⟨f⟩⟩
    obtain ⟨m,hw,hl⟩ := (row_iso_iff (graph G) (graph H)).mp ⟨f⟩
    let e := (cells G).trans (m.trans (cells H).symm)
    have key (c : RowClass G) : cells H (e c) = m (cells G c) := (cells H).apply_symm_apply _
    apply (row_iso_iff G H).mpr
    refine ⟨e,?_,?_⟩
    · intro c
      apply (rank_eq_iff_of_observed_eq _ _ spec c (e c)).mp
      change copies G c = copies H (e c)
      rw [← weight_cells, ← weight_cells, key,hw]
    · intro a b
      rw [← linked_cells G, ← linked_cells H, key,key,hl]

end GraphIsoResearch.TwinRankCompression
