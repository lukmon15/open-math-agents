import LiftAntipodes
import TrueTwinQuotient

namespace GraphIsoResearch.TwinFreeLift

open LiftOverlap LiftGeometry LiftAntipodes

/-- A graph has no open twins if equality of open-neighborhood membership
forces equality of vertices. -/
def OpenDistinct {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v, (∀ w, G.Adj u w ↔ G.Adj v w) → u = v

private theorem closed_eq_overlap_lower {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (eq : closedNeighbors G u = closedNeighbors G v) :
    G.degree u ≤ (overlap G u v).card + 1 := by
  let core := (G.neighborFinset u).erase v
  have hsub : core ⊆ overlap G u v := by
    intro z hz
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hz
    have hu := (G.mem_neighborFinset _ _).mp hmem
    have hv : z ∈ closedNeighbors G v :=
      eq ▸ (mem_closedNeighbors G u z).mpr (Or.inr hu)
    exact (mem_overlap _).mpr ⟨hu, ((mem_closedNeighbors G v z).mp hv).resolve_left hne⟩
  have hcard := Finset.card_le_card hsub
  have degree := G.card_neighborFinset_eq_degree u
  by_cases hv : v ∈ G.neighborFinset u
  · have h := Finset.card_erase_add_one hv
    change core.card + 1 = (G.neighborFinset u).card at h
    omega
  · have h : core = G.neighborFinset u := Finset.erase_eq_of_notMem hv
    rw [h, degree] at hcard
    omega

/-- With a sparse sign graph, the lift has no closed twins whenever the sign
graph has no open twins. Sparsity rules out equality across different sheets. -/
theorem closed_injective {N d : ℕ} (S : SimpleGraph (Fin N)) [DecidableRel S.Adj]
    (bound : ∀ u, S.degree u ≤ d) (large : 2*d+2 < N) (distinct : OpenDistinct S) :
    Function.Injective (closedNeighbors (lift S)) := by
  rintro ⟨u,a⟩ ⟨v,b⟩ eq
  by_cases hs : a = b
  · subst b
    exact Prod.ext (distinct u v ((same_sheet_twins_iff S u v a).mp eq)) rfl
  have h1 := closed_eq_overlap_lower (lift S) (u,a) (v,b) eq
  have h2 := opposite_sheet_bound S bound u v hs
  rw [lift_degree S] at h1
  omega

/-- Equality of closed neighborhoods is invariant under graph isomorphism. -/
theorem closed_injective_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H)
    (distinct : Function.Injective (closedNeighbors H)) :
    Function.Injective (closedNeighbors G) := by
  intro u v h
  apply e.injective
  apply distinct
  ext x
  obtain ⟨z,rfl⟩ := e.surjective x
  have mem (w : V) : e z ∈ closedNeighbors H (e w) ↔ z ∈ closedNeighbors G w := by
    rw [mem_closedNeighbors, mem_closedNeighbors, e.injective.eq_iff, e.map_rel_iff]
  rw [mem u, mem v, h]

/-- When no closed rows are identified, the number of quotient vertices is
exactly the input order. -/
theorem rowClass_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (distinct : Function.Injective (closedNeighbors G)) :
    Fintype.card (TrueTwinQuotient.RowClass G) = Fintype.card V := by
  change Fintype.card ↥(Finset.univ.image (SeparatorTwins.row G)) = _
  have h : Function.Injective (SeparatorTwins.row G) := distinct
  rw [Fintype.card_coe, Finset.card_image_of_injective _ h, Finset.card_univ]

/-- Every class has weight one when the row map is injective. -/
theorem rowClass_weight_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (distinct : Function.Injective (closedNeighbors G)) (c : TrueTwinQuotient.RowClass G) :
    TrueTwinQuotient.weight G c = 1 := by
  have h : Function.Injective (SeparatorTwins.row G) := distinct
  obtain ⟨v,_,hv⟩ := Finset.mem_image.mp c.property
  have eq : Finset.univ.filter (fun x => SeparatorTwins.row G x = c.val) = {v} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, ← hv]
    exact h.eq_iff
  rw [TrueTwinQuotient.weight, eq, Finset.card_singleton]

/-- The full row count is unchanged by using any enumeration on an
ordinary numbered vertex type. -/
theorem numbered_rowClass_card {N d : ℕ} (S : SimpleGraph (Fin N)) [DecidableRel S.Adj]
    (bound : ∀ u, S.degree u ≤ d) (large : 2*d+2 < N) (distinct : OpenDistinct S)
    (G : SimpleGraph (Fin (2*N))) [DecidableRel G.Adj] (e : G ≃g lift S) :
    Fintype.card (TrueTwinQuotient.RowClass G) = 2*N := by
  rw [rowClass_card G (closed_injective_iso e (closed_injective S bound large distinct))]
  exact Fintype.card_fin _

/-- An explicit numbering of the two-sheet lift with exactly twice the base order. -/
def numberedIso {N : ℕ} (S : SimpleGraph (Fin N)) :
    (lift S).comap
        (((Equiv.refl (Fin N)).prodCongr finTwoEquiv.symm).trans
          (finProdFinEquiv.trans (finCongr (Nat.mul_comm N 2)))).symm ≃g
      lift S :=
  SimpleGraph.Iso.comap _ _

end GraphIsoResearch.TwinFreeLift
