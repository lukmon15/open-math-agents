import BipartiteMatching
import BipartiteBalance
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace GraphIsoResearch.BipartiteCrown

open GraphIsomorphismResearch.BipartiteMatching

def relabel {L R : Type*} (e : L ≃ R) : crown L ≃g crown R where
  toEquiv := Equiv.sumCongr e e
  map_rel_iff' := by
    intro x y
    cases x <;> cases y <;> simp [crown, e.injective.eq_iff]

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

open scoped Classical in
theorem split (conn : G.Connected) (half : ∀ x, 2 * (G.degree x + 1) = Fintype.card V)
    (bip : G.IsBipartite) :
    Nonempty (crown (Fin (Fintype.card V / 2)) ≃g G) := by
  classical
  obtain ⟨c⟩ := bip
  let L := {x : V // c x = 0}
  let R := {x : V // ¬ c x = 0}
  let e : L ⊕ R ≃ V := Equiv.sumCompl (fun x => c x = 0)
  let B := SimpleGraph.comap e G
  let f : B ≃g G := SimpleGraph.Iso.comap e G
  have noL (x y : L) : ¬ B.Adj (.inl x) (.inl y) := fun h =>
    c.valid (show G.Adj x.val y.val from h) (x.property.trans y.property.symm)
  have noR (x y : R) : ¬ B.Adj (.inr x) (.inr y) := by
    intro h
    apply c.valid (show G.Adj x.val y.val from h)
    have hx := x.property
    have hy := y.property
    omega
  have equalDegree (x) : B.degree x = G.degree (f x) := by
    rw [← B.card_neighborSet_eq_degree, ← G.card_neighborSet_eq_degree]
    exact Fintype.card_congr (f.toEquiv.subtypeEquiv (fun y => f.map_rel_iff.symm))
  have reg (x) : 2 * (B.degree x + 1) = Fintype.card (L ⊕ R) := by
    rw [equalDegree, half, Fintype.card_congr e]
  obtain ⟨x⟩ := conn.nonempty
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by have := half x; omega)
  have pos (y) : 0 < B.degree y := by
    rw [equalDegree, G.degree_pos]
    obtain ⟨z,h⟩ := conn.preconnected.exists_adj_of_nontrivial (f y)
    exact fun isolated => isolated z h
  have hasLeft : Nonempty L := by
    cases e.symm x with
    | inl l => exact ⟨l⟩
    | inr r =>
      have cb := f.connected_iff.mpr conn
      have : Nontrivial (L ⊕ R) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_congr e]; have := half x; omega)
      obtain ⟨z, hz⟩ := cb.preconnected.exists_adj_of_nontrivial (.inr r)
      cases z with
      | inl l => exact ⟨l⟩
      | inr s => exact (noR r s hz).elim
  obtain ⟨l⟩ := hasLeft
  obtain ⟨left,right⟩ := BipartiteBalance.unique_nonneighbors B noL noR l (pos (.inl l)) reg
  let iso := (crownIso B left right noL noR).trans f
  have card := Fintype.card_congr iso.toEquiv
  simp only [Fintype.card_sum] at card
  let labels : Fin (Fintype.card V / 2) ≃ L := Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin]; omega)
  exact ⟨(relabel labels).trans iso⟩

open scoped Classical in
theorem iso_iff_order {W : Type*} [Fintype W] (H : SimpleGraph W)
    (cg : G.Connected) (ch : H.Connected)
    (dg : ∀ x, 2 * (G.degree x + 1) = Fintype.card V)
    (dh : ∀ y, 2 * (H.degree y + 1) = Fintype.card W)
    (bg : G.IsBipartite) (bh : H.IsBipartite) :
    Nonempty (G ≃g H) ↔ Fintype.card V = Fintype.card W := by
  constructor
  · exact fun ⟨e⟩ => e.card_eq
  · intro size
    obtain ⟨g⟩ := split G cg dg bg
    obtain ⟨h⟩ := split H ch dh bh
    exact ⟨(g.symm.trans (relabel (finCongr (by rw [size])))).trans h⟩

end GraphIsoResearch.BipartiteCrown
