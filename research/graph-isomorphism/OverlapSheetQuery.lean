import CompleteLift
import Mathlib.Data.Finset.Sort
import Mathlib.Combinatorics.SimpleGraph.Maps

namespace GraphIsoResearch.OverlapSheetQuery

open LiftOverlap

variable {m N d : ℕ}

/-- Vertices whose common-neighbor count with the root is at least one quarter
of the input order. -/
def sheet (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (root : Fin m) :
    Finset (Fin m) :=
  Finset.univ.filter fun v => m/4 ≤ (overlap G root v).card

@[simp]
theorem mem_sheet (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (root v : Fin m) :
    v ∈ sheet G root ↔ m/4 ≤ (overlap G root v).card := by
  simp [sheet]

/-- Take the complement of the graph induced on the selected vertices. -/
def query (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (root : Fin m) :
    SimpleGraph (sheet G root) :=
  (G.induce (sheet G root : Set (Fin m)))ᶜ

/-- The same recovered graph ordered by the original vertex indices. -/
def numbered (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (root : Fin m) :
    SimpleGraph (Fin (sheet G root).card) :=
  (query G root).comap ((sheet G root).orderIsoOfFin rfl).toEquiv

variable {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
variable {S : SimpleGraph (Fin N)} [DecidableRel S.Adj]

/-- The threshold correctly recognizes the root sheet under any isomorphism
to the sparse signed lift. This includes the root itself. -/
theorem mem_sheet_iff (e : G ≃g lift S) (bound : ∀ u, S.degree u ≤ d)
    (large : 4*d+2 < N) (root v : Fin m) :
    v ∈ sheet G root ↔ (e v).2 = (e root).2 := by
  have order := Fintype.card_congr e.toEquiv
  simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at order
  have threshold : m/4 = N/2 := by omega
  rw [mem_sheet, threshold, ← overlap_card_congr e]
  rcases hr : e root with ⟨a,p⟩
  rcases hv : e v with ⟨b,q⟩
  change N/2 ≤ (overlap (lift S) (a,p) (b,q)).card ↔ q = p
  constructor
  · intro h
    by_contra hpq
    have hp : p ≠ q := Ne.symm hpq
    have hcross := opposite_sheet_bound S bound a b hp
    omega
  · intro hpq
    subst q
    have hsame := same_sheet_bound S bound a b p
    omega

private def sheetFiber (b : Bool) : {v : Fin N × Bool // v.2 = b} ≃ Fin N where
  toFun x := x.val.1
  invFun x := ⟨(x,b),rfl⟩
  left_inv x := Subtype.ext (Prod.ext rfl x.property.symm)
  right_inv _ := rfl

/-- The induced graph on the selected sheet is the complement of the sign graph. -/
def induced_iso (e : G ≃g lift S) (bound : ∀ u, S.degree u ≤ d)
    (large : 4*d+2 < N) (root : Fin m) : G.induce (sheet G root : Set (Fin m)) ≃g Sᶜ where
  toEquiv :=
    (e.toEquiv.subtypeEquiv (mem_sheet_iff e bound large root)).trans (sheetFiber (e root).2)
  map_rel_iff' := by
    intro a b
    have ha := (mem_sheet_iff e bound large root a.val).mp a.property
    have hb := (mem_sheet_iff e bound large root b.val).mp b.property
    change Sᶜ.Adj (e a.val).1 (e b.val).1 ↔ G.Adj a.val b.val
    rw [← e.map_rel_iff]
    change ((e a.val).1 ≠ (e b.val).1 ∧ ¬ S.Adj (e a.val).1 (e b.val).1) ↔
      ((e a.val).1 ≠ (e b.val).1 ∧ ((e a.val).2 ≠ (e b.val).2 ↔ S.Adj (e a.val).1 (e b.val).1))
    rw [ha, hb]
    simp

/-- Recover the sign graph, uniformly for every root and every numbering of
the input lift. -/
def query_iso (e : G ≃g lift S) (bound : ∀ u, S.degree u ≤ d)
    (large : 4*d+2 < N) (root : Fin m) : query G root ≃g S := by
  let f := induced_iso e bound large root
  refine ⟨f.toEquiv, ?_⟩
  intro a b
  change S.Adj (f a) (f b) ↔ (G.induce (sheet G root : Set (Fin m)))ᶜ.Adj a b
  change S.Adj (f a) (f b) ↔ (a ≠ b ∧ ¬ (G.induce (sheet G root : Set (Fin m))).Adj a b)
  rw [← f.map_rel_iff, SimpleGraph.compl_adj]
  by_cases h : a = b
  · subst b
    simp
  · have h' : f a ≠ f b := fun eq => h (f.injective eq)
    simp [h,h']

/-- The selected sheet has exactly the base order. -/
theorem sheet_card (e : G ≃g lift S) (bound : ∀ u, S.degree u ≤ d)
    (large : 4*d+2 < N) (root : Fin m) : (sheet G root).card = N := by
  simpa only [Fintype.card_coe, Fintype.card_fin] using
    Fintype.card_congr (query_iso e bound large root).toEquiv

/-- The numbered complement query also recovers the sign graph. -/
def numbered_iso (e : G ≃g lift S) (bound : ∀ u, S.degree u ≤ d)
    (large : 4*d+2 < N) (root : Fin m) : numbered G root ≃g S :=
  (SimpleGraph.Iso.comap _ _).trans (query_iso e bound large root)

section Complete

open OMA.S_wpc_graph_isomorphism_in_p LiftCancellation
open scoped Classical

/-- The same fixed threshold works on the official lift, even at its
tightest guaranteed overlap bound. -/
noncomputable def complete_numbered_iso (g : FiniteGraph) (root : Fin (CompleteLift.query g).n) :
    numbered (CompleteLift.query g).graph root ≃g
      signGraph (CompleteLift.inputCone g.graph) := by
  let S := signGraph (CompleteLift.inputCone g.graph)
  let e : (CompleteLift.query g).graph ≃g lift S := SimpleGraph.Iso.comap _ _
  refine numbered_iso e (d := g.n+1) ?_ (by omega) root
  intro x
  convert! sign_degree_le (CompleteLift.inputCone g.graph) x using 1
  congr 1
  exact Subsingleton.elim _ _

/-- The numbered query has the exact sign-graph order on a certified lift. -/
theorem complete_sheet_card (g : FiniteGraph) (root : Fin (CompleteLift.query g).n) :
    (sheet (CompleteLift.query g).graph root).card = 4*(g.n+1)+3 := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (complete_numbered_iso g root).toEquiv

end Complete

end GraphIsoResearch.OverlapSheetQuery
