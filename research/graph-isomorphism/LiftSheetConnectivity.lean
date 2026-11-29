import LiftOverlap
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace GraphIsoResearch.LiftConnectivity

open LiftOverlap

/-- The induced graph on the vertices left after deleting a finite set. -/
def deleteVertices {U : Type*} (G : SimpleGraph U) (D : Finset U) :
    SimpleGraph {u : U // u ∉ D} :=
  G.induce {u | u ∉ D}

/-- Relabeling commutes with deletion, transporting the deleted vertices. -/
def deletionIso {U U' : Type*} {G : SimpleGraph U} {H : SimpleGraph U'}
    (e : G ≃g H) (D : Finset U) :
    deleteVertices G D ≃g deleteVertices H (D.map e.toEquiv.toEmbedding) where
  toEquiv := e.toEquiv.subtypeEquiv (fun x => by
    change x ∉ D ↔ e x ∉ D.map e.toEquiv.toEmbedding
    simp only [Finset.mem_map]
    exact not_congr ⟨fun h => ⟨x,h,rfl⟩, fun ⟨y,h,eq⟩ =>
      e.injective eq ▸ h⟩)
  map_rel_iff' := by exact e.map_rel_iff

section Sheet

variable {U : Type*} [Fintype U] [DecidableEq U]
variable (G : SimpleGraph (U × Bool)) [DecidableRel G.Adj]
variable (D : Finset (U × Bool))

/-- If common neighbors outnumber the deletions, vertices in the same sheet
are joined by surviving walks of length two. -/
theorem same_sheet_after_deletion
    (enough : ∀ (a b : U) (s : Bool), D.card < (overlap G (a,s) (b,s)).card)
    (u v : {x : U × Bool // x ∉ D}) (same : u.val.2 = v.val.2) :
    ∃ q : (deleteVertices G D).Walk u v, q.length = 2 := by
  have hg : D.card < (overlap G u.val v.val).card := by
    obtain ⟨⟨a,s⟩,ha⟩ := u
    obtain ⟨⟨b,t⟩,hb⟩ := v
    change s = t at same
    subst t
    exact enough a b s
  have hcard := Finset.le_card_sdiff D (overlap G u.val v.val)
  obtain ⟨w, hw⟩ := Finset.card_pos.mp
    (show 0 < ((overlap G u.val v.val) \ D).card by omega)
  obtain ⟨hw, hD⟩ := Finset.mem_sdiff.mp hw
  obtain ⟨hu,hv⟩ := (mem_overlap G).mp hw
  let q : {x : U × Bool // x ∉ D} := ⟨w,hD⟩
  have h₁ : (deleteVertices G D).Adj u q := hu
  have h₂ : (deleteVertices G D).Adj q v := hv.symm
  exact ⟨.cons h₁ h₂.toWalk, rfl⟩

/-- A surviving crossing extends same-sheet reachability to the whole graph. -/
theorem connected_of_surviving_cross
    (enough : ∀ (a b : U) (s : Bool), D.card < (overlap G (a,s) (b,s)).card)
    {x y : U} (hx : (x,false) ∉ D) (hy : (y,true) ∉ D)
    (cross : G.Adj (x,false) (y,true)) : (deleteVertices G D).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  let a : {z : U × Bool // z ∉ D} := ⟨(x,false),hx⟩
  let b : {z : U × Bool // z ∉ D} := ⟨(y,true),hy⟩
  have edge : (deleteVertices G D).Adj a b := cross
  refine ⟨a, ?_⟩
  rintro ⟨⟨z,s⟩,hz⟩
  cases s with
  | false =>
    obtain ⟨p,_⟩ := same_sheet_after_deletion G D enough a ⟨(z,false),hz⟩ rfl
    exact ⟨p⟩
  | true =>
    obtain ⟨p,_⟩ := same_sheet_after_deletion G D enough b ⟨(z,true),hz⟩ rfl
    exact ⟨.cons edge p⟩

/-- An indexed family of disjoint crossings survives fewer deletions than
there are crossings. The endpoint injections may differ between the sheets. -/
theorem connected_of_cross_matching {I : Type*} [Fintype I]
    (enough : ∀ (a b : U) (s : Bool), D.card < (overlap G (a,s) (b,s)).card)
    (a b : I ↪ U) (cross : ∀ i, G.Adj (a i,false) (b i,true))
    (few : D.card < Fintype.card I) : (deleteVertices G D).Connected := by
  classical
  by_cases h : ∃ i, (a i,false) ∉ D ∧ (b i,true) ∉ D
  · obtain ⟨i,hi,hj⟩ := h
    exact connected_of_surviving_cross G D enough hi hj (cross i)
  let pick (i : I) := if (a i,false) ∈ D then (a i,false) else (b i,true)
  have hmem (i : I) : pick i ∈ D := by
    by_cases ha : (a i,false) ∈ D
    · simp [pick,ha]
    · have hb : (b i,true) ∈ D := by
        by_contra hb
        exact h ⟨i,ha,hb⟩
      simpa [pick,ha] using hb
  have hinj : Function.Injective pick := by
    intro i j hp
    by_cases hi : (a i,false) ∈ D <;> by_cases hj : (a j,false) ∈ D <;>
      simp_all [pick]
  have hc := Finset.card_le_card_of_injOn pick (s := Finset.univ) (t := D)
    (fun i _ => hmem i) hinj.injOn
  rw [Finset.card_univ] at hc
  omega

end Sheet

end GraphIsoResearch.LiftConnectivity
