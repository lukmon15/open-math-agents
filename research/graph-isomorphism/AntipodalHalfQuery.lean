import LiftSheetDecoder

namespace GraphIsoResearch.AntipodalHalfQuery

open LiftAntipodes

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A matching of vertices to complementary closed neighborhoods. -/
structure Pairing where
  mate : V → V
  twice : Function.Involutive mate
  opposite : ∀ v, Opposite G v (mate v)

abbrev Half (r : V) := {x // x ∈ closedNeighbors G r}
abbrev subgraph (r : V) := LiftSheetDecoder.sheet G r

namespace Pairing

variable {G} (p : Pairing G)

private theorem flip_mem (r x : V) :
    p.mate x ∈ closedNeighbors G r ↔ x ∉ closedNeighbors G r := by
  have h := (opposite_block G (p.opposite r) (p.opposite x)).2.2
  tauto

def expand {r : V} (x : Half G r × Bool) : V :=
  if x.2 then p.mate x.1.val else x.1.val

def coordinates (r : V) : Half G r × Bool ≃ V where
  toFun := p.expand
  invFun x := if h : x ∈ closedNeighbors G r then (⟨x,h⟩,false)
    else (⟨p.mate x,(p.flip_mem r x).mpr h⟩,true)
  left_inv := by
    rintro ⟨⟨x,h⟩,b⟩
    cases b
    · simp [expand,h]
    · have hn : p.mate x ∉ closedNeighbors G r := fun he => (p.flip_mem r x).mp he h
      simp [expand,hn,p.twice x]
  right_inv := by
    intro x
    by_cases h : x ∈ closedNeighbors G r <;> simp [h,expand,p.twice x]

include p in
theorem half_order (r : V) : Fintype.card (Half G r) * 2 = Fintype.card V := by
  simpa only [Fintype.card_prod,Fintype.card_bool] using Fintype.card_congr (p.coordinates r)

private theorem lookup {r : V} (x y : Half G r × Bool) :
    p.expand y ∈ closedNeighbors G (p.expand x) ↔
      (x.2 = y.2 ↔ y.1.val ∈ closedNeighbors G x.1.val) := by
  obtain ⟨u,a⟩ := x
  obtain ⟨v,b⟩ := y
  obtain ⟨both,left,right⟩ := opposite_block G (p.opposite u.val) (p.opposite v.val)
  cases a <;> cases b <;> simp only [expand,Bool.false_eq_true,ite_false,ite_true,
    true_iff, false_iff, Bool.true_eq_false] <;> tauto

variable (H : SimpleGraph W) [DecidableRel H.Adj] (q : Pairing H)

/-- Any isomorphism of the induced halves extends across the chosen pairings.
The half isomorphism can send the root to any universal vertex of the other half. -/
def extend {r : V} {s : W} (e : subgraph G r ≃g subgraph H s) : G ≃g H where
  toEquiv := (p.coordinates r).symm.trans
    ((e.toEquiv.prodCongr (Equiv.refl Bool)).trans (q.coordinates s))
  map_rel_iff' := by
    intro x y
    obtain ⟨u,rfl⟩ := (p.coordinates r).surjective x
    obtain ⟨v,rfl⟩ := (p.coordinates r).surjective y
    let E := e.toEquiv.prodCongr (Equiv.refl Bool)
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    change H.Adj (q.expand (E u)) (q.expand (E v)) ↔ G.Adj (p.expand u) (p.expand v)
    by_cases h : u = v
    · subst v
      simp
    have hn : p.expand v ≠ p.expand u := fun eq => h ((p.coordinates r).injective eq).symm
    have hm : q.expand (E v) ≠ q.expand (E u) :=
      fun eq => h (E.injective ((q.coordinates s).injective eq)).symm
    have point : (E v).1.val ∈ closedNeighbors H (E u).1.val ↔
        v.1.val ∈ closedNeighbors G u.1.val := by
      rw [mem_closedNeighbors,mem_closedNeighbors]
      change ((e v.1).val = (e u.1).val ∨ (subgraph H s).Adj (e u.1) (e v.1)) ↔
        (v.1.val = u.1.val ∨ (subgraph G r).Adj u.1 v.1)
      rw [← Subtype.ext_iff, ← Subtype.ext_iff, e.injective.eq_iff,e.map_rel_iff]
    have hc := (q.lookup (E u) (E v)).trans ((iff_congr Iff.rfl point).trans (p.lookup u v).symm)
    simpa only [mem_closedNeighbors,hm,hn,false_or] using hc

include p q in
/-- Fix one source root. It suffices to compare its induced half with one
induced half for each possible target root, by ordinary graph isomorphism. -/
theorem correct (r : V) : Nonempty (G ≃g H) ↔ ∃ s : W, Nonempty (subgraph G r ≃g subgraph H s) := by
  constructor
  · rintro ⟨e⟩
    let f := LiftSheetDecoder.sheetSignIso e r
    refine ⟨e r, ⟨⟨f.toEquiv,?_⟩⟩⟩
    intro u v
    exact e.map_rel_iff
  · rintro ⟨s,⟨e⟩⟩
    exact ⟨p.extend H q e⟩

end Pairing

end GraphIsoResearch.AntipodalHalfQuery
