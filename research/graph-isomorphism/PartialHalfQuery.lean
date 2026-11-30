import AntipodalHalfQuery

namespace GraphIsoResearch.PartialHalfQuery

open LiftAntipodes

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Complementary closed rows are required only on the marked vertices. -/
structure System where
  marked : V → Bool
  mate : V → V
  twice : Function.Involutive mate
  stable : ∀ u, marked (mate u) = marked u
  opposite : ∀ u, marked u = true → Opposite G u (mate u)

namespace System

variable {G} (P : System G)

def Keep (r x : V) := P.marked x = false ∨ x ∈ closedNeighbors G r
instance (r x : V) : Decidable (P.Keep r x) := inferInstanceAs (Decidable (_ ∨ _))

abbrev Kept (r : V) := {x // P.Keep r x}
abbrev Second (r : V) := {x : P.Kept r // P.marked x.val = true}
abbrev Slice (r : V) := G.comap (Subtype.val : P.Kept r → V)
abbrev Code (r : V) := P.Kept r ⊕ P.Second r

private theorem mem_swap (r x : V) (h : P.marked x = true) :
    P.mate x ∈ closedNeighbors G r ↔ x ∉ closedNeighbors G r := by
  have opposite := P.opposite x h r
  simp only [mem_closedNeighbors] at opposite ⊢
  rw [G.adj_comm r (P.mate x),G.adj_comm r x]
  tauto

private theorem not_kept_mate (r : V) (x : P.Second r) : ¬ P.Keep r (P.mate x.val.val) := by
  have mark := x.property
  have hr : x.val.val ∈ closedNeighbors G r := x.val.property.resolve_left (by simp [mark])
  have hm := (P.stable x.val.val).trans mark
  intro h
  rcases h with eq | mem
  · simp [hm] at eq
  · exact (P.mem_swap r _ mark).mp mem hr

private theorem omitted (r x : V) (h : ¬ P.Keep r x) :
    P.Keep r (P.mate x) ∧ P.marked (P.mate x) = true := by
  have m : P.marked x = true := by
    cases eq : P.marked x with
    | false => exact (h (Or.inl eq)).elim
    | true => rfl
  exact ⟨Or.inr ((P.mem_swap r x m).mpr (fun e => h (Or.inr e))), (P.stable x).trans m⟩

def expand {r : V} : P.Code r → V
  | .inl x => x.val
  | .inr x => P.mate x.val.val

def coordinates (r : V) : P.Code r ≃ V where
  toFun := P.expand
  invFun v := if h : P.Keep r v then .inl ⟨v,h⟩
    else .inr ⟨⟨P.mate v,(P.omitted r v h).1⟩,(P.omitted r v h).2⟩
  right_inv x := by by_cases h : P.Keep r x <;> simp [h,expand,P.twice x]
  left_inv x := by
    cases x with
    | inl v => simp [expand,v.property]
    | inr v => simp [expand,P.not_kept_mate r v,P.twice v.val.val]

/-- Retained representatives plus all exceptional vertices, with one bit per vertex. -/
def rep {r : V} : P.Code r → P.Kept r := Sum.elim id Subtype.val

def flipped {r : V} : P.Code r → Bool := Sum.elim (fun _ => false) (fun _ => true)

private theorem lookup {r : V} (x y : P.Code r) :
    P.expand y ∈ closedNeighbors G (P.expand x) ↔
    (P.flipped x = P.flipped y ↔ (P.rep y).val ∈ closedNeighbors G (P.rep x).val) := by
  cases x with
  | inl u =>
    cases y with
    | inl v => simp [expand,flipped,rep]
    | inr v => simpa [expand,flipped,rep] using P.mem_swap u.val v.val.val v.property
  | inr u =>
    cases y with
    | inl v =>
      have h := P.opposite u.val.val u.property v.val
      simp only [expand,flipped,rep,Sum.elim_inl,Sum.elim_inr,Bool.true_eq_false,false_iff,id_eq]
      tauto
    | inr v =>
      have h := (opposite_block G (P.opposite u.val.val u.property) (P.opposite v.val.val v.property)).1
      simpa [expand,flipped,rep] using h.symm

variable {H : SimpleGraph W} [DecidableRel H.Adj] (Q : System H)

def extend {r : V} {s : W} (e : P.Slice r ≃g Q.Slice s)
    (color : ∀ u, Q.marked (e u).val = P.marked u.val) : G ≃g H := by
  let f : P.Second r ≃ Q.Second s := e.toEquiv.subtypeEquiv (fun x => by rw [← color x]; rfl)
  let E := e.toEquiv.sumCongr f
  have flip (x) : Q.flipped (E x) = P.flipped x := by cases x <;> rfl
  have base (x) : Q.rep (E x) = e (P.rep x) := by cases x <;> rfl
  refine ⟨(P.coordinates r).symm.trans (E.trans (Q.coordinates s)),?_⟩
  intro a b
  obtain ⟨x,rfl⟩ := (P.coordinates r).surjective a
  obtain ⟨y,rfl⟩ := (P.coordinates r).surjective b
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  change H.Adj (Q.expand (E x)) (Q.expand (E y)) ↔ G.Adj (P.expand x) (P.expand y)
  by_cases h : x = y
  · subst y
    simp
  have ne : P.expand y ≠ P.expand x := fun hh => h ((P.coordinates r).injective hh).symm
  have ne' : Q.expand (E y) ≠ Q.expand (E x) := fun hh => h (E.injective ((Q.coordinates s).injective hh)).symm
  have rows : (Q.rep (E y)).val ∈ closedNeighbors H (Q.rep (E x)).val ↔
      (P.rep y).val ∈ closedNeighbors G (P.rep x).val := by
    rw [base,base,mem_closedNeighbors,mem_closedNeighbors]
    exact or_congr (Subtype.ext_iff.symm.trans (e.injective.eq_iff.trans Subtype.ext_iff))
      (show (Q.Slice s).Adj (e (P.rep x)) (e (P.rep y)) ↔ _ from e.map_rel_iff)
  have hc := (Q.lookup (E x) (E y)).trans ((iff_congr (by rw [flip,flip]) rows).trans (P.lookup x y).symm)
  simpa only [mem_closedNeighbors,ne,ne',false_or] using hc

theorem correct_at_color (invariant : ∀ (e : G ≃g H) x, Q.marked (e x) = P.marked x) (r : V) :
    Nonempty (G ≃g H) ↔ ∃ s : W, Q.marked s = P.marked r ∧
      ∃ f : P.Slice r ≃g Q.Slice s, ∀ u, Q.marked (f u).val = P.marked u.val := by
  constructor
  · rintro ⟨e⟩
    let f : P.Kept r ≃ Q.Kept (e r) := e.toEquiv.subtypeEquiv (fun x => by
      change P.Keep r x ↔ Q.Keep (e r) (e x)
      simp only [Keep,invariant e,mem_closedNeighbors,e.injective.eq_iff,e.map_rel_iff])
    exact ⟨e r,invariant e r,⟨f,fun {_ _} => e.map_rel_iff⟩,fun x => invariant e x.val⟩
  · rintro ⟨s,_,f,h⟩
    exact ⟨P.extend Q f h⟩

end System
end GraphIsoResearch.PartialHalfQuery
