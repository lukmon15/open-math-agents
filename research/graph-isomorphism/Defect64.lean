import RobustTwinFreeNonLift
import PartialAntipodes
import Mathlib.Data.Fin.VecNotation

namespace GraphIsoResearch.Defect64

open LiftOverlap LiftGeometry LiftAntipodes
open RobustTwinFreeNonLift (graph modified numbering)

/-- An intrinsic defect is the absence of a complementary closed neighborhood. -/
def Defective {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : Prop :=
  ¬ ∃ y, Opposite G x y

theorem opposite_iso_iff {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (x y : V) :
    Opposite G x y ↔ Opposite H (e x) (e y) := by
  have mem (u z : V) : e z ∈ closedNeighbors H (e u) ↔ z ∈ closedNeighbors G u := by
    rw [mem_closedNeighbors, mem_closedNeighbors, e.injective.eq_iff, e.map_rel_iff]
  constructor
  · intro h w
    obtain ⟨z,rfl⟩ := e.surjective w
    rw [mem x z, mem y z]
    exact h z
  · intro h z
    have hz := h (e z)
    rwa [mem x z, mem y z] at hz

theorem defective_iso_iff {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (x : V) :
    Defective G x ↔ Defective H (e x) := by
  apply not_congr
  constructor
  · rintro ⟨v,h⟩
    exact ⟨e v, (opposite_iso_iff e x v).mp h⟩
  · rintro ⟨w,h⟩
    obtain ⟨v,rfl⟩ := e.surjective w
    exact ⟨v, (opposite_iso_iff e x v).mpr h⟩

private abbrev S := RobustTwinBlocks.sign 2
private def oldGraph : SimpleGraph (Fin 64) := (lift S).comap numbering

private instance : DecidableRel oldGraph.Adj := fun x y =>
  inferInstanceAs (Decidable ((lift S).Adj (numbering x) (numbering y)))

private def oldIso : oldGraph ≃g lift S := SimpleGraph.Iso.comap numbering _

private theorem untouched (x y : Fin 64) (hx : 4 ≤ x.val) :
    graph.Adj x y ↔ oldGraph.Adj x y := by
  let u := numbering x
  let v := numbering y
  have hu : 2 ≤ u.1.val := by
    change 2 ≤ x.val/2
    omega
  have h₀ : u.1 ≠ 0 := by
    intro h
    rw [h] at hu
    omega
  have h₁ : u.1 ≠ 1 := by
    intro h
    rw [h] at hu
    omega
  change ((u.1=v.1 ∧ (u.1=0 ∨ u.1=1) ∧ u.2≠v.2) ∨
      ((lift S).Adj u v ∧ ¬ (((u.1=0 ∧ v.1=1) ∨ (u.1=1 ∧ v.1=0)) ∧ u.2=v.2))) ↔
    (lift S).Adj u v
  simp [h₀,h₁]

/-- In the fixed numbering, this exchanges the two sheets at one base vertex. -/
def mate (x : Fin 64) : Fin 64 :=
  numbering.symm ((numbering x).1, !(numbering x).2)

theorem mate_involutive : Function.Involutive mate := by
  intro x
  unfold mate
  rw [numbering.apply_symm_apply]
  simp

theorem mate_preserves_outside {x : Fin 64} (hx : 4 ≤ x.val) : 4 ≤ (mate x).val := by
  have e : ((numbering (mate x)).1).val = (numbering x).1.val := by
    rw [mate, numbering.apply_symm_apply]
  change (mate x).val/2 = x.val/2 at e
  omega

private theorem original_opposite (x : Fin 64) : Opposite oldGraph x (mate x) := by
  apply (opposite_iso_iff oldIso x (mate x)).mpr
  let a := (numbering x).1
  let b := (numbering x).2
  change Opposite (lift S) (a,b) (numbering (mate x))
  rw [mate, numbering.apply_symm_apply]
  apply opposite_of_far (lift S)
  · intro w
    rw [lift_degree S, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  · intro p
    have ne (q : Bool) : q ≠ !q := by cases q <;> decide
    exact mates_walk_length_ge_three S a (ne b) p

theorem opposite_of_outside (x : Fin 64) (hx : 4 ≤ x.val) : Opposite graph x (mate x) := by
  intro z
  have h := original_opposite x z
  rw [mem_closedNeighbors, mem_closedNeighbors] at h ⊢
  rw [untouched x z hx, untouched (mate x) z (mate_preserves_outside hx)]
  exact h

private theorem opposite_symm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V} (h : Opposite G x y) :
    Opposite G y x := by
  classical
  intro w
  constructor
  · intro hy hx
    exact (h w).mp hx hy
  · intro hx
    by_contra hy
    exact hx ((h w).mpr hy)

private def cornerWitness (x y : Fin 4) : Fin 64 :=
  (![![0,0,4,9],![0,0,8,5],![4,8,2,2],![9,5,2,2]] : Fin 4 → Fin 4 → Fin 64) x y

private def closedTest (x z : Fin 64) : Prop := z = x ∨ graph.Adj x z

private instance (x z : Fin 64) : Decidable (closedTest x z) :=
  inferInstanceAs (Decidable (z = x ∨ graph.Adj x z))

private theorem corner_overlap (x y : Fin 4) : ∃ z : Fin 64,
    closedTest (Fin.castLE (by decide : 4 ≤ 64) x) z ∧
      closedTest (Fin.castLE (by decide : 4 ≤ 64) y) z := by
  have h : ∀ a b : Fin 4,
      closedTest (Fin.castLE (by decide : 4 ≤ 64) a) (cornerWitness a b) ∧
      closedTest (Fin.castLE (by decide : 4 ≤ 64) b) (cornerWitness a b) := by decide
  exact ⟨cornerWitness x y,h x y⟩

/-- Exactly the endpoints of the two added vertical edges lack a complement. -/
theorem defective_iff (x : Fin 64) : Defective graph x ↔ x.val < 4 := by
  constructor
  · intro h
    by_contra hn
    exact h ⟨mate x, opposite_of_outside x (by omega)⟩
  · intro hx
    rintro ⟨y,o⟩
    by_cases hy : 4 ≤ y.val
    · have eq := RobustTwinFreeNonLift.closed_distinct
        (partners_twins graph (opposite_symm graph o) (opposite_of_outside y hy))
      have h := mate_preserves_outside hy
      rw [← eq] at h
      omega
    · obtain ⟨z,hxz,hyz⟩ := corner_overlap ⟨x.val,hx⟩ ⟨y.val,by omega⟩
      change closedTest x z at hxz
      change closedTest y z at hyz
      exact (o z).mp ((mem_closedNeighbors graph x z).mpr hxz)
        ((mem_closedNeighbors graph y z).mpr hyz)

noncomputable def defects : Finset (Fin 64) := by
  classical
  exact Finset.univ.filter (Defective graph)

theorem defects_exact :
    defects = {0,1,2,3} := by
  classical
  ext x
  simp only [defects, Finset.mem_filter, Finset.mem_univ, true_and, defective_iff]
  have h : ∀ u : Fin 64, u.val < 4 ↔ u ∈ ({0,1,2,3} : Finset (Fin 64)) := by decide
  exact h x

theorem defect_count : defects.card = 4 := by rw [defects_exact]; decide

abbrev Survivor := {x : Fin 64 // 4 ≤ x.val}

def remaining : SimpleGraph Survivor := graph.comap Subtype.val

instance : DecidableRel remaining.Adj := fun x y =>
  inferInstanceAs (Decidable (graph.Adj x.val y.val))

/-- The surviving coordinates are exactly the vertices outside the intrinsic
defect set. -/
theorem survives_iff (x : Fin 64) : 4 ≤ x.val ↔ x ∉ defects := by
  classical
  simp only [defects, Finset.mem_filter, Finset.mem_univ, true_and, defective_iff]
  omega

def remainingMate (x : Survivor) : Survivor := ⟨mate x.val, mate_preserves_outside x.property⟩

theorem remainingMate_involutive : Function.Involutive remainingMate :=
  fun x => Subtype.ext (mate_involutive x.val)

/-- Removing all four intrinsic defects restores an antipodal pairing. -/
theorem remaining_opposite (x : Survivor) : Opposite remaining x (remainingMate x) := by
  intro z
  have h := opposite_of_outside x.val x.property z.val
  rw [mem_closedNeighbors, mem_closedNeighbors] at h ⊢
  change (z = x ∨ graph.Adj x.val z.val) ↔
    ¬ (z = remainingMate x ∨ graph.Adj (mate x.val) z.val)
  rw [Subtype.ext_iff, Subtype.ext_iff]
  exact h

theorem remainingMate_no_fixed (x : Survivor) : remainingMate x ≠ x := by
  intro he
  have h := remaining_opposite x x
  rw [he] at h
  have self := (mem_closedNeighbors remaining x x).mpr (Or.inl rfl)
  exact (h.mp self) self

theorem remaining_order : Fintype.card Survivor = 60 := by decide

set_option maxRecDepth 8000 in
/-- The restricted graph admits more than one choice of antipode for some
vertices, even though the concrete coordinate pairing remains valid. -/
theorem remaining_multiple_opposites :
    ∃ x y z : Survivor, y ≠ z ∧ Opposite remaining x y ∧ Opposite remaining x z := by
  refine ⟨⟨8,by decide⟩,⟨9,by decide⟩,⟨11,by decide⟩,by decide,?_,?_⟩
  · simp only [LiftAntipodes.Opposite, mem_closedNeighbors]
    decide
  · simp only [LiftAntipodes.Opposite, mem_closedNeighbors]
    decide

section Partial

open LiftRecognition PartialAntipodes

/-- For a graph with pairwise distinct closed rows, multiplicity imbalance
is precisely the absence of a complementary row. -/
theorem mem_exceptional_iff_defective {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (distinct : Function.Injective (closedNeighbors G)) (x : Fin n) :
    x ∈ exceptional G ↔ Defective G x := by
  have same : sameRow G x = {x} := by
    ext y
    rw [mem_sameRow, Finset.mem_singleton]
    exact distinct.eq_iff
  have opp {v : Fin n} (h : Opposite G x v) : oppositeRow G x = {v} := by
    ext u
    rw [mem_oppositeRow, Finset.mem_singleton]
    exact ⟨fun ha => distinct (partners_twins G ha h), fun eq => eq.symm ▸ h⟩
  have absent (h : Defective G x) : oppositeRow G x = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    exact h ⟨y, (mem_oppositeRow G x y).mp hy⟩
  rw [mem_exceptional, same, Finset.card_singleton]
  constructor
  · rintro h ⟨v,hv⟩
    exact h (by rw [opp hv, Finset.card_singleton])
  · intro h
    rw [absent h, Finset.card_empty]
    decide

theorem exceptional_eq_defects : exceptional graph = defects := by
  classical
  ext x
  rw [mem_exceptional_iff_defective graph RobustTwinFreeNonLift.closed_distinct]
  simp [defects]

theorem exceptional_count : (exceptional graph).card = 4 :=
  congrArg Finset.card exceptional_eq_defects |>.trans defect_count

/-- The intrinsic rank-matching in the original graph agrees with the
explicit two-sheet coordinate matching on the retained vertices. -/
theorem rankMate_eq_mate (x : Fin 64) (hx : 4 ≤ x.val) :
    rankMate graph x = mate x := by
  apply RobustTwinFreeNonLift.closed_distinct
  have notExc : x ∉ exceptional graph := by rw [exceptional_eq_defects]; exact (survives_iff x).mp hx
  exact partners_twins graph (rankMate_opposite_retained graph notExc) (opposite_of_outside x hx)

/-- The project's intrinsic residual graph is exactly the induced graph on
the surviving coordinates. -/
def residualIso : remaining ≃g PartialAntipodes.residual graph where
  toEquiv := Equiv.subtypeEquivRight (fun x => by
    rw [exceptional_eq_defects]
    exact survives_iff x)
  map_rel_iff' := by intros; rfl

end Partial

end GraphIsoResearch.Defect64
