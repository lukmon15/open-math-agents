import LiftRecognition
import AntipodalHalfQuery

/-! Delete the intrinsically exceptional vertices and retain opposite pairs. -/

namespace GraphIsoResearch.PartialAntipodes

open SimpleGraph LiftAntipodes LiftRecognition

variable {n m : ℕ}
variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- A vertex is exceptional when its row and the complementary row have
different class multiplicities. -/
def exceptional : Finset (Fin n) :=
  Finset.univ.filter (fun u => (sameRow G u).card ≠ (oppositeRow G u).card)

def exceptionalList : List (Fin n) := (exceptional G).sort (· ≤ ·)

@[simp] theorem mem_exceptional (u : Fin n) :
    u ∈ exceptional G ↔ (sameRow G u).card ≠ (oppositeRow G u).card := by
  simp [exceptional]

@[simp] theorem mem_exceptionalList (u : Fin n) :
    u ∈ exceptionalList G ↔ u ∈ exceptional G := by
  simp [exceptionalList]

@[simp] theorem exceptionalList_length : (exceptionalList G).length = (exceptional G).card := by
  simp [exceptionalList]

theorem not_exceptional (u : Fin n) :
    u ∉ exceptional G ↔ (sameRow G u).card = (oppositeRow G u).card := by
  rw [mem_exceptional, not_not]

theorem rankMate_fixes_exceptional {u : Fin n} (h : u ∈ exceptional G) :
    rankMate G u = u := rankMate_of_imbalance G u ((mem_exceptional G u).mp h)

theorem rankMate_opposite_retained {u : Fin n} (h : u ∉ exceptional G) :
    Opposite G u (rankMate G u) :=
  rankMate_opposite_of_balance G u ((not_exceptional G u).mp h)

theorem rankMate_retained {u : Fin n} (h : u ∉ exceptional G) :
    rankMate G u ∉ exceptional G :=
  (not_exceptional G _).mpr (rankMate_balance_of_balance G u ((not_exceptional G u).mp h))

theorem rankMate_fixed_iff (u : Fin n) : rankMate G u = u ↔ u ∈ exceptional G := by
  constructor
  · intro fixed
    by_contra h
    exact opposite_ne G (rankMate_opposite_retained G h) fixed.symm
  · exact rankMate_fixes_exceptional G

/-- Across the exceptional boundary, the two vertices in a retained pair
have complementary adjacency to every exceptional vertex. -/
theorem rankMate_exceptional_adj {u x : Fin n} (hu : u ∉ exceptional G)
    (hx : x ∈ exceptional G) :
    G.Adj u x ↔ ¬ G.Adj (rankMate G u) x := by
  have nx : x ≠ u := fun eq => hu (eq ▸ hx)
  have nm : x ≠ rankMate G u := fun eq => rankMate_retained G hu (eq ▸ hx)
  have h := rankMate_opposite_retained G hu x
  simpa only [mem_closedNeighbors, nx, nm, false_or] using h

variable (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]

private theorem closed_map (e : G ≃g H) (u v : Fin n) :
    e v ∈ closedNeighbors H (e u) ↔ v ∈ closedNeighbors G u := by
  simp only [mem_closedNeighbors, e.injective.eq_iff, e.map_rel_iff]

private theorem sameRow_map (e : G ≃g H) (u v : Fin n) :
    v ∈ sameRow G u ↔ e v ∈ sameRow H (e u) := by
  rw [mem_sameRow,mem_sameRow,Finset.ext_iff,Finset.ext_iff]
  constructor
  · intro h w
    obtain ⟨x,rfl⟩ := e.surjective w
    rw [closed_map G H e, closed_map G H e]
    exact h x
  · intro h w
    rw [← closed_map G H e, ← closed_map G H e]
    exact h (e w)

private theorem oppositeRow_map (e : G ≃g H) (u v : Fin n) :
    v ∈ oppositeRow G u ↔ e v ∈ oppositeRow H (e u) := by
  rw [mem_oppositeRow,mem_oppositeRow]
  constructor
  · exact opposite_map G H e
  · intro h
    have h' := opposite_map H G e.symm h
    simpa only [e.symm_apply_apply] using h'

theorem exceptional_map_iff (e : G ≃g H) (u : Fin n) :
    u ∈ exceptional G ↔ e u ∈ exceptional H := by
  have hs := Fintype.card_congr (e.toEquiv.subtypeEquiv (sameRow_map G H e u))
  have ho := Fintype.card_congr (e.toEquiv.subtypeEquiv (oppositeRow_map G H e u))
  rw [Fintype.card_coe, Fintype.card_coe] at hs ho
  rw [mem_exceptional, mem_exceptional, hs, ho]

theorem exceptional_map (e : G ≃g H) :
    (exceptional G).map e.toEquiv.toEmbedding = exceptional H := by
  ext v
  obtain ⟨u,rfl⟩ := e.surjective v
  rw [← exceptional_map_iff G H e]
  constructor
  · intro hm
    obtain ⟨x,hx,h⟩ := Finset.mem_map.mp hm
    have eq : x = u := e.injective h
    exact eq ▸ hx
  · intro h
    exact Finset.mem_map.mpr ⟨u,h,rfl⟩

abbrev Retained := {u : Fin n // u ∉ exceptional G}

/-- The original adjacency restricted to the nonexceptional vertices. -/
def residual : SimpleGraph (Retained G) := G.comap Subtype.val

instance residualDecidable : DecidableRel (residual G).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u.val v.val))

/-- Restrict the global rank matching to the nonexceptional vertices. -/
def residualMate (u : Retained G) : Retained G :=
  ⟨rankMate G u.val, rankMate_retained G u.property⟩

theorem residualMate_involutive : Function.Involutive (residualMate G) :=
  fun u => Subtype.ext (rankMate_global_involutive G u.val)

private theorem closed_residual (u v : Retained G) :
    v ∈ closedNeighbors (residual G) u ↔ v.val ∈ closedNeighbors G u.val := by
  simp only [mem_closedNeighbors, Subtype.ext_iff]
  rfl

theorem residualMate_opposite (u : Retained G) :
    Opposite (residual G) u (residualMate G u) := by
  intro v
  rw [closed_residual, closed_residual]
  exact rankMate_opposite_retained G u.property v.val

def residualPairing : AntipodalHalfQuery.Pairing (residual G) where
  mate := residualMate G
  twice := residualMate_involutive G
  opposite := residualMate_opposite G

theorem residual_order : Fintype.card (Retained G) = n - (exceptional G).card := by
  let e : ↥((exceptional G)ᶜ : Finset (Fin n)) ≃ Retained G :=
    Equiv.subtypeEquivRight (fun _ => Finset.mem_compl)
  rw [← Fintype.card_congr e, Fintype.card_coe, Finset.card_compl, Fintype.card_fin]

/-- Any original isomorphism also restricts to the induced residual graph. -/
def residualIso (e : G ≃g H) : residual G ≃g residual H where
  toEquiv := e.toEquiv.subtypeEquiv (fun u => not_congr (exceptional_map_iff G H e u))
  map_rel_iff' := fun {_ _} => e.map_rel_iff

end GraphIsoResearch.PartialAntipodes
