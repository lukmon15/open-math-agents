import PartialAntipodes
import PartialQueryOrder
import PaletteEncoding
import TwinCompressedQuery
import Mathlib.Data.Finset.Sort

namespace GraphIsoResearch.PartialAntipodalQuery

open OMA.S_wpc_graph_isomorphism_in_p PartialAntipodes PaletteEncoding
open PartialHalfQuery

variable {n m : ℕ}
variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def system : System G where
  marked v := decide (v ∉ exceptional G)
  mate := LiftRecognition.rankMate G
  twice := LiftRecognition.rankMate_global_involutive G
  stable x := by
    by_cases h : x ∈ exceptional G
    · rw [rankMate_fixes_exceptional G h]
    · simp [h,rankMate_retained G h]
  opposite x h := rankMate_opposite_retained G (by simpa using h)

def retained (r : Fin n) := Finset.univ.filter ((system G).Keep r)

def number (r : Fin n) : Fin (retained G r).card ≃ (system G).Kept r :=
  ((retained G r).orderIsoOfFin rfl).toEquiv.trans
    (Equiv.subtypeEquivRight (fun _ => by simp [retained]))

instance (r : Fin n) : DecidableRel ((system G).Slice r).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u.val v.val))

def code (r : Fin n) : SimpleGraph ((system G).Kept r ⊕ Fin 7) :=
  palette ((system G).Slice r) (fun x => (system G).marked x.val)

def numbering (r : Fin n) : Fin ((retained G r).card + 7) ≃ (system G).Kept r ⊕ Fin 7 :=
  finSumFinEquiv.symm.trans ((number G r).sumCongr (Equiv.refl _))

def numbered (r : Fin n) : SimpleGraph (Fin ((retained G r).card + 7)) :=
  (code G r).comap (numbering G r)

instance (r : Fin n) : DecidableRel (numbered G r).Adj :=
  fun x y => inferInstanceAs (Decidable ((palette ((system G).Slice r)
    (fun u => (system G).marked u.val)).Adj (numbering G r x) (numbering G r y)))

def query (r : Fin n) : FiniteGraph := ⟨_,numbered G r⟩

def iso (r : Fin n) : (query G r).graph ≃g code G r := SimpleGraph.Iso.comap _ _

theorem order (r : Fin n) : 2*(query G r).n = n + (exceptional G).card + 14 := by
  have count := (system G).slice_order r
  have h : Fintype.card ((system G).Kept r) = (retained G r).card := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr (number G r)).symm
  let e : {x // (system G).marked x = false} ≃ ↥(exceptional G) :=
    Equiv.subtypeEquivRight fun _ => by simp [system]
  rw [h,Fintype.card_congr e,Fintype.card_coe,Fintype.card_fin] at count
  change 2*((retained G r).card+7) = _
  omega

variable (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]

theorem correct (r : Fin n) : Nonempty (G ≃g H) ↔ ∃ s : Fin m,
    (s ∈ exceptional H ↔ r ∈ exceptional G) ∧
    Nonempty ((query G r).graph ≃g (query H s).graph) := by
  have inv (e : G ≃g H) (x : Fin n) : (system H).marked (e x) = (system G).marked x := by
    change decide (_ ∉ _) = decide (_ ∉ _)
    exact decide_eq_decide.mpr (not_congr (exceptional_map_iff G H e x).symm)
  rw [(system G).correct_at_color (system H) inv r]
  apply exists_congr
  intro s
  apply and_congr
  · change (decide (_ ∉ _) = decide (_ ∉ _)) ↔ _
    simp only [decide_eq_decide,not_iff_not]
  · constructor
    · rintro ⟨f,col⟩
      exact ⟨(iso G r).trans ((paletteLift f (fun x => (col x).symm)).trans (iso H s).symm)⟩
    · rintro ⟨f⟩
      obtain ⟨e,h⟩ := (palette_iff _ _ _ _).mp ⟨(iso G r).symm.trans (f.trans (iso H s))⟩
      exact ⟨e,fun x => (h x).symm⟩

end GraphIsoResearch.PartialAntipodalQuery
