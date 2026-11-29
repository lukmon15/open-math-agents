import SpectralCells
import Mathlib.Tactic

namespace GraphIsoResearch.SpectralCellMaps
open GraphIsoResearch.RootWalkSearch GraphIsoResearch.SpectralCells

variable {n : ℕ} (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Search the target cell for the unique vertex with this rooted walk profile.
The fallback is used only when no such vertex exists. -/
def candidate (r s u : Fin n) : Fin n :=
  ((List.finRange n).find? fun v =>
    decide (profile H v v = profile G r r ∧ profile H s v = profile G r u)).getD u

/-- There are at most n maps, one per possible image of the source anchor. -/
def candidates (r : Fin n) : List (Fin n → Fin n) :=
  (List.finRange n).map fun s => candidate G H r s

theorem candidates_length (r : Fin n) : (candidates G H r).length = n := by
  simp [candidates]

/-- Every true isomorphism agrees on the entire anchor cell with the map
indexed by the image of that anchor. -/
theorem candidate_agrees (simple : Function.Injective (GraphIsoResearch.WalkMoments.hermitian H).eigenvalues)
    (e : G ≃g H) (r u : Fin n) (cell : profile G r r = profile G u u) :
    candidate G H r (e r) u = e u := by
  have hd : profile H (e u) (e u) = profile G r r := by
    rw [profile_iso G H e u u]
    exact cell.symm
  have hp : profile H (e r) (e u) = profile G r u := profile_iso G H e r u
  have anchor : profile H (e r) (e r) = profile G r r := profile_iso G H e r r
  unfold candidate
  cases hf : (List.finRange n).find? (fun v =>
      decide (profile H v v = profile G r r ∧ profile H (e r) v = profile G r u)) with
  | none =>
    exact ((List.find?_eq_none.mp hf) (e u) (List.mem_finRange _) (by simp [hd, hp])).elim
  | some w =>
    have hw := List.find?_some (p := fun v =>
      decide (profile H v v = profile G r r ∧ profile H (e r) v = profile G r u)) hf
    have good := of_decide_eq_true hw
    apply anchored_separates_cell H simple (e r) w (e u)
    · exact anchor.trans good.1.symm
    · exact anchor.trans hd.symm
    · exact good.2.trans hp.symm

end GraphIsoResearch.SpectralCellMaps
