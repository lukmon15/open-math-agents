import WalkPinSearch
import WalkDefect
import WalkPins

namespace GraphIsoResearch.WalkDefectSearch

open GraphIsomorphismResearch.WalkPins RootWalkSearch WalkDefect WalkPinSearch

variable {n : ℕ} (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]

def decideAt (r : Fin n) : Bool :=
  WalkPinSearch.search G H r (pins (profile G r))

theorem correct (r : Fin n) : decideAt G H r = true ↔ Nonempty (G ≃g H) := by
  apply WalkPinSearch.search_correct
  exact fun _ hu _ hv eq => injOn_unpinned (profile G r) hu hv eq

/-- Number of signature alignments before any early acceptance. -/
def trials (r : Fin n) : ℕ :=
  (List.finRange n).length * (images n (pins (profile G r)).length).length

theorem trials_eq (r : Fin n) :
    trials G r = n * n ^ (n - (distinctProfiles G r).card) := by
  simp [trials, images_length, pins_length, distinctProfiles]

theorem trials_le (r : Fin n) :
    trials G r ≤ n ^ (n - (rationalWalk G r).rank + 1) := by
  rw [trials_eq, pow_succ, Nat.mul_comm]
  apply Nat.mul_le_mul_right
  exact Nat.pow_le_pow_right (Nat.zero_lt_of_lt r.isLt) (defect_le_rank_defect G r)

end GraphIsoResearch.WalkDefectSearch
