import RootWalkSearch
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

namespace GraphIsoResearch.WalkDefect
open GraphIsoResearch.RootWalkSearch

/-- Matrix rank cannot exceed the number of distinct rows. -/
theorem rank_le_distinct_rows {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℚ) :
    A.rank ≤ (Finset.univ.image A.row).card := by
  classical
  rw [A.rank_eq_finrank_span_row]
  have hs : (↑(Finset.univ.image A.row) : Set (Fin m → ℚ)) = Set.range A.row := by
    simp
  rw [← hs]
  exact finrank_span_finset_le_card _

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def rationalWalk (r : Fin n) : Matrix (Fin n) (Fin n) ℚ :=
  fun u k => ((column G r k.val).get u : ℚ)

def distinctProfiles (r : Fin n) : Finset (List ℕ) :=
  Finset.univ.image (profile G r)

def profileRow (xs : List ℕ) : Fin n → ℚ := fun k => ((xs[k.val]?.getD 0 : ℕ) : ℚ)

theorem profileRow_eq (r u : Fin n) : profileRow (profile G r u) = (rationalWalk G r).row u := by
  funext k
  simp [profileRow, profile, rationalWalk, Matrix.row, k.isLt]

theorem rank_le_profiles (r : Fin n) :
    (rationalWalk G r).rank ≤ (distinctProfiles G r).card := by
  classical
  calc
    _ ≤ (Finset.univ.image (rationalWalk G r).row).card := rank_le_distinct_rows _
    _ = ((distinctProfiles G r).image profileRow).card := by
      congr 1
      ext row
      simp only [Finset.mem_image, Finset.mem_univ, true_and, distinctProfiles]
      constructor
      · rintro ⟨u, rfl⟩
        exact ⟨profile G r u, ⟨u, rfl⟩, profileRow_eq G r u⟩
      · rintro ⟨p, ⟨u, rfl⟩, hp⟩
        exact ⟨u, (profileRow_eq G r u).symm.trans hp⟩
    _ ≤ (distinctProfiles G r).card := Finset.card_image_le

theorem defect_le_rank_defect (r : Fin n) :
    n - (distinctProfiles G r).card ≤ n - (rationalWalk G r).rank :=
  Nat.sub_le_sub_left (rank_le_profiles G r) n

end GraphIsoResearch.WalkDefect
