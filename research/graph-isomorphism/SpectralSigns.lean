import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Sign masks restricted to a common support add over `ZMod 2`. The following
translation statements apply even to subsets that are not affine subspaces. -/

namespace GraphIsoResearch.SpectralSigns

variable {V : Type*} [AddCommGroup V]

/-- All sign vectors in the source bucket are carried onto the target bucket. -/
def Matches (A B : Set V) (t : V) : Prop :=
  ∀ x, x ∈ A ↔ x + t ∈ B

/-- The sign masks preserving a bucket are a subgroup. -/
def stabilizer (A : Set V) : AddSubgroup V where
  carrier := {t | Matches A A t}
  zero_mem' := fun x => by rw [add_zero]
  add_mem' := by
    intro s t hs ht x
    change Matches A A s at hs
    change Matches A A t at ht
    rw [← add_assoc]
    exact (hs x).trans (ht (x + s))
  neg_mem' := by
    intro s hs x
    change Matches A A s at hs
    simpa only [add_assoc, neg_add_cancel, add_zero] using (hs (x + -s)).symm

/-- Any one matching mask determines the entire affine solution set. -/
theorem matches_iff_sub_mem {A B : Set V} {t : V} (ht : Matches A B t) (s : V) :
    Matches A B s ↔ s - t ∈ stabilizer A := by
  change (∀ x, x ∈ A ↔ x + s ∈ B) ↔ (∀ x, x ∈ A ↔ x + (s - t) ∈ A)
  have h (x : V) : x + (s - t) + t = x + s := by abel
  constructor
  · intro hs x
    exact (hs x).trans (by simpa only [h] using (ht (x + (s - t))).symm)
  · intro hs x
    exact (hs x).trans (by simpa only [h] using ht (x + (s - t)))

/-- The orbit of one sign vector is always a full coset of the stabilizer. -/
theorem orbit_iff_sub_mem (A : Set V) (x y : V) :
    (∃ t ∈ stabilizer A, x + t = y) ↔ y - x ∈ stabilizer A := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    convert ht using 1
    abel
  · intro h
    exact ⟨y - x, h, by abel⟩

/-- Transitivity means a bucket is precisely a single stabilizer coset. -/
theorem transitive_iff_single_coset {A : Set V} {x : V} (hx : x ∈ A) :
    (∀ y ∈ A, ∃ t ∈ stabilizer A, x+t=y) ↔
      A = {y | y-x ∈ stabilizer A} := by
  constructor
  · intro h
    ext y
    constructor
    · intro hy
      exact (orbit_iff_sub_mem A x y).mp (h y hy)
    · intro hy
      obtain ⟨t, ht, rfl⟩ := (orbit_iff_sub_mem A x y).mpr hy
      exact ((show Matches A A t from ht) x).mp hx
  · intro h y hy
    apply (orbit_iff_sub_mem A x y).mpr
    rwa [h] at hy

/-- Three points of a binary plane are a bucket whose translation
stabilizer cannot send its origin to a nonzero point. -/
theorem three_points_not_transitive :
    ¬ ∃ t ∈ stabilizer ({x : ZMod 2 × ZMod 2 | x ≠ (1,1)}),
      (0,0) + t = (1,0) := by
  rintro ⟨t, ht, h⟩
  have hz : (0,0) = (0 : ZMod 2 × ZMod 2) := rfl
  rw [hz, zero_add] at h
  subst t
  have hi := (show Matches {x : ZMod 2 × ZMod 2 | x ≠ (1,1)}
      {x : ZMod 2 × ZMod 2 | x ≠ (1,1)} (1,0) from ht) (0,1)
  exact (by decide : ¬ (((0,1) : ZMod 2 × ZMod 2) ≠ (1,1) ↔
    ((0,1) : ZMod 2 × ZMod 2) + (1,0) ≠ (1,1))) hi

end GraphIsoResearch.SpectralSigns
