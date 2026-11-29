import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! Rank-compress the multiplicities of a finite family of classes. -/

namespace GraphIsoResearch.TwinWeightRanks

open Finset

variable {I : Type*} [Fintype I] (weight : I → ℕ)

/-- The spectrum consists of the distinct observed class weights. -/
def observed : Finset ℕ := univ.image weight

/-- One-based order rank when the argument is observed. -/
def rank (t : ℕ) : ℕ := ((observed weight).filter (· ≤ t)).card

theorem mem_observed (i : I) : weight i ∈ observed weight :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem rank_pos (i : I) : 0 < rank weight (weight i) :=
  Finset.card_pos.mpr ⟨weight i, Finset.mem_filter.mpr ⟨mem_observed weight i, le_rfl⟩⟩

theorem rank_le_weight (positive : ∀ i, 0 < weight i) (t : ℕ) :
    rank weight t ≤ t := by
  have sub : (observed weight).filter (· ≤ t) ⊆ Icc 1 t := by
    intro x hx
    obtain ⟨hx, xt⟩ := Finset.mem_filter.mp hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Icc.mpr ⟨positive i, xt⟩
  exact (Finset.card_le_card sub).trans (by simp)

theorem strictMonoOn_rank : StrictMonoOn (rank weight) (observed weight : Set ℕ) := by
  intro x hx y hy lt
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨fun w hw => ?_, fun eq => ?_⟩
  · obtain ⟨hw, wx⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨hw, wx.trans lt.le⟩
  · have hym : y ∈ (observed weight).filter (· ≤ y) :=
      Finset.mem_filter.mpr ⟨hy, le_rfl⟩
    rw [← eq] at hym
    exact (not_le_of_gt lt) (Finset.mem_filter.mp hym).2

theorem rank_eq_iff (i j : I) :
    rank weight (weight i) = rank weight (weight j) ↔ weight i = weight j :=
  (strictMonoOn_rank weight).injOn.eq_iff (mem_observed weight i) (mem_observed weight j)

/-- Summing only selected class savings gives a lower bound on total savings.
This holds without any assumption that the selected weights are maximal. -/
theorem sum_rank_le_sub (positive : ∀ i, 0 < weight i) (selected : Finset I) :
    (∑ i : I, rank weight (weight i)) ≤
      (∑ i : I, weight i) - ∑ i ∈ selected, (weight i - rank weight (weight i)) := by
  have all : (∑ i : I, rank weight (weight i)) +
      (∑ i : I, (weight i - rank weight (weight i))) = ∑ i : I, weight i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact Nat.add_sub_of_le (rank_le_weight weight positive (weight i))
  have le : (∑ i ∈ selected, (weight i - rank weight (weight i))) ≤
      ∑ i : I, (weight i - rank weight (weight i)) :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  omega

theorem sum_rank_le_one (positive : ∀ i, 0 < weight i) (i : I) :
    (∑ j : I, rank weight (weight j)) ≤
      (∑ j : I, weight j) - (weight i - rank weight (weight i)) := by
  simpa using sum_rank_le_sub weight positive {i}

theorem sum_rank_le_two [DecidableEq I] (positive : ∀ i, 0 < weight i)
    {i j : I} (different : i ≠ j) :
    (∑ k : I, rank weight (weight k)) ≤
      (∑ k : I, weight k) -
        ((weight i - rank weight (weight i)) + (weight j - rank weight (weight j))) := by
  simpa [different] using sum_rank_le_sub weight positive {i, j}

theorem rank_at_max (i : I) (maximum : ∀ j, weight j ≤ weight i) :
    rank weight (weight i) = (observed weight).card := by
  unfold rank
  have eq : (observed weight).filter (· ≤ weight i) = observed weight := by
    ext x
    refine ⟨fun hx => (Finset.mem_filter.mp hx).1, fun hx => ?_⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨mem_observed weight j, maximum j⟩
  rw [eq]

theorem sum_rank_le_one_max (positive : ∀ i, 0 < weight i)
    (i : I) (maximum : ∀ j, weight j ≤ weight i) :
    (∑ j : I, rank weight (weight j)) ≤
      (∑ j : I, weight j) - (weight i - (observed weight).card) := by
  have h := sum_rank_le_one weight positive i
  rw [rank_at_max weight i maximum] at h
  exact h

theorem sum_rank_le_two_max [DecidableEq I] (positive : ∀ i, 0 < weight i)
    {i j : I} (different : i ≠ j) (maximum : ∀ k, weight k ≤ weight i)
    (same : weight j = weight i) :
    (∑ k : I, rank weight (weight k)) ≤
      (∑ k : I, weight k) - 2 * (weight i - (observed weight).card) := by
  have h := sum_rank_le_two weight positive different
  rw [show weight j - rank weight (weight j) = weight i - rank weight (weight i) by rw [same],
    rank_at_max weight i maximum, ← two_mul] at h
  exact h

/-- Equal spectra make an equality of ranks equivalent to the original
multiplicity equality, even when the index types differ. -/
theorem rank_eq_iff_of_observed_eq {J : Type*} [Fintype J] (other : J → ℕ)
    (same : observed weight = observed other) (i : I) (j : J) :
    rank weight (weight i) = rank other (other j) ↔ weight i = other j := by
  have hj : other j ∈ observed weight := same.symm ▸ mem_observed other j
  have ranks : rank other (other j) = rank weight (other j) := by
    simp only [rank, same]
  rw [ranks]
  exact (strictMonoOn_rank weight).injOn.eq_iff (mem_observed weight i) hj

end GraphIsoResearch.TwinWeightRanks
