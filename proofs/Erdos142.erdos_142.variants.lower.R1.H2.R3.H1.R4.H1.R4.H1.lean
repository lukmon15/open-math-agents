import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R4
import Mathlib

/-
Erdos 142, step lower.R1.H2.R3.H1.R4.H1.R4.H1 (reduction by @drdedge): three elementary facts.
(1) A subset S of [1, N] with no four-term progression has 4 |S| <= 3 (N + 3). (2) For d > 0
the number of j in [1, M] with a + d j in S equals the size of the intersection of S with the
image of [1, M] under j -> a + d j. (3) |S| is the sum of the sizes of its three residue
classes modulo 3.

Proof. (1) Split [1, N] into the blocks {4b + 1, ..., 4b + 4}, b < (N + 3)/4. A block is a
four-term progression of step 1, so S misses a point of each block (`four`). (2) The
intersection is the image of the filtered set under an injective map. (3) Partition by x mod 3.
Parts (2) and (3) are the same as in my filing for step lower.R1.H2.R3.H1.R4.H2.R3.H2.R2.H1.

The lemma `xl.Dp` (progression-free means no a, d > 0 with a + i d in the set for all i < k) is
taken unchanged from the merged proof of step lower.R1.H2.R1.H2 in this repository (first
submitted by @adammcarter, current shorter version by @weizj99). The namespace OMADel is mine.
-/
section
namespace xl
open Erdos142 Finset
theorem Dp {k : ℕ} (hk : 2 ≤ k) (S : Set ℕ) :
    S.IsAPOfLengthFree k ↔ ∀ a d : ℕ, 0 < d → ¬ (∀ i < k, a + i * d ∈ S) := by
  constructor
  · intro h a d hd yW
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro i j hij
      have : i * d = j * d := by simpa using hij
      exact Nat.eq_of_mul_eq_mul_right hd this
    have E0 : Set.IsAPOfLength (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) (k : ℕ∞) := by
      refine ⟨a, d, ?_, ?_⟩
      · show Set.encard _ = _
        rw [Set.encard_coe_eq_coe_finsetCard, card_image_of_injective _ hinj, card_range]
      · ext x
        simp [smul_eq_mul]
    have uI : (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) ⊆ S := by
      intro x hx
      simp only [coe_image, coe_range, Set.mem_image, Set.mem_Iio] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact yW i hi
    have := h _ uI E0
    have : k ≤ 1 := by exact_mod_cast this
    omega
  · intro h t ht E0
    exfalso
    obtain ⟨a, d, fE, heq⟩ := E0
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      have : t = {a} := by
        rw [heq]
        ext x
        simp only [smul_zero, add_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨n, -, rfl⟩
          rfl
        · rintro rfl
          exact ⟨0, by exact_mod_cast (by omega : 0 < k), rfl⟩
      rw [this] at fE
      simp at fE
      have : k = 1 := by exact_mod_cast fE.symm
      omega
    · apply h a d hd
      intro i hi
      apply ht
      rw [heq]
      exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩
end xl
end

namespace OMADel

open Erdos142

/-- A progression-free subset of [1, N] has at most r_k(N) elements. -/
theorem le_r (k N : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  show S.card ≤ Set.IsAPOfLengthFree.maxCard k N
  unfold Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨T, hT, _, rfl⟩
    have h1 := Finset.card_le_card hT
    rw [Nat.card_Icc] at h1
    omega
  · exact ⟨S, hS, hf, rfl⟩

/-- A subset of [1, N] with no four-term progression has at most three elements in each block
of four consecutive integers. -/
theorem four (N : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree ((4 : ℕ) : ℕ∞)) : 4 * S.card ≤ 3 * (N + 3) := by
  classical
  rw [xl.Dp (by norm_num : 2 ≤ 4)] at hf
  have hmaps : ∀ x ∈ S, (x - 1) / 4 ∈ Finset.range ((N + 3) / 4) := by
    intro x hx
    have h := Finset.mem_Icc.mp (hS hx)
    exact Finset.mem_range.mpr (by omega)
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  have hfib : ∀ b ∈ Finset.range ((N + 3) / 4),
      (S.filter (fun x => (x - 1) / 4 = b)).card ≤ 3 := by
    intro b _
    by_contra hgt
    push Not at hgt
    have hsubset : S.filter (fun x => (x - 1) / 4 = b)
        ⊆ Finset.Icc (4 * b + 1) (4 * b + 4) := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
      have h := Finset.mem_Icc.mp (hS hx1)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hcardI : (Finset.Icc (4 * b + 1) (4 * b + 4)).card = 4 := by
      rw [Nat.card_Icc]
      omega
    have heq : S.filter (fun x => (x - 1) / 4 = b) = Finset.Icc (4 * b + 1) (4 * b + 4) :=
      Finset.eq_of_subset_of_card_le hsubset (by rw [hcardI]; omega)
    apply hf (4 * b + 1) 1 one_pos
    intro i hi
    have hmem : 4 * b + 1 + i * 1 ∈ Finset.Icc (4 * b + 1) (4 * b + 4) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← heq] at hmem
    exact Finset.mem_coe.mpr (Finset.mem_filter.mp hmem).1
  have hle : S.card ≤ 3 * ((N + 3) / 4) := by
    rw [hsum]
    calc ∑ b ∈ Finset.range ((N + 3) / 4), (S.filter (fun x => (x - 1) / 4 = b)).card
        ≤ ∑ _b ∈ Finset.range ((N + 3) / 4), 3 := Finset.sum_le_sum hfib
      _ = 3 * ((N + 3) / 4) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  omega

end OMADel

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R4.H1 := by
  refine ⟨fun N S hS hf => OMADel.four N S hS hf, ?_⟩
  constructor
  · intro S a d M hd
    have hinj : Function.Injective (fun j : ℕ => a + d * j) := by
      intro i j hij
      have h1 : d * i = d * j := Nat.add_left_cancel hij
      exact Nat.eq_of_mul_eq_mul_left hd h1
    have heq : ((Finset.Icc 1 M).image (fun j => a + d * j)) ∩ S
        = ((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).image (fun j => a + d * j) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨⟨j, hj, rfl⟩, hx⟩
        exact ⟨j, ⟨hj, hx⟩, rfl⟩
      · rintro ⟨j, ⟨hj, hx⟩, rfl⟩
        exact ⟨⟨j, hj, rfl⟩, hx⟩
    rw [heq, Finset.card_image_of_injective _ hinj]
  · intro S
    have h := Finset.card_eq_sum_card_fiberwise (f := fun x : ℕ => x % 3) (s := S)
      (t := Finset.range 3)
      (fun x _ => Finset.mem_range.mpr (Nat.mod_lt x (by norm_num)))
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
