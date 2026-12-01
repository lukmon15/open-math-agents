import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H2_R3
import Mathlib

/-
Erdos 142, step lower.R41.H2.R3.H2 (reduction by @bennybuoy): for N > 0 and any weight w there
is a k-progression-free A in [1, N] with r_k(N) · Σ_{n ≤ N} w(n) ≤ 2N · Σ_{n ∈ A} w(n). An
averaging argument over translates of an extremal set (the hypotheses k ≥ 11 and w ≥ 0 are not
needed).

Proof. Let E ⊆ [1, N] be progression-free with |E| = r_k(N) (`attained`). For each of the 2N
shifts σ let B_σ be the set of b in [1, N] with b + σ in E + N. Every b in [1, N] lies in exactly
|E| of the B_σ, so Σ_σ Σ_{b ∈ B_σ} w(b) = |E| Σ_{n ≤ N} w(n), and some σ has
|E| Σ_{n ≤ N} w(n) ≤ 2N Σ_{b ∈ B_σ} w(b) (`wavg`). B_σ is a translate of a subset of E, hence
progression-free (`ext`).

The lemma `xl.Dp` (progression-free means no a, d > 0 with a + i d in the set for all i < k) is
taken unchanged from the merged proof of step lower.R1.H2.R1.H2 in this repository (first
submitted by @adammcarter, current shorter version by @weizj99). The lemma `wavg` is from my
filing for step lower.R99.H1.R2.H2, and `attained` from my filing for step lower.R60.H2.R3.H2.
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

namespace OMAWeightedAvg2

open Finset

/-- Weighted averaging over the 2N shifts: for some shift σ the points b of [1, N] with
b + σ ∈ A + N carry at least an |A| / (2N) share of the total weight. -/
theorem wavg (N : ℕ) (A : Finset ℕ) (hN : 0 < N) (hA : A ⊆ Finset.Icc 1 N) (w : ℕ → ℝ) :
    ∃ (s t : ℕ) (B : Finset ℕ), B ⊆ Finset.Icc 1 N ∧
      (∀ b ∈ B, ∃ a ∈ A, b + s = a + t) ∧
      (A.card : ℝ) * (∑ n ∈ Finset.Icc 1 N, w n) ≤ (2 * (N : ℝ)) * ∑ b ∈ B, w b := by
  have key : ∀ b ∈ Finset.Icc 1 N,
      ((Finset.range (2 * N)).filter (fun σ => ∃ a ∈ A, b + σ = a + N)).card = A.card := by
    intro b hb
    have hbb := Finset.mem_Icc.mp hb
    apply Finset.card_bij (fun σ _ => b + σ - N)
    · intro σ hσ
      obtain ⟨a, ha, e⟩ := (Finset.mem_filter.mp hσ).2
      rw [show b + σ - N = a by omega]
      exact ha
    · intro σ hσ σ' hσ' h
      obtain ⟨a, ha, e⟩ := (Finset.mem_filter.mp hσ).2
      obtain ⟨a', ha', e'⟩ := (Finset.mem_filter.mp hσ').2
      have h' : b + σ - N = b + σ' - N := h
      omega
    · intro a ha
      have hab := Finset.mem_Icc.mp (hA ha)
      refine ⟨a + N - b, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, a, ha, by omega⟩
      · show b + (a + N - b) - N = a
        omega
  have hsum : ∑ σ ∈ Finset.range (2 * N),
      ∑ b ∈ (Finset.Icc 1 N).filter (fun b => ∃ a ∈ A, b + σ = a + N), w b
      = (A.card : ℝ) * ∑ b ∈ Finset.Icc 1 N, w b := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b hb => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, key b hb, nsmul_eq_mul]
  by_contra h
  have hall : ∀ σ : ℕ, (2 * (N : ℝ)) *
      ∑ b ∈ (Finset.Icc 1 N).filter (fun b => ∃ a ∈ A, b + σ = a + N), w b
      < (A.card : ℝ) * ∑ n ∈ Finset.Icc 1 N, w n := by
    intro σ
    by_contra hσ
    exact h ⟨σ, N, (Finset.Icc 1 N).filter (fun b => ∃ a ∈ A, b + σ = a + N),
      Finset.filter_subset _ _, fun b hb => (Finset.mem_filter.mp hb).2, not_lt.mp hσ⟩
  have hlt := Finset.sum_lt_sum_of_nonempty (s := Finset.range (2 * N))
    (Finset.nonempty_range_iff.mpr (by omega)) (fun σ _ => hall σ)
  rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
  push_cast at hlt
  exact lt_irrefl _ hlt

end OMAWeightedAvg2

namespace OMAWavgR

open Erdos142

/-- r_k(N) is attained by a progression-free subset of [1, N]. -/
theorem attained (k N : ℕ) : ∃ E : Finset ℕ, E ⊆ Finset.Icc 1 N ∧
    (E : Set ℕ).IsAPOfLengthFree k ∧ E.card = r k N := by
  have hne : {n : ℕ | ∃ S : Finset ℕ, ∃ (_ : S ⊆ Finset.Icc 1 N)
      (_ : (S : Set ℕ).IsAPOfLengthFree k), S.card = n}.Nonempty := by
    refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
    intro T hT hAP
    have he : T = ∅ := Set.subset_empty_iff.mp (by simpa using hT)
    subst he
    by_cases hk0 : k = 0
    · subst hk0
      simp
    · exact (Set.not_isAPOfLength_empty
        (by exact_mod_cast Nat.pos_of_ne_zero hk0) hAP).elim
  have hb : BddAbove {n : ℕ | ∃ S : Finset ℕ, ∃ (_ : S ⊆ Finset.Icc 1 N)
      (_ : (S : Set ℕ).IsAPOfLengthFree k), S.card = n} := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, _, rfl⟩
    have h1 := Finset.card_le_card hS
    rw [Nat.card_Icc] at h1
    omega
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem hne hb
  exact ⟨S, hS, hf, he⟩

/-- Some progression-free B ⊆ [1, N] (a clipped translate of an extremal set) has
r_k(N) · Σ_{n ≤ N} w(n) ≤ 2N · Σ_{n ∈ B} w(n). -/
theorem ext (k N : ℕ) (w : ℕ → ℝ) (hN : 0 < N) :
    ∃ B : Finset ℕ, B ⊆ Finset.Icc 1 N ∧ (B : Set ℕ).IsAPOfLengthFree k ∧
      (r k N : ℝ) * (∑ n ∈ Finset.Icc 1 N, w n) ≤ (2 * (N : ℝ)) * ∑ n ∈ B, w n := by
  obtain ⟨E, hE, hfree, hcard⟩ := attained k N
  obtain ⟨s, t, B, hB, hBt, hineq⟩ := OMAWeightedAvg2.wavg N E hN hE w
  refine ⟨B, hB, ?_, ?_⟩
  · rcases Nat.lt_or_ge k 2 with hk | hk
    · intro T _ _
      exact_mod_cast (show k ≤ 1 by omega)
    · rw [xl.Dp hk] at hfree ⊢
      intro a d hd hall
      obtain ⟨e0, he0, e⟩ := hBt _ (Finset.mem_coe.mp (hall 0 (by omega)))
      apply hfree e0 d hd
      intro i hi
      obtain ⟨ei, hei, e'⟩ := hBt _ (Finset.mem_coe.mp (hall i hi))
      have h1 : ei = e0 + i * d := by omega
      rw [← h1]
      exact Finset.mem_coe.mpr hei
  · rw [← hcard]
    exact hineq

end OMAWavgR

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R3.H2 :=
  fun k N _ hN w _ => OMAWavgR.ext k N w hN
