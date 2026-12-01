import OMAReductions.R_Erdos396_erdos_396_R4_H2_R4_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R4.H2.R4.H2.R1.H1: an explicit count of the t in [k + 2, N] for which
-- t D - 1 - i is divisible by p ^ 2 for some i <= k and some prime p > B >= k + 1. Such a p does not
-- divide D, since it would then divide 1 + i <= k + 1 < p. For each i and such p these t form one
-- residue class modulo p ^ 2, so there are at most N / p ^ 2 + 1 of them, and only primes with
-- p ^ 2 <= N D occur, at most sqrt (N D) of them above B. The telescoping bound
-- 1 / m ^ 2 <= 1 / (m - 1) - 1 / m gives the sum of N / p ^ 2 over p > B at most N / B, which yields
-- (k + 1) (N / B + sqrt (N D)).

namespace OMAStepE396SqCountD

open Finset

theorem card_class (a D N i p : ℕ) (hp : p.Prime) (hpD : ¬ p ∣ D) (hD : 0 < D) (ha : i + 1 < a) :
    ((Icc a N).filter (fun t => p ^ 2 ∣ t * D - 1 - i)).card ≤ N / p ^ 2 + 1 := by
  have hcop : Nat.Coprime (p ^ 2) D :=
    Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpD)
  have key : ∀ t, a ≤ t → p ^ 2 ∣ t * D - 1 - i →
      ((p ^ 2 : ℕ) : ℤ) ∣ (t : ℤ) * (D : ℤ) - 1 - i := by
    intro t hat hu
    have htD : t ≤ t * D := Nat.le_mul_of_pos_right t hD
    have h1 : 1 + i ≤ t * D := by omega
    have hz := Int.natCast_dvd_natCast.mpr hu
    have e : ((t * D - 1 - i : ℕ) : ℤ) = (t : ℤ) * (D : ℤ) - 1 - i := by
      rw [Nat.sub_sub, Nat.cast_sub h1]
      push_cast
      ring
    rw [e] at hz
    exact hz
  have hinj : Set.InjOn (fun t => t / p ^ 2)
      ((Icc a N).filter (fun t => p ^ 2 ∣ t * D - 1 - i) : Set ℕ) := by
    intro u hu v hv huv
    have huv' : u / p ^ 2 = v / p ^ 2 := huv
    simp only [coe_filter, mem_coe, mem_filter, Set.mem_setOf_eq, mem_Icc] at hu hv
    have hd : ((p ^ 2 : ℕ) : ℤ) ∣ (D : ℤ) * ((v : ℤ) - u) := by
      have h := dvd_sub (key v hv.1.1 hv.2) (key u hu.1.1 hu.2)
      have e : (v : ℤ) * (D : ℤ) - 1 - i - ((u : ℤ) * (D : ℤ) - 1 - i) =
          (D : ℤ) * ((v : ℤ) - u) := by ring
      rwa [e] at h
    have hc : IsCoprime ((p ^ 2 : ℕ) : ℤ) (D : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    have hd2 : ((p ^ 2 : ℕ) : ℤ) ∣ (v : ℤ) - u := hc.dvd_of_dvd_mul_left hd
    have hmod : u % p ^ 2 = v % p ^ 2 := Nat.modEq_iff_dvd.mpr hd2
    calc u = p ^ 2 * (u / p ^ 2) + u % p ^ 2 := (Nat.div_add_mod u _).symm
      _ = p ^ 2 * (v / p ^ 2) + v % p ^ 2 := by rw [huv', hmod]
      _ = v := Nat.div_add_mod v _
  calc ((Icc a N).filter (fun t => p ^ 2 ∣ t * D - 1 - i)).card
      ≤ (range (N / p ^ 2 + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun t => t / p ^ 2) _ hinj
        intro u hu
        simp only [coe_filter, mem_coe, mem_filter, Set.mem_setOf_eq, mem_Icc, coe_range,
          Set.mem_Iio] at hu ⊢
        have := Nat.div_le_div_right (c := p ^ 2) hu.1.2
        omega
    _ = N / p ^ 2 + 1 := card_range _

theorem tail_le (B : ℕ) (hB : 1 ≤ B) (N : ℕ) (hN : B ≤ N) :
    ∑ m ∈ Ioc B N, ((m : ℝ) ^ 2)⁻¹ ≤ 1 / (B : ℝ) - 1 / (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hBN ih =>
    rw [sum_Ioc_succ_top hBN]
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have e : 1 / (N : ℝ) - 1 / ((N : ℝ) + 1) = 1 / ((N : ℝ) * ((N : ℝ) + 1)) := by
      rw [div_sub_div _ _ (ne_of_gt hN0) (by positivity)]
      ring
    have key : (((N : ℝ) + 1) ^ 2)⁻¹ ≤ 1 / (N : ℝ) - 1 / ((N : ℝ) + 1) := by
      rw [e, inv_eq_one_div]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    push_cast
    linarith

theorem tail_le' (B : ℕ) (hB : 1 ≤ B) (N : ℕ) :
    ∑ m ∈ Ioc B N, ((m : ℝ) ^ 2)⁻¹ ≤ 1 / (B : ℝ) := by
  rcases le_or_gt B N with h | h
  · have h1 := tail_le B hB N h
    have h2 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith
  · rw [Ioc_eq_empty_of_le h.le, sum_empty]
    positivity

theorem sum_div_sq (B s U : ℕ) (hB : 1 ≤ B) (P : Finset ℕ) (hP : P ⊆ Ioc B s) :
    ∑ p ∈ P, U / p ^ 2 ≤ U / B := by
  have hR : ((∑ p ∈ P, U / p ^ 2 : ℕ) : ℝ) ≤ (U : ℝ) * (1 / (B : ℝ)) := by
    rw [Nat.cast_sum]
    calc ∑ p ∈ P, ((U / p ^ 2 : ℕ) : ℝ) ≤ ∑ p ∈ P, (U : ℝ) * ((p : ℝ) ^ 2)⁻¹ := by
          apply sum_le_sum
          intro p _
          have h := Nat.cast_div_le (α := ℝ) (m := U) (n := p ^ 2)
          rw [Nat.cast_pow, div_eq_mul_inv] at h
          exact h
      _ ≤ ∑ p ∈ Ioc B s, (U : ℝ) * ((p : ℝ) ^ 2)⁻¹ := by
          apply sum_le_sum_of_subset_of_nonneg hP
          intro p _ _
          positivity
      _ = (U : ℝ) * ∑ p ∈ Ioc B s, ((p : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
      _ ≤ (U : ℝ) * (1 / (B : ℝ)) := by
          gcongr
          exact tail_le' B hB s
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have h2 : ((∑ p ∈ P, U / p ^ 2 : ℕ) : ℝ) * (B : ℝ) ≤ (U : ℝ) := by
    calc ((∑ p ∈ P, U / p ^ 2 : ℕ) : ℝ) * (B : ℝ) ≤ (U : ℝ) * (1 / (B : ℝ)) * (B : ℝ) := by
          gcongr
      _ = (U : ℝ) := by field_simp
  have h3 : (∑ p ∈ P, U / p ^ 2) * B ≤ U := by exact_mod_cast h2
  exact (Nat.le_div_iff_mul_le (by omega)).mpr h3

open scoped Classical in
theorem count (k B D N : ℕ) (hB : k + 1 ≤ B) (hD : 0 < D) :
    ((Icc (k+2) N).filter (fun t => ∃ p i : ℕ, p.Prime ∧ B < p ∧ i ≤ k ∧
      p^2 ∣ t*D-1-i)).card ≤ (k+1)*(N/B + Nat.sqrt (N*D)) := by
  set s := Nat.sqrt (N * D) with hs
  set P := (Ioc B s).filter (fun p => p.Prime ∧ ¬ p ∣ D) with hP
  have hcover : (Icc (k+2) N).filter (fun t => ∃ p i : ℕ, p.Prime ∧ B < p ∧ i ≤ k ∧
      p^2 ∣ t*D-1-i) ⊆ (range (k + 1)).biUnion (fun i => P.biUnion
        (fun p => (Icc (k+2) N).filter (fun t => p ^ 2 ∣ t * D - 1 - i))) := by
    intro t ht
    obtain ⟨htI, p, i, hp, hBp, hi, hdvd⟩ := mem_filter.mp ht
    obtain ⟨ht1, ht2⟩ := mem_Icc.mp htI
    have htD : t ≤ t * D := Nat.le_mul_of_pos_right t hD
    have hND : t * D ≤ N * D := Nat.mul_le_mul_right D ht2
    have hpos : 0 < t * D - 1 - i := by omega
    have hle := Nat.le_of_dvd hpos hdvd
    have hps : p ≤ s := by
      rw [hs, Nat.le_sqrt]
      rw [sq] at hle
      omega
    have hpD : ¬ p ∣ D := by
      intro hpd
      have h1 : p ∣ t * D := dvd_mul_of_dvd_right hpd t
      have h2 : p ∣ t * D - 1 - i := (dvd_pow_self p two_ne_zero).trans hdvd
      have h3 : p ∣ 1 + i := by
        have h4 := Nat.dvd_sub h1 h2
        rwa [show t * D - (t * D - 1 - i) = 1 + i by omega] at h4
      have := Nat.le_of_dvd (by omega) h3
      omega
    rw [mem_biUnion]
    refine ⟨i, mem_range.mpr (by omega), ?_⟩
    rw [mem_biUnion]
    refine ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hBp, hps⟩, hp, hpD⟩, ?_⟩
    exact mem_filter.mpr ⟨htI, hdvd⟩
  have hPc : P.card ≤ s := by
    calc P.card ≤ (Ioc B s).card := card_le_card (filter_subset _ _)
      _ = s - B := Nat.card_Ioc B s
      _ ≤ s := Nat.sub_le s B
  have hS1 : ∑ p ∈ P, N / p ^ 2 ≤ N / B := sum_div_sq B s N (by omega) P (filter_subset _ _)
  calc ((Icc (k+2) N).filter (fun t => ∃ p i : ℕ, p.Prime ∧ B < p ∧ i ≤ k ∧
        p^2 ∣ t*D-1-i)).card
      ≤ ((range (k + 1)).biUnion (fun i => P.biUnion
        (fun p => (Icc (k+2) N).filter (fun t => p ^ 2 ∣ t * D - 1 - i)))).card :=
        card_le_card hcover
    _ ≤ ∑ i ∈ range (k + 1), (P.biUnion
        (fun p => (Icc (k+2) N).filter (fun t => p ^ 2 ∣ t * D - 1 - i))).card :=
        card_biUnion_le
    _ ≤ ∑ i ∈ range (k + 1), ∑ p ∈ P,
        ((Icc (k+2) N).filter (fun t => p ^ 2 ∣ t * D - 1 - i)).card := by
        apply sum_le_sum
        intro i _
        exact card_biUnion_le
    _ ≤ ∑ i ∈ range (k + 1), ∑ p ∈ P, (N / p ^ 2 + 1) := by
        apply sum_le_sum
        intro i hi
        apply sum_le_sum
        intro p hp
        have hi' := mem_range.mp hi
        have hp' := (mem_filter.mp hp).2
        exact card_class (k + 2) D N i p hp'.1 hp'.2 hD (by omega)
    _ = (k + 1) * (∑ p ∈ P, N / p ^ 2 + P.card) := by
        rw [sum_const, card_range, smul_eq_mul, sum_add_distrib, sum_const, smul_eq_mul,
          mul_one]
    _ ≤ (k + 1) * (N / B + s) := by
        gcongr

end OMAStepE396SqCountD

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R1.H1 := by
  intro k B D N hB hD
  have h := OMAStepE396SqCountD.count k B D N hB hD
  convert h using 3
