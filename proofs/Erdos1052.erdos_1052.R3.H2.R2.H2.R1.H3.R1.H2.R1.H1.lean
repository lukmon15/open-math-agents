import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R1_H2_R1
import Mathlib
-- Step Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R1.H2.R1
-- Credit: @weed1231
-- Uses the product formula ucnt1052_formula from the merged reduction Erdos1052.erdos_1052.R3.H2.R2 (credit Salofe).

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R1_H2_R1.H1 := by
  intro n hn
  have hf := OMA.R_Erdos1052_erdos_1052_R3_H2_R2.ucnt1052_formula n hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have key : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
      n.factorization 2 + 1 := by
    rw [hf, Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
      Nat.prime_two.factorization_self]
    ring
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply] at key
  -- the balance over the odd components
  have bal : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      n.factorization 2 + 1 := by
    by_cases h2 : 2 ∈ n.primeFactors
    · rw [← Finset.add_sum_erase _ _ h2] at key
      have hpos : 0 < n.factorization 2 :=
        Nat.prime_two.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors h2)
      have h0 : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        obtain ⟨k, hk⟩ : ∃ k, n.factorization 2 = k + 1 := ⟨n.factorization 2 - 1, by omega⟩
        rw [hk, pow_succ]
        omega
      omega
    · rw [Finset.erase_eq_self.mpr h2]
      exact key
  rw [← Finset.sum_filter_add_sum_filter_not (n.primeFactors.erase 2)
    (fun p => p ^ n.factorization p % 4 = 1)] at bal
  -- type A components contribute exactly one
  have hA : ∑ p ∈ (n.primeFactors.erase 2).filter (fun p => p ^ n.factorization p % 4 = 1),
      (1 + p ^ n.factorization p).factorization 2 =
      ((n.primeFactors.erase 2).filter (fun p => p ^ n.factorization p % 4 = 1)).card := by
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_congr rfl
    intro p hp
    have hq : p ^ n.factorization p % 4 = 1 := (Finset.mem_filter.mp hp).2
    have he : 1 + p ^ n.factorization p = 2 * ((1 + p ^ n.factorization p) / 2) := by omega
    rw [he, Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
      Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by omega)]
  -- the other odd components are exactly the type B primes
  have hB : (n.primeFactors.erase 2).filter (fun p => ¬ p ^ n.factorization p % 4 = 1) =
      n.primeFactors.filter (fun p => p ^ n.factorization p % 4 = 3) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hp2, hp⟩, hq⟩
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hodd : Odd (p ^ n.factorization p) := (hpr.odd_of_ne_two hp2).pow
      obtain ⟨m, hm⟩ := hodd
      exact ⟨hp, by omega⟩
    · rintro ⟨hp, hq⟩
      refine ⟨⟨?_, hp⟩, by omega⟩
      rintro rfl
      have hpos : 0 < n.factorization 2 :=
        Nat.prime_two.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
      have hd : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 hpos.ne'
      omega
  rw [hA, hB] at bal
  omega
