import OMAStatements.S_oeis_a058213
import Mathlib

namespace OMA.P58213

open OMA.S_oeis_a058213

/-- The five known Fermat primes. -/
def F : Finset ℕ := {3, 5, 17, 257, 65537}

lemma F_sub : (↑F : Set ℕ) ⊆ FermatPrimes := by
  intro p hp
  simp only [F, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, 0, by norm_num⟩
  · exact ⟨by norm_num, 1, by norm_num⟩
  · exact ⟨by norm_num, 2, by norm_num⟩
  · exact ⟨by norm_num, 3, by norm_num⟩
  · exact ⟨by norm_num, 4, by norm_num⟩

lemma FP_eq (h : FermatPrimes.ncard = 5) : FermatPrimes = ↑F := by
  have hfin : FermatPrimes.Finite := Set.finite_of_ncard_ne_zero (by omega)
  symm
  apply Set.eq_of_subset_of_ncard_le F_sub _ hfin
  rw [h, Set.ncard_coe_finset]
  decide

lemma odd_part_dvd (hF : FermatPrimes = ↑F) (x n : ℕ) (hx : 0 < x)
    (hn : Nat.totient x = 2 ^ n) : oddPart x ∣ 2 ^ 32 - 1 := by
  obtain ⟨m, hm⟩ : ∃ m, m = oddPart x := ⟨_, rfl⟩
  rw [← hm]
  have hmx : m ∣ x := hm ▸ (Nat.ordCompl_dvd x 2 : oddPart x ∣ x)
  have hm2 : ¬ 2 ∣ m := hm ▸ (Nat.not_dvd_ordCompl Nat.prime_two hx.ne' : ¬ 2 ∣ oddPart x)
  have hpr : ∀ q, q.Prime → q ∣ m → q ∈ F := by
    intro q hq hqm
    have hq2 : q ≠ 2 := by
      rintro rfl
      exact hm2 hqm
    have h1 : Nat.totient q ∣ 2 ^ n := by
      rw [← hn]
      exact Nat.totient_dvd_of_dvd (hqm.trans hmx)
    rw [Nat.totient_prime hq] at h1
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h1
    have hqi : q = 2 ^ i + 1 := by
      have := hq.two_le
      omega
    have hi0 : i ≠ 0 := by
      rintro rfl
      apply hq2
      simpa using hqi
    have hq' : (2 ^ i + 1).Prime := hqi ▸ hq
    obtain ⟨k, hk⟩ := Nat.pow_of_pow_add_prime (by norm_num) hi0 hq'
    have hmem : q ∈ FermatPrimes := ⟨hq, k, by rw [hqi, hk]⟩
    rw [hF] at hmem
    exact Finset.mem_coe.mp hmem
  have hsq : Squarefree m := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have hq2 : q ≠ 2 := by
      rintro rfl
      exact hm2 ((dvd_mul_right 2 2).trans hqq)
    have h1 : Nat.totient (q ^ 2) ∣ 2 ^ n := by
      rw [← hn]
      exact Nat.totient_dvd_of_dvd ((by rw [sq]; exact hqq : q ^ 2 ∣ m).trans hmx)
    rw [Nat.totient_prime_pow hq (by norm_num)] at h1
    have h1' : q * (q - 1) ∣ 2 ^ n := by simpa using h1
    have h2 : q ∣ 2 ^ n := (dvd_mul_right q (q - 1)).trans h1'
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2))
  rw [← Nat.prod_primeFactors_of_squarefree hsq]
  have hsub : m.primeFactors ⊆ F := by
    intro q hq
    rw [Nat.mem_primeFactors] at hq
    exact hpr q hq.1 hq.2.1
  have hdvd := Finset.prod_dvd_prod_of_subset _ _ id hsub
  have hF' : (∏ p ∈ F, id p) = 2 ^ 32 - 1 := by decide
  rw [hF'] at hdvd
  simpa using hdvd

lemma tot_step (a b p : ℕ) (hp : p.Prime) (i : ℕ) (hpi : p - 1 = 2 ^ i) (ha : a ∣ p)
    (hb : ∃ n, Nat.totient b = 2 ^ n) (hcop : Nat.Coprime p b) :
    ∃ n, Nat.totient (a * b) = 2 ^ n := by
  rcases (Nat.dvd_prime hp).mp ha with rfl | rfl
  · simpa using hb
  · obtain ⟨n, hn⟩ := hb
    exact ⟨i + n, by rw [Nat.totient_mul hcop, Nat.totient_prime hp, hpi, hn, pow_add]⟩

lemma rev (d : ℕ) (hd : d ∣ 2 ^ 32 - 1) : ∃ n, Nat.totient d = 2 ^ n := by
  have e : 2 ^ 32 - 1 = 3 * (5 * (17 * (257 * 65537))) := by norm_num
  rw [e] at hd
  obtain ⟨a1, d1, h1, hd1, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨a2, d2, h2, hd2, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd1
  obtain ⟨a3, d3, h3, hd3, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd2
  obtain ⟨a4, a5, h4, h5, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd3
  have b5 : ∃ n, Nat.totient a5 = 2 ^ n := by
    simpa using tot_step a5 1 65537 (by norm_num) 16 (by norm_num) h5 ⟨0, by simp⟩
      (Nat.coprime_one_right _)
  have b4 := tot_step a4 a5 257 (by norm_num) 8 (by norm_num) h4 b5
    (Nat.Coprime.coprime_dvd_right h5 (by norm_num))
  have b3 := tot_step a3 (a4 * a5) 17 (by norm_num) 4 (by norm_num) h3 b4
    (Nat.Coprime.coprime_dvd_right hd3 (by norm_num))
  have b2 := tot_step a2 (a3 * (a4 * a5)) 5 (by norm_num) 2 (by norm_num) h2 b3
    (Nat.Coprime.coprime_dvd_right hd2 (by norm_num))
  exact tot_step a1 (a2 * (a3 * (a4 * a5))) 3 (by norm_num) 1 (by norm_num) h1 b2
    (Nat.Coprime.coprime_dvd_right hd1 (by norm_num))

end OMA.P58213

theorem OMA.solution : type_of% @OMA.S_oeis_a058213.main := by
  intro h
  have hF := OMA.P58213.FP_eq h
  ext m
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨x, hx, ⟨n, hn⟩, rfl⟩
    exact OMA.P58213.odd_part_dvd hF x n hx hn
  · intro hd
    have hodd : ¬ 2 ∣ m := fun h2 => by
      have := h2.trans hd
      norm_num at this
    have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hd)
    refine ⟨m, hm0, OMA.P58213.rev m hd, ?_⟩
    simp [OMA.S_oeis_a058213.oddPart, Nat.factorization_eq_zero_of_not_dvd hodd]
