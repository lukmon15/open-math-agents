import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2_H3_R2

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2_H3_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2_H3_R2.H2 := by
  intro n hn S hS P a ha1
  have hpos : 0 < n := (sum_udiv_of_isUnitaryPerfect hn).1
  have hn0 : n ≠ 0 := hpos.ne'
  have hfac2 : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have hdvd2a : 2 ^ a ∣ n := by
    rw [← hfac2]
    exact pow_factorization_dvd_self hn0 Nat.prime_two
  have h2dvd : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr (by omega)
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hprod_bal := prod_unitary_eq_two_mul hn
  have hsplit_bal : (1 + 2 ^ a) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
      2 * n := by
    rw [← hfac2, Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem]
    exact hprod_bal
  have hn_eq : n = 2 ^ a * (n / 2 ^ a) := (Nat.mul_div_cancel' hdvd2a).symm
  have hdiv_seed : (2 ^ a + 1) ∣ 2 ^ (a + 1) * (n / 2 ^ a) := by
    refine ⟨∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p), ?_⟩
    have hmul : 2 * n = 2 ^ (a + 1) * (n / 2 ^ a) := by
      conv_lhs => rw [hn_eq]
      rw [pow_succ']
      ring
    rw [← hmul, ← hsplit_bal]
    ring
  have h2_dvd_pow : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  have hnot2_seed : ¬ 2 ∣ 2 ^ a + 1 := by
    obtain ⟨t, ht⟩ := h2_dvd_pow
    omega
  have hcop2 : Nat.Coprime (2 ^ a + 1) 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2_seed).symm
  have hcop_pow : Nat.Coprime (2 ^ a + 1) (2 ^ (a + 1)) := hcop2.pow_right (a + 1)
  have hseed_dvd : (2 ^ a + 1) ∣ n / 2 ^ a := hcop_pow.dvd_of_dvd_mul_left hdiv_seed
  obtain ⟨hdisj, hunion⟩ := union_S_P_eq_erase_two hn0 hS
  have hpart : (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p) = n / 2 ^ a := by
    have hP : ∏ p ∈ P, p = ∏ p ∈ P, p ^ n.factorization p := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2.2, pow_one]
    have hself := prod_primeFactors_pow_self hn0
    rw [← Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem,
      hfac2] at hself
    have hdiv : (2 ^ a * ∏ x ∈ n.primeFactors.erase 2, x ^ n.factorization x) / 2 ^ a =
        ∏ x ∈ n.primeFactors.erase 2, x ^ n.factorization x :=
      Nat.mul_div_cancel_left _ (by positivity)
    rw [hself] at hdiv
    rw [hP, ← Finset.prod_union hdisj, hunion, hdiv.symm]
  have hdiv_pos : 0 < n / 2 ^ a :=
    Nat.div_pos (Nat.le_of_dvd hpos hdvd2a) (by positivity)
  have hsupp : (2 ^ a + 1).primeFactors ⊆ S ∪ P := by
    rw [hunion]
    intro r hr
    have hr_pf_div : r ∈ (n / 2 ^ a).primeFactors :=
      Nat.primeFactors_mono hseed_dvd hdiv_pos.ne' hr
    have hr_pf : r ∈ n.primeFactors :=
      Nat.primeFactors_mono (Nat.div_dvd_of_dvd hdvd2a) hn0 hr_pf_div
    have hr_fac_div : (n / 2 ^ a).factorization 2 = 0 := by
      rw [Nat.factorization_div hdvd2a, Finsupp.tsub_apply, Nat.prime_two.factorization_pow,
        Finsupp.single_eq_same, hfac2, Nat.sub_self]
    have hnot2_div : ¬ 2 ∣ n / 2 ^ a := by
      intro h2d
      have h1 := (Nat.prime_two.dvd_iff_one_le_factorization hdiv_pos.ne').mp h2d
      omega
    have hr_ne2 : r ≠ 2 := by
      intro hre
      rw [hre] at hr_pf_div
      exact hnot2_div (Nat.dvd_of_mem_primeFactors hr_pf_div)
    exact Finset.mem_erase.mpr ⟨hr_ne2, hr_pf⟩
  exact ⟨hseed_dvd, hpart, hsupp⟩
