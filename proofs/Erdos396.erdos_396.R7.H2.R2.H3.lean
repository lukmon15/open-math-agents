import OMAReductions.R_Erdos396_erdos_396_R7_H2_R2
import Mathlib

open Finset

private lemma padicValNat_factorial_eq_sum (p : ℕ) [Fact p.Prime] :
    ∀ m : ℕ, ∑ i ∈ Finset.range m, padicValNat p (i + 1) = padicValNat p m.factorial := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (by positivity) (Nat.factorial_ne_zero m), add_comm]

private lemma padicValNat_factorial_rec (p : ℕ) [Fact p.Prime] :
    ∀ n : ℕ, padicValNat p n.factorial = n / p + padicValNat p (n / p).factorial := by
  have hp : p.Prime := Fact.out
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, padicValNat.mul (by positivity) (Nat.factorial_ne_zero n), ih]
    by_cases hdiv : p ∣ n + 1
    · obtain ⟨q, hq⟩ := hdiv
      have hq_pos : 0 < q := by
        rcases eq_or_ne q 0 with rfl | hne
        · simp at hq
        · omega
      have hdiv_succ : (n + 1) / p = q := by
        rw [hq, Nat.mul_div_cancel_left q hp.pos]
      have hdiv_n : n / p = q - 1 := by
        have h1 : n = p * (q - 1) + (p - 1) := by
          have := hp.pos
          zify [hq_pos, this]
          have hq' : (n : ℤ) + 1 = (p : ℤ) * (q : ℤ) := by exact_mod_cast hq
          linarith
        rw [h1, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by have := hp.pos; omega), add_zero]
      have hval_succ : padicValNat p (n + 1) = 1 + padicValNat p q := by
        rw [hq, padicValNat.mul hp.ne_zero hq_pos.ne', padicValNat.self hp.one_lt]
      have hq_fact : q.factorial = q * (q - 1).factorial := by
        cases q with
        | zero => omega
        | succ m => simpa using Nat.factorial_succ m
      rw [hdiv_succ, hdiv_n, hval_succ, hq_fact,
        padicValNat.mul hq_pos.ne' (Nat.factorial_ne_zero (q - 1))]
      omega
    · have hval0 : padicValNat p (n + 1) = 0 := padicValNat.eq_zero_of_not_dvd hdiv
      have hmod_lt : n % p + 1 < p := by
        have hmod_ne : (n + 1) % p ≠ 0 := fun h => hdiv (Nat.dvd_of_mod_eq_zero h)
        have hlt2 := Nat.mod_lt n hp.pos
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt hlt2) with h | h
        · exact h
        · exfalso
          apply hmod_ne
          have hsum : n + 1 = p * (n / p + 1) := by have := Nat.div_add_mod n p; linarith
          rw [hsum, Nat.mul_mod_right]
      have hdiv_eq : (n + 1) / p = n / p := by
        have hsum : n + 1 = p * (n / p) + (n % p + 1) := by have := Nat.div_add_mod n p; omega
        rw [hsum, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hmod_lt, add_zero]
      rw [hval0, hdiv_eq]
      omega

private lemma legendre_digits_factorial (p : ℕ) (hp : p.Prime) :
    ∀ n : ℕ, (p - 1) * padicValNat p n.factorial + (Nat.digits p n).sum = n := by
  haveI : Fact p.Prime := ⟨hp⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hlt : n / p < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt
      have hih := ih (n / p) hlt
      have hdig : (Nat.digits p n).sum = n % p + (Nat.digits p (n / p)).sum := by
        rw [Nat.digits_def' hp.one_lt (Nat.pos_of_ne_zero hn), List.sum_cons]
      rw [padicValNat_factorial_rec p n, hdig]
      have hdm := Nat.div_add_mod n p
      have hp1 : 1 ≤ p := hp.one_lt.le
      zify [hp1] at hih hdm ⊢
      linarith

private lemma legendre_centralBinom_digits (p n : ℕ) (hp : p.Prime) :
    (p - 1) * padicValNat p n.centralBinom + (Nat.digits p (2 * n)).sum =
      2 * (Nat.digits p n).sum := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h2n := legendre_digits_factorial p hp (2 * n)
  have hn := legendre_digits_factorial p hp n
  have hcb : (2 * n).factorial = n.centralBinom * (n.factorial * n.factorial) := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    have hsub : 2 * n - n = n := by omega
    rw [hsub] at h
    linarith
  have hval : padicValNat p (2 * n).factorial =
      padicValNat p n.centralBinom + 2 * padicValNat p n.factorial := by
    rw [hcb, padicValNat.mul (Nat.centralBinom_pos n).ne'
        (mul_ne_zero (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n)),
      padicValNat.mul (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n)]
    ring
  rw [hval] at h2n
  linarith

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R7_H2_R2.H3 := by
  intro k B hB2 hkB
  let P := ∏ p ∈ (Finset.range (B + 1)).filter Nat.Prime, p
  let M := (k + 1).factorial * P
  have h2mem : 2 ∈ (Finset.range (B + 1)).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
  have hPpos : 0 < P :=
    Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.pos
  have hP2 : 2 ≤ P := Nat.le_of_dvd hPpos (Finset.dvd_prod_of_mem _ h2mem)
  have hMlt : k + 1 < M := by
    have h1 := Nat.mul_le_mul (Nat.self_le_factorial (k + 1)) hP2
    dsimp [M]
    omega
  refine ⟨hMlt, ?_, ?_⟩
  · intro p hp hpdvd
    rcases hp.dvd_mul.mp hpdvd with hfac | hprim
    · exact (hp.dvd_factorial.mp hfac).trans (by omega)
    · have hmem := (Prime.dvd_finset_prod_iff hp.prime _).mp hprim
      obtain ⟨q, hq, hpq⟩ := hmem
      have hq_info := Finset.mem_filter.mp hq
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_info.2).mp hpq
      have hq_le : q ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq_info.1)
      omega
  · intro t p hp hpB
    haveI : Fact p.Prime := ⟨hp⟩
    let n := M * (t + 1) - 1
    have hMpos : 0 < M * (t + 1) := Nat.mul_pos (by omega) (Nat.succ_pos t)
    have hn1 : n + 1 = M * (t + 1) := by dsimp [n]; omega
    have hkn : k < n := by
      have h1 : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
      dsimp [n]
      omega
    have hMdiv : M ∣ n + 1 := by rw [hn1]; exact dvd_mul_right M (t + 1)
    have hfact_pow : p ^ padicValNat p (k + 1).factorial ∣ (k + 1).factorial :=
      pow_padicValNat_dvd
    have hp_prim : p ∣ P :=
      Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)
    have hpow1 : p ^ (padicValNat p (k + 1).factorial + 1) ∣ n + 1 := by
      rw [pow_succ]
      exact (Nat.mul_dvd_mul hfact_pow hp_prim).trans hMdiv
    have hsum_eq :
        ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) = padicValNat p (k + 1).factorial := by
      rw [← padicValNat_factorial_eq_sum p (k + 1)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hi_ne : i + 1 ≠ 0 := by omega
      have hni_ne : n - i ≠ 0 := by omega
      set v := padicValNat p (i + 1)
      have hv_le : v ≤ padicValNat p (k + 1).factorial :=
        (padicValNat_dvd_iff_le (Nat.factorial_ne_zero (k + 1))).mp
          (pow_padicValNat_dvd.trans (Nat.dvd_factorial (by omega) (by omega)))
      have hps : p ^ (v + 1) ∣ n + 1 :=
        (Nat.pow_dvd_pow p (by omega : v + 1 ≤ padicValNat p (k + 1).factorial + 1)).trans hpow1
      have hpi : p ^ v ∣ i + 1 := pow_padicValNat_dvd
      have hni_not : ¬ p ^ (v + 1) ∣ i + 1 := by
        rw [padicValNat_dvd_iff_le hi_ne]; omega
      have hsplit : (n - i) + (i + 1) = n + 1 := by omega
      have hpni : p ^ v ∣ n - i := by
        have hsum : p ^ v ∣ (n - i) + (i + 1) := by
          rw [hsplit]; exact (Nat.pow_dvd_pow p (Nat.le_succ v)).trans hps
        exact (Nat.dvd_add_iff_left hpi).2 hsum
      have hpni_not : ¬ p ^ (v + 1) ∣ n - i := by
        intro h
        apply hni_not
        rw [← hsplit] at hps
        exact (Nat.dvd_add_iff_right h).2 hps
      have h1 := (padicValNat_dvd_iff_le hni_ne).mp hpni
      have h2 : ¬ v + 1 ≤ padicValNat p (n - i) := fun h =>
        hpni_not ((padicValNat_dvd_iff_le hni_ne).mpr h)
      omega
    change (p - 1) * (∑ i ∈ Finset.range (k + 1), padicValNat p (n - i)) +
      (Nat.digits p (2 * n)).sum ≤ 2 * (Nat.digits p n).sum
    rw [hsum_eq]
    have hpow0 : p ^ padicValNat p (k + 1).factorial ∣ n.centralBinom :=
      ((Nat.pow_dvd_pow p (Nat.le_succ _)).trans hpow1).trans (Nat.succ_dvd_centralBinom n)
    have hle : padicValNat p (k + 1).factorial ≤ padicValNat p n.centralBinom :=
      (padicValNat_dvd_iff_le (Nat.centralBinom_pos n).ne').mp hpow0
    have hleg := legendre_centralBinom_digits p n hp
    have hmul : (p - 1) * padicValNat p (k + 1).factorial ≤
        (p - 1) * padicValNat p n.centralBinom := Nat.mul_le_mul_left (p - 1) hle
    omega
