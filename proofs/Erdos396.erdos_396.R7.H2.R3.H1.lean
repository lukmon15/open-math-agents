import OMAReductions.R_Erdos396_erdos_396_R7_H2_R3
import Mathlib

open Finset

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

private lemma legendre_sum_factorial (p : ℕ) [Fact p.Prime] :
    ∀ K m : ℕ, Nat.log p m ≤ K →
      padicValNat p m.factorial = ∑ j ∈ Finset.Icc 1 K, m / p ^ j := by
  have hp : p.Prime := Fact.out
  intro K
  induction K with
  | zero =>
    intro m hm
    have hlt : m < p := by
      by_contra h
      push_neg at h
      have h1 : 1 ≤ Nat.log p m := Nat.le_log_of_pow_le hp.one_lt (by simpa using h)
      omega
    rw [padicValNat_factorial_rec p m, Nat.div_eq_of_lt hlt]
    simp
  | succ K ih =>
    intro m hm
    have hlog_div : Nat.log p (m / p) ≤ K := by
      by_cases hmp : m < p
      · rw [Nat.div_eq_of_lt hmp]; simp
      · push_neg at hmp
        have hpos : 0 < m / p := Nat.div_pos hmp hp.pos
        have hpow : p ^ (Nat.log p (m / p) + 1) ≤ m := by
          rw [pow_succ']
          exact (Nat.mul_le_mul_left p (Nat.pow_log_le_self p hpos.ne')).trans
            (Nat.mul_div_le m p)
        have hle : Nat.log p (m / p) + 1 ≤ Nat.log p m :=
          Nat.le_log_of_pow_le hp.one_lt hpow
        omega
    rw [padicValNat_factorial_rec p m, ih (m / p) hlog_div]
    have hshift :
        ∑ j ∈ Finset.Icc 1 K, (m / p) / p ^ j = ∑ j ∈ Finset.Icc 2 (K + 1), m / p ^ j := by
      refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro a _ b _ h; omega
      · intro b hb; rw [Finset.mem_Icc] at hb; exact ⟨b - 1, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro j _; rw [Nat.div_div_eq_div_mul, pow_succ']
    rw [hshift]
    have hsplit : Finset.Icc 1 (K + 1) = insert 1 (Finset.Icc 2 (K + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), pow_one]

private lemma two_mul_div_eq (n q : ℕ) (hq : 0 < q) :
    (2 * n) / q = 2 * (n / q) + if q ≤ 2 * (n % q) then 1 else 0 := by
  have hdm := Nat.div_add_mod n q
  have hmod := Nat.mod_lt n hq
  split_ifs with h
  · have hmul : q * (2 * (n / q) + 1) = 2 * (q * (n / q)) + q := by ring
    have hsum : 2 * n = q * (2 * (n / q) + 1) + (2 * (n % q) - q) := by omega
    have hrem : 2 * (n % q) - q < q := by omega
    rw [hsum, Nat.mul_add_div hq, Nat.div_eq_of_lt hrem, add_zero]
  · have hmul : q * (2 * (n / q)) = 2 * (q * (n / q)) := by ring
    have hsum : 2 * n = q * (2 * (n / q)) + 2 * (n % q) := by omega
    have hrem : 2 * (n % q) < q := by omega
    rw [hsum, Nat.mul_add_div hq, Nat.div_eq_of_lt hrem, add_zero]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R7_H2_R3.H1 := by
  intro p n hp
  haveI : Fact p.Prime := ⟨hp⟩
  set K := Nat.log p (2 * n)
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
  have hleg_cb :
      (p - 1) * padicValNat p n.centralBinom + (Nat.digits p (2 * n)).sum =
        2 * (Nat.digits p n).sum := by
    rw [hval] at h2n; linarith
  have hs2n : padicValNat p (2 * n).factorial = ∑ j ∈ Finset.Icc 1 K, (2 * n) / p ^ j :=
    legendre_sum_factorial p K (2 * n) le_rfl
  have hsn : padicValNat p n.factorial = ∑ j ∈ Finset.Icc 1 K, n / p ^ j :=
    legendre_sum_factorial p K n (Nat.log_mono_right (by omega))
  have hsum_eq :
      ∑ j ∈ Finset.Icc 1 K, (2 * n) / p ^ j =
        2 * (∑ j ∈ Finset.Icc 1 K, n / p ^ j) +
          ((Finset.Icc 1 K).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
    have hterm : ∀ j ∈ Finset.Icc 1 K,
        (2 * n) / p ^ j = 2 * (n / p ^ j) + if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0 :=
      fun j _ => two_mul_div_eq n (p ^ j) (pow_pos hp.pos j)
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_boole, Nat.cast_id]
  have hcb_card :
      padicValNat p n.centralBinom =
        ((Finset.Icc 1 K).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
    omega
  have hcard_le :
      ((Finset.range (Nat.log p n + 1)).filter (fun r => p ≤ 2 * ((n / p ^ r) % p))).card ≤
        ((Finset.Icc 1 K).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
    refine Finset.card_le_card_of_injOn (fun r => r + 1) ?_ ?_
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hr ⊢
      obtain ⟨_, hdig⟩ := hr
      have hpr_pos : 0 < p ^ r := pow_pos hp.pos r
      have hq_eq : (n / p ^ r) % p = (n % p ^ (r + 1)) / p ^ r := by
        have hdm := Nat.div_add_mod n (p ^ (r + 1))
        have hmod_lt : n % p ^ (r + 1) < p ^ (r + 1) := Nat.mod_lt n (pow_pos hp.pos (r + 1))
        have hdiv_r : n / p ^ r = p * (n / p ^ (r + 1)) + (n % p ^ (r + 1)) / p ^ r := by
          have h1 : n = p ^ r * (p * (n / p ^ (r + 1))) + n % p ^ (r + 1) := by
            calc
              n = p ^ (r + 1) * (n / p ^ (r + 1)) + n % p ^ (r + 1) := hdm.symm
              _ = p ^ r * (p * (n / p ^ (r + 1))) + n % p ^ (r + 1) := by rw [pow_succ]; ring
          conv_lhs => rw [h1]
          rw [Nat.mul_add_div hpr_pos]
        rw [hdiv_r, Nat.mul_add_mod, Nat.mod_eq_of_lt]
        rw [Nat.div_lt_iff_lt_mul hpr_pos]
        simpa [pow_succ'] using hmod_lt
      have hcarry : p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
        have h1 : ((n % p ^ (r + 1)) / p ^ r) * p ^ r ≤ n % p ^ (r + 1) :=
          Nat.div_mul_le_self _ _
        calc
          p ^ (r + 1) = p * p ^ r := pow_succ' p r
          _ ≤ (2 * ((n / p ^ r) % p)) * p ^ r := Nat.mul_le_mul_right (p ^ r) hdig
          _ = 2 * (((n / p ^ r) % p) * p ^ r) := by ring
          _ = 2 * (((n % p ^ (r + 1)) / p ^ r) * p ^ r) := by rw [hq_eq]
          _ ≤ 2 * (n % p ^ (r + 1)) := Nat.mul_le_mul_left 2 h1
      have hle2n : p ^ (r + 1) ≤ 2 * n := hcarry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n _))
      have hlog : r + 1 ≤ K := Nat.le_log_of_pow_le hp.one_lt hle2n
      exact ⟨⟨by omega, hlog⟩, hcarry⟩
    · intro a _ b _ h; exact Nat.succ.inj h
  have hmul :
      (p - 1) * ((Finset.range (Nat.log p n + 1)).filter (fun r => p ≤ 2 * ((n / p ^ r) % p))).card ≤
        (p - 1) * padicValNat p n.centralBinom := by
    rw [hcb_card]
    exact Nat.mul_le_mul_left (p - 1) hcard_le
  omega
