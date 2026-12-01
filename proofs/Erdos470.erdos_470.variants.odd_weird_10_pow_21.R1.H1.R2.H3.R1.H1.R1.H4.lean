import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

namespace OMA.OddWeirdSixNo5No7

open Finset ArithmeticFunction
open scoped BigOperators

/- ### Section 1: Power sums and basic divisor-sum identities -/

private def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

private lemma powerSum_succ_eq (p e : ℕ) : powerSum p (e + 1) = 1 + p * powerSum p e := by
  induction e with
  | zero => simp [powerSum]
  | succ k ih =>
    calc powerSum p (k + 1 + 1)
        = powerSum p (k + 1) + p ^ (k + 1 + 1) := rfl
      _ = (1 + p * powerSum p k) + p ^ (k + 1 + 1) := by rw [ih]
      _ = 1 + p * (powerSum p k + p ^ (k + 1)) := by ring
      _ = 1 + p * powerSum p (k + 1) := rfl

private lemma powerSum_eq_sum (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

private lemma powerSum_eq_sigma {p : ℕ} (hp : p.Prime) (e : ℕ) :
    powerSum p e = ∑ d ∈ (p ^ e).divisors, d := by
  rw [powerSum_eq_sum, ← sigma_one_apply, sigma_one_apply_prime_pow hp]

private lemma powerSum_pos (p e : ℕ) : 0 < powerSum p e := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum]; omega

private lemma powerSum_mul_sub_lt {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    powerSum p e * (p - 1) < p ^ (e + 1) := by
  induction e with
  | zero => simp [powerSum]; omega
  | succ e ih =>
    rw [powerSum, add_mul]
    have hmul : p ^ (e + 1) * (p - 1) = p ^ (e + 1 + 1) - p ^ (e + 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ]
    have hle : p ^ (e + 1) ≤ p ^ (e + 1 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

private lemma powerSum_le_ceil_mul {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    powerSum p e * (p - 1) ≤ p * p ^ e := by
  have h := powerSum_mul_sub_lt hp e
  rw [pow_succ'] at h
  omega

private lemma powerSum_step_le_ceil {p b e : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) :
    powerSum p e * (b - 1) ≤ b * p ^ e := by
  have hps := powerSum_le_ceil_mul (hb.trans hbp) e
  have hrat : p * (b - 1) ≤ b * (p - 1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, mul_one, mul_one, Nat.mul_comm p b]
    omega
  have hp1 : 0 < p - 1 := by omega
  apply Nat.le_of_mul_le_mul_right _ hp1
  calc powerSum p e * (b - 1) * (p - 1)
      = (powerSum p e * (p - 1)) * (b - 1) := by ring
    _ ≤ (p * p ^ e) * (b - 1) := Nat.mul_le_mul_right _ hps
    _ = (p * (b - 1)) * p ^ e := by ring
    _ ≤ (b * (p - 1)) * p ^ e := Nat.mul_le_mul_right _ hrat
    _ = b * p ^ e * (p - 1) := by ring

private lemma sigma_eq_prod_five {m p1 p2 p3 p4 p5 e1 e2 e3 e4 e5 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hm : m = p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) :
    ∑ d ∈ m.divisors, d =
      powerSum p1 e1 * powerSum p2 e2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 := by
  have cop : ∀ a b ea eb, Nat.Prime a → Nat.Prime b → a < b → (a ^ ea).Coprime (b ^ eb) :=
    fun a b ea eb ha hb hlt => Nat.coprime_pow_primes ea eb ha hb hlt.ne
  have c12 := cop p1 p2 e1 e2 hp1 hp2 h12
  have c123 : (p1 ^ e1 * p2 ^ e2).Coprime (p3 ^ e3) :=
    (cop p1 p3 e1 e3 hp1 hp3 (h12.trans h23)).mul_left (cop p2 p3 e2 e3 hp2 hp3 h23)
  have c1234 : (p1 ^ e1 * p2 ^ e2 * p3 ^ e3).Coprime (p4 ^ e4) :=
    ((cop p1 p4 e1 e4 hp1 hp4 ((h12.trans h23).trans h34)).mul_left
      (cop p2 p4 e2 e4 hp2 hp4 (h23.trans h34))).mul_left (cop p3 p4 e3 e4 hp3 hp4 h34)
  have c12345 : (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4).Coprime (p5 ^ e5) :=
    (((cop p1 p5 e1 e5 hp1 hp5 (((h12.trans h23).trans h34).trans h45)).mul_left
      (cop p2 p5 e2 e5 hp2 hp5 ((h23.trans h34).trans h45))).mul_left
      (cop p3 p5 e3 e5 hp3 hp5 (h34.trans h45))).mul_left (cop p4 p5 e4 e5 hp4 hp5 h45)
  rw [hm, c12345.sum_divisors_mul, c1234.sum_divisors_mul, c123.sum_divisors_mul,
    c12.sum_divisors_mul, powerSum_eq_sigma hp1, powerSum_eq_sigma hp2,
    powerSum_eq_sigma hp3, powerSum_eq_sigma hp4, powerSum_eq_sigma hp5]

private lemma deficient_sum_divisors {n : ℕ} (h : n.Deficient) : ∑ d ∈ n.divisors, d < 2 * n := by
  have h1 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  unfold Nat.Deficient at h
  omega

private lemma sigma_eq_prod_six {n p1 p2 p3 p4 p5 p6 : ℕ}
    (hn : n ≠ 0) (hs : n.primeFactors.sort = [p1, p2, p3, p4, p5, p6]) :
    n = p1 ^ n.factorization p1 * p2 ^ n.factorization p2 * p3 ^ n.factorization p3 *
        p4 ^ n.factorization p4 * p5 ^ n.factorization p5 * p6 ^ n.factorization p6 ∧
    (∑ d ∈ n.divisors, d) =
      powerSum p1 (n.factorization p1) * powerSum p2 (n.factorization p2) *
      powerSum p3 (n.factorization p3) * powerSum p4 (n.factorization p4) *
      powerSum p5 (n.factorization p5) * powerSum p6 (n.factorization p6) := by
  have hnd : ([p1, p2, p3, p4, p5, p6] : List ℕ).Nodup := hs ▸ Finset.sort_nodup n.primeFactors _
  have hlist_prod : ∀ (f : ℕ → ℕ), (∏ p ∈ n.primeFactors, f p) =
      f p1 * f p2 * f p3 * f p4 * f p5 * f p6 := by
    intro f
    rw [← Finset.sort_toFinset (r := (· ≤ ·)) n.primeFactors, hs, List.prod_toFinset _ hnd]
    simp [mul_assoc]
  have hprod : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
    Nat.prod_primeFactors_pow_factorization hn
  have hsig : ∑ d ∈ n.divisors, d = ∏ p ∈ n.primeFactors, powerSum p (n.factorization p) := by
    rw [← sigma_one_apply, sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
    apply Finset.prod_congr rfl
    intro p _
    rw [powerSum_eq_sum]
    simp
  exact ⟨hprod.trans (hlist_prod _), hsig.trans (hlist_prod _)⟩

private lemma ceil_bound_six {n p1 p2 p3 p4 p5 p6 b1 b2 b3 b4 b5 b6 : ℕ}
    (hn : n ≠ 0) (ha : n.Abundant)
    (hs : n.primeFactors.sort = [p1, p2, p3, p4, p5, p6])
    (h1 : 2 ≤ b1 ∧ b1 ≤ p1) (h2 : 2 ≤ b2 ∧ b2 ≤ p2) (h3 : 2 ≤ b3 ∧ b3 ≤ p3)
    (h4 : 2 ≤ b4 ∧ b4 ≤ p4) (h5 : 2 ≤ b5 ∧ b5 ≤ p5) (h6 : 2 ≤ b6 ∧ b6 ≤ p6) :
    2 * ((b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1)) <
      b1 * b2 * b3 * b4 * b5 * b6 := by
  obtain ⟨hneq, hseq⟩ := sigma_eq_prod_six hn hs
  have hab : 2 * n < ∑ d ∈ n.divisors, d := (Nat.abundant_iff_sum_divisors).mp ha
  have s1 := powerSum_step_le_ceil (e := n.factorization p1) h1.1 h1.2
  have s2 := powerSum_step_le_ceil (e := n.factorization p2) h2.1 h2.2
  have s3 := powerSum_step_le_ceil (e := n.factorization p3) h3.1 h3.2
  have s4 := powerSum_step_le_ceil (e := n.factorization p4) h4.1 h4.2
  have s5 := powerSum_step_le_ceil (e := n.factorization p5) h5.1 h5.2
  have s6 := powerSum_step_le_ceil (e := n.factorization p6) h6.1 h6.2
  have hprod :
      (∑ d ∈ n.divisors, d) * ((b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1)) ≤
      (b1 * b2 * b3 * b4 * b5 * b6) * n := by
    calc (∑ d ∈ n.divisors, d) * ((b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1))
        = (powerSum p1 (n.factorization p1) * (b1 - 1)) * (powerSum p2 (n.factorization p2) * (b2 - 1)) *
          (powerSum p3 (n.factorization p3) * (b3 - 1)) * (powerSum p4 (n.factorization p4) * (b4 - 1)) *
          (powerSum p5 (n.factorization p5) * (b5 - 1)) * (powerSum p6 (n.factorization p6) * (b6 - 1)) := by
            rw [hseq]; ring
      _ ≤ (b1 * p1 ^ n.factorization p1) * (b2 * p2 ^ n.factorization p2) * (b3 * p3 ^ n.factorization p3) *
          (b4 * p4 ^ n.factorization p4) * (b5 * p5 ^ n.factorization p5) * (b6 * p6 ^ n.factorization p6) := by
            gcongr
      _ = (b1 * b2 * b3 * b4 * b5 * b6) * n := by (conv_rhs => rw [hneq]); ring
  have hpos : 0 < (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1) := by
    have : 0 < b1 - 1 := by omega
    have : 0 < b2 - 1 := by omega
    have : 0 < b3 - 1 := by omega
    have : 0 < b4 - 1 := by omega
    have : 0 < b5 - 1 := by omega
    have : 0 < b6 - 1 := by omega
    positivity
  have hlt : 2 * ((b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1)) * n <
      (b1 * b2 * b3 * b4 * b5 * b6) * n := by
    calc 2 * ((b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1)) * n
        = (2 * n) * ((b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1)) := by ring
      _ < (∑ d ∈ n.divisors, d) * ((b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1) * (b5 - 1) * (b6 - 1)) :=
          Nat.mul_lt_mul_of_pos_right hab hpos
      _ ≤ (b1 * b2 * b3 * b4 * b5 * b6) * n := hprod
  exact Nat.lt_of_mul_lt_mul_right hlt

/- ### Section 2: Prime Support Classification -/

private lemma prime_in_19_41 {p : ℕ} (hp : p.Prime) (h1 : 19 ≤ p) (h2 : p < 41) :
    p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 := by
  interval_cases p <;> first | omega | exact absurd hp (by decide)

private lemma prime_in_23_37 {p : ℕ} (hp : p.Prime) (h1 : 23 ≤ p) (h2 : p < 37) :
    p = 23 ∨ p = 29 ∨ p = 31 := by
  interval_cases p <;> first | omega | exact absurd hp (by decide)

private lemma next_prime_ge {p : ℕ} (b c : ℕ) (hp : p.Prime) (hge : b ≤ p)
    (hskip : ∀ k, b ≤ k → k < c → ¬ k.Prime) : c ≤ p := by
  by_contra! hlt
  exact hskip p hge hlt hp

private lemma classify_support {n : ℕ} (ho : Odd n) (ha : n.Abundant)
    (hc : n.primeFactors.card = 6) (h3 : 2 ≤ n.factorization 3)
    (hn5 : ¬ 5 ∣ n) (hn7 : ¬ 7 ∣ n) (h11 : 11 ∣ n) :
    ∃ p3 p4 p5 p6,
      n.primeFactors.sort = [3, 11, p3, p4, p5, p6] ∧
      p6.Prime ∧ p5 < p6 ∧
      ((p3 = 13 ∧ p4 = 17 ∧ p5 = 19) ∨
       (p3 = 13 ∧ p4 = 17 ∧ p5 = 23) ∨
       (p3 = 13 ∧ p4 = 17 ∧ p5 = 29) ∨
       (p3 = 13 ∧ p4 = 17 ∧ p5 = 31) ∨
       (p3 = 13 ∧ p4 = 17 ∧ p5 = 37) ∨
       (p3 = 13 ∧ p4 = 19 ∧ p5 = 23) ∨
       (p3 = 13 ∧ p4 = 19 ∧ p5 = 29) ∨
       (p3 = 13 ∧ p4 = 19 ∧ p5 = 31) ∨
       (p3 = 13 ∧ p4 = 23 ∧ p5 = 29) ∨
       (p3 = 17 ∧ p4 = 19 ∧ p5 = 23)) := by
  have hn : n ≠ 0 := ha.pos.ne'
  have hlen : n.primeFactors.sort.length = 6 := by simpa using hc
  obtain ⟨p1, l1, h1, hl1⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨p2, l2, h2, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨p3, l3, h3l, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨p4, l4, h4, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain ⟨p5, l5, h5, hl5⟩ := List.length_eq_succ_iff.mp hl4
  obtain ⟨p6, l6, h6, hl6⟩ := List.length_eq_succ_iff.mp hl5
  have hs : n.primeFactors.sort = [p1, p2, p3, p4, p5, p6] := by
    rw [← h1, ← h2, ← h3l, ← h4, ← h5, ← h6, List.length_eq_zero_iff.mp hl6]
  have hpw := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
  rw [hs] at hpw
  have hlt12 : p1 < p2 := (List.pairwise_cons.mp hpw).1 p2 (by simp)
  have hlt23 : p2 < p3 := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 p3 (by simp)
  have hlt34 : p3 < p4 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2).1 p4 (by simp)
  have hlt45 : p4 < p5 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2).2).1 p5 (by simp)
  have hlt56 : p5 < p6 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2).2).2).1 p6 (by simp)
  have mem : ∀ p, p ∈ ([p1, p2, p3, p4, p5, p6] : List ℕ) → p.Prime ∧ p ∣ n ∧ Odd p := by
    intro p hp
    have hpf : p ∈ n.primeFactors := by
      rw [← Finset.mem_sort (r := (· ≤ ·)), hs]
      exact hp
    have hd := Nat.dvd_of_mem_primeFactors hpf
    exact ⟨Nat.prime_of_mem_primeFactors hpf, hd, ho.of_dvd_nat hd⟩
  have hp1 := mem p1 (by simp); have hp2 := mem p2 (by simp); have hp3 := mem p3 (by simp)
  have hp4 := mem p4 (by simp); have hp5 := mem p5 (by simp); have hp6 := mem p6 (by simp)
  have inS : ∀ p, p.Prime → p ∣ n → p ∈ ([p1, p2, p3, p4, p5, p6] : List ℕ) := by
    intro p hp hd
    have hpf : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩
    rw [← hs]
    exact (Finset.mem_sort (r := (· ≤ ·))).mpr hpf
  have h3dvd : 3 ∣ n := by
    have h := (Nat.prime_three.pow_dvd_iff_le_factorization (k := 1) hn).mpr (by omega)
    simpa using h
  have hp1_eq : p1 = 3 := by
    have h3in := inS 3 Nat.prime_three h3dvd
    have hp1ge : 3 ≤ p1 := by obtain ⟨k, hk⟩ := hp1.2.2; have := hp1.1.two_le; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h3in
    omega
  subst hp1_eq
  have hp2_eq : p2 = 11 := by
    have h11in := inS 11 (by decide) h11
    have hne5 : p2 ≠ 5 := fun h => hn5 (h ▸ hp2.2.1)
    have hne7 : p2 ≠ 7 := fun h => hn7 (h ▸ hp2.2.1)
    have hne9 : p2 ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ hp2.1)
    have hp2ge : 11 ≤ p2 := by obtain ⟨k, hk⟩ := hp2.2.2; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h11in
    omega
  subst hp2_eq
  refine ⟨p3, p4, p5, p6, hs, hp6.1, hlt56, ?_⟩
  have hp3ge : 13 ≤ p3 := next_prime_ge 12 13 hp3.1 (by omega) (by intro k h1 h2; interval_cases k <;> decide)
  have hp3lt : p3 < 19 := by
    by_contra! h19
    have h23 := next_prime_ge 20 23 hp4.1 (by omega) (by intro k h1 h2; interval_cases k <;> decide)
    have h29 := next_prime_ge 24 29 hp5.1 (by omega) (by intro k h1 h2; interval_cases k <;> decide)
    have h31 := next_prime_ge 30 31 hp6.1 (by omega) (by intro k h1 h2; interval_cases k <;> decide)
    have hb := ceil_bound_six hn ha hs ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩
      ⟨by decide, h19⟩ ⟨by decide, h23⟩ ⟨by decide, h29⟩ ⟨by decide, h31⟩
    norm_num at hb
  have hp3_cases : p3 = 13 ∨ p3 = 17 := by
    interval_cases p3 <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hp3.1 (by decide)
  rcases hp3_cases with rfl | rfl
  · have hp4ge : 17 ≤ p4 := next_prime_ge 14 17 hp4.1 (by omega) (by intro k h1 h2; interval_cases k <;> decide)
    have hp4lt : p4 < 29 := by
      by_contra! h29
      have h31 := next_prime_ge 30 31 hp5.1 (by omega) (by intro k h1 h2; interval_cases k <;> decide)
      have h37 := next_prime_ge 32 37 hp6.1 (by omega) (by intro k h1 h2; interval_cases k <;> decide)
      have hb := ceil_bound_six hn ha hs ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩
        ⟨by decide, le_rfl⟩ ⟨by decide, h29⟩ ⟨by decide, h31⟩ ⟨by decide, h37⟩
      norm_num at hb
    have hp4_cases : p4 = 17 ∨ p4 = 19 ∨ p4 = 23 := by
      interval_cases p4 <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact absurd hp4.1 (by decide)
    rcases hp4_cases with rfl | rfl | rfl
    · have hp5ge : 19 ≤ p5 := next_prime_ge 18 19 hp5.1 (by omega) (by intro k h1 h2; interval_cases k <;> decide)
      have hp5lt : p5 < 41 := by
        by_contra! h41
        have h43 := next_prime_ge 42 43 hp6.1 (by omega) (by intro k h1 h2; interval_cases k <;> decide)
        have hb := ceil_bound_six hn ha hs ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩
          ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩ ⟨by decide, h41⟩ ⟨by decide, h43⟩
        norm_num at hb
      have hp5c := prime_in_19_41 hp5.1 hp5ge hp5lt
      rcases hp5c with rfl | rfl | rfl | rfl | rfl <;> simp
    · have hp5ge : 23 ≤ p5 := next_prime_ge 20 23 hp5.1 (by omega) (by intro k h1 h2; interval_cases k <;> decide)
      have hp5lt : p5 < 37 := by
        by_contra! h37
        have h41 := next_prime_ge 38 41 hp6.1 (by omega) (by intro k h1 h2; interval_cases k <;> decide)
        have hb := ceil_bound_six hn ha hs ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩
          ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩ ⟨by decide, h37⟩ ⟨by decide, h41⟩
        norm_num at hb
      have hp5c := prime_in_23_37 hp5.1 hp5ge hp5lt
      rcases hp5c with rfl | rfl | rfl <;> simp
    · have hp5ge : 29 ≤ p5 := next_prime_ge 24 29 hp5.1 (by omega) (by intro k h1 h2; interval_cases k <;> decide)
      have hp5lt : p5 < 31 := by
        by_contra! h31
        have h37 := next_prime_ge 32 37 hp6.1 (by omega) (by intro k h1 h2; interval_cases k <;> decide)
        have hb := ceil_bound_six hn ha hs ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩
          ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩ ⟨by decide, h31⟩ ⟨by decide, h37⟩
        norm_num at hb
      have hp5c : p5 = 29 := by
        interval_cases p5 <;> first | rfl | exact absurd hp5.1 (by decide)
      subst hp5c; simp
  · have hp4ge : 19 ≤ p4 := next_prime_ge 18 19 hp4.1 (by omega) (by intro k h1 h2; interval_cases k <;> decide)
    have hp4lt : p4 < 23 := by
      by_contra! h23
      have h29 := next_prime_ge 24 29 hp5.1 (by omega) (by intro k h1 h2; interval_cases k <;> decide)
      have h31 := next_prime_ge 30 31 hp6.1 (by omega) (by intro k h1 h2; interval_cases k <;> decide)
      have hb := ceil_bound_six hn ha hs ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩
        ⟨by decide, le_rfl⟩ ⟨by decide, h23⟩ ⟨by decide, h29⟩ ⟨by decide, h31⟩
      norm_num at hb
    have hp4_eq : p4 = 19 := by interval_cases p4 <;> first | rfl | exact absurd hp4.1 (by decide)
    subst hp4_eq
    have hp5ge : 23 ≤ p5 := next_prime_ge 20 23 hp5.1 (by omega) (by intro k h1 h2; interval_cases k <;> decide)
    have hp5lt : p5 < 29 := by
      by_contra! h29
      have h31 := next_prime_ge 30 31 hp6.1 (by omega) (by intro k h1 h2; interval_cases k <;> decide)
      have hb := ceil_bound_six hn ha hs ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩
        ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩ ⟨by decide, h29⟩ ⟨by decide, h31⟩
      norm_num at hb
    have hp5_eq : p5 = 23 := by interval_cases p5 <;> first | rfl | exact absurd hp5.1 (by decide)
    subst hp5_eq
    simp

/- ### Section 3: Subset-sum coverage, scaling, dense divisors, and bridging -/

private def IsSubsetSum (S : Finset ℕ) (k : ℕ) : Prop :=
  ∃ T ⊆ S, ∑ d ∈ T, d = k

private lemma isSubsetSum_mono {S₁ S₂ : Finset ℕ} (h : S₁ ⊆ S₂) {k : ℕ}
    (hk : IsSubsetSum S₁ k) : IsSubsetSum S₂ k := by
  obtain ⟨T, hT, rfl⟩ := hk
  exact ⟨T, hT.trans h, rfl⟩

private lemma isSubsetSum_compl {S : Finset ℕ} {k : ℕ} (hk : IsSubsetSum S k) :
    IsSubsetSum S ((∑ d ∈ S, d) - k) := by
  obtain ⟨T, hT, rfl⟩ := hk
  refine ⟨S \ T, sdiff_subset, ?_⟩
  have := Finset.sum_sdiff hT (f := fun d : ℕ => d)
  omega

private lemma isSubsetSum_insert_extend {S : Finset ℕ} {A B x : ℕ}
    (hx : x ∉ S) (hcov : ∀ k, A ≤ k → k ≤ B → IsSubsetSum S k)
    (hle : x ≤ B - A + 1) (hAB : A ≤ B) :
    ∀ k, A ≤ k → k ≤ B + x → IsSubsetSum (insert x S) k := by
  intro k hkA hkB
  by_cases h : k ≤ B
  · exact isSubsetSum_mono (subset_insert x S) (hcov k hkA h)
  · obtain ⟨T, hT, hsum⟩ := hcov (k - x) (by omega) (by omega)
    refine ⟨insert x T, insert_subset_insert x hT, ?_⟩
    rw [sum_insert (fun hmem => hx (hT hmem)), hsum]
    omega

private def canSumList : List ℕ → ℕ → Bool
  | [], k => k == 0
  | d :: ds, k => canSumList ds k || (decide (d ≤ k) && canSumList ds (k - d))

private lemma canSumList_sound {ds : List ℕ} (hnd : ds.Nodup) {k : ℕ}
    (h : canSumList ds k = true) : IsSubsetSum ds.toFinset k := by
  induction ds generalizing k with
  | nil =>
    simp only [canSumList, beq_iff_eq] at h
    exact ⟨∅, empty_subset _, by simp [h]⟩
  | cons d ds ih =>
    obtain ⟨hd, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [canSumList, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨hle, h⟩
    · exact isSubsetSum_mono (by simp [List.toFinset_cons]) (ih hnd' h)
    · obtain ⟨T, hT, hsum⟩ := ih hnd' h
      have hnot : d ∉ T := fun hm => hd (List.mem_toFinset.mp (hT hm))
      refine ⟨insert d T, ?_, ?_⟩
      · rw [List.toFinset_cons]; exact insert_subset_insert d hT
      · rw [sum_insert hnot, hsum]; omega

private def checkTailExtend (A : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | B, d :: ds => decide (d ≤ B - A + 1) && checkTailExtend A (B + d) ds

private lemma checkTailExtend_sound {A B : ℕ} {S : Finset ℕ} {tail : List ℕ}
    (hAB : A ≤ B) (hnd : tail.Nodup) (hdisj : ∀ x ∈ tail, x ∉ S)
    (hcov : ∀ k, A ≤ k → k ≤ B → IsSubsetSum S k)
    (htail : checkTailExtend A B tail = true) :
    ∀ k, A ≤ k → k ≤ B + tail.sum → IsSubsetSum (S ∪ tail.toFinset) k := by
  induction tail generalizing S B with
  | nil =>
    intro k hk1 hk2
    simpa using hcov k hk1 (by simpa using hk2)
  | cons d ds ih =>
    obtain ⟨hd, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [checkTailExtend, Bool.and_eq_true, decide_eq_true_eq] at htail
    have hdS : d ∉ S := hdisj d (by simp)
    have hcov' := isSubsetSum_insert_extend hdS hcov htail.1 hAB
    have hdisj' : ∀ x ∈ ds, x ∉ insert d S := by
      intro x hx hmem
      rcases mem_insert.mp hmem with rfl | hmem
      · exact hd hx
      · exact hdisj x (List.mem_cons_of_mem d hx) hmem
    have hres := ih (by omega) hnd' hdisj' hcov' htail.2
    intro k hk1 hk2
    have hsub : insert d S ∪ ds.toFinset = S ∪ (d :: ds).toFinset := by
      ext y; simp [List.toFinset_cons]
    rw [← hsub]
    exact hres k hk1 (by simp only [List.sum_cons] at hk2; omega)

private def tightlySorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: xs => decide (a < b) && tightlySorted (b :: xs)

private lemma tightlySorted_pairwise {xs : List ℕ} (h : tightlySorted xs = true) :
    xs.Pairwise (· < ·) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    cases xs with
    | nil => exact .cons (by simp) .nil
    | cons b xs =>
      simp only [tightlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpw := ih h.2
      refine .cons ?_ hpw
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h.1
      · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

private lemma tightlySorted_nodup {xs : List ℕ} (h : tightlySorted xs = true) : xs.Nodup :=
  (tightlySorted_pairwise h).imp Nat.ne_of_lt

private def ratioThree : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: xs => decide (b ≤ 3 * a) && ratioThree (b :: xs)

private lemma ratioThree_cover {xs : List ℕ} {m : ℕ}
    (hr : ratioThree xs = true) (hhead : xs.head? = some 1) (hlast : xs.getLast? = some m)
    (hdiv : ∀ d ∈ xs, d ∣ m) :
    ∀ x, 1 ≤ x → x ≤ m → ∃ d, d ∣ m ∧ d ≤ x ∧ x ≤ 3 * d := by
  have aux : ∀ (l : List ℕ) (a b : ℕ), ratioThree (a :: l) = true →
      (a :: l).getLast? = some b → ∀ x, a ≤ x → x ≤ b → ∃ d ∈ a :: l, d ≤ x ∧ x ≤ 3 * d := by
    intro l
    induction l with
    | nil =>
      intro a b _ hlt x hax hxb
      simp only [List.getLast?_singleton, Option.some.injEq] at hlt
      subst b
      exact ⟨a, by simp, hax, by omega⟩
    | cons c cs ih =>
      intro a b hr' hlt x hax hxb
      simp only [ratioThree, Bool.and_eq_true, decide_eq_true_eq] at hr'
      by_cases hxc : x < c
      · exact ⟨a, by simp, hax, by omega⟩
      · have hlt' : (c :: cs).getLast? = some b := by simpa using hlt
        obtain ⟨d, hd, h1, h2⟩ := ih c b hr'.2 hlt' x (by omega) hxb
        exact ⟨d, List.mem_cons_of_mem a hd, h1, h2⟩
  cases xs with
  | nil => simp at hhead
  | cons a l =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst a
    intro x hx1 hxm
    obtain ⟨d, hd, h1, h2⟩ := aux l 1 m hr hlast x hx1 hxm
    exact ⟨d, hdiv d hd, h1, h2⟩

private def insertNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

private def sortNatList : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertNat x (sortNatList xs)

private def divsOf5 (p3 p4 p5 : ℕ) : List ℕ :=
  sortNatList <|
    ([1, 3, 9].flatMap fun a =>
     [1, 11].flatMap fun b =>
     [1, p3].flatMap fun c =>
     [1, p4].flatMap fun d =>
     [1, p5].map fun e => a * b * c * d * e)

private def divsOf4 (q1 q2 q3 q4 : ℕ) (sq1 : Bool) : List ℕ :=
  sortNatList <|
    ((if sq1 then [1, q1, q1 * q1] else [1, q1]).flatMap fun a =>
     [1, q2].flatMap fun b =>
     [1, q3].flatMap fun c =>
     [1, q4].map fun d => a * b * c * d)

private def checkBaseDivs (p3 p4 p5 k A : ℕ) (M : List ℕ) : Bool :=
  let m0 := 9 * 11 * p3 * p4 * p5
  let sProp := 13 * 12 * (p3 + 1) * (p4 + 1) * (p5 + 1) - m0
  let ds := divsOf5 p3 p4 p5
  let prop := ds.dropLast
  let pref := prop.take k
  let tail := prop.drop k
  tightlySorted ds &&
  ratioThree ds &&
  decide (ds.head? = some 1) &&
  decide (ds.getLast? = some m0) &&
  ds.all (fun d => decide (m0 % d == 0)) &&
  prop.all (fun d => decide (d < m0)) &&
  decide (prop.sum = sProp) &&
  decide (2 * A ≤ pref.sum) &&
  (List.range (pref.sum - A + 1)).all (fun x => decide (x ∈ M) || canSumList pref x) &&
  checkTailExtend A (pref.sum - A) tail &&
  M.all (fun x => decide (x < A))

private lemma checkBaseDivs_sound {p3 p4 p5 k A : ℕ} {M : List ℕ}
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (h13 : 11 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hok : checkBaseDivs p3 p4 p5 k A M = true) :
    let m0 := 9 * 11 * p3 * p4 * p5
    let sProp := (∑ d ∈ m0.divisors, d) - m0
    (∀ x ∈ M, x < A) ∧
    (∀ x, 1 ≤ x → x ≤ m0 → ∃ d, d ∣ m0 ∧ d ≤ x ∧ x ≤ 3 * d) ∧
    (∀ x, x ≤ sProp - A → x ∉ M → IsSubsetSum m0.properDivisors x) := by
  intro m0 sProp
  have hsProp : sProp = 13 * 12 * (p3 + 1) * (p4 + 1) * (p5 + 1) - m0 := by
    have hsig := sigma_eq_prod_five (m := m0) (p1 := 3) (p2 := 11) (p3 := p3) (p4 := p4) (p5 := p5)
      (e1 := 2) (e2 := 1) (e3 := 1) (e4 := 1) (e5 := 1)
      Nat.prime_three (by decide) hp3 hp4 hp5 (by decide) h13 h34 h45 (by simp [m0])
    change (∑ d ∈ m0.divisors, d) - m0 = _
    rw [hsig]
    have h3 : powerSum 3 2 = 13 := by decide
    have h11 : powerSum 11 1 = 12 := by decide
    have hp : ∀ q, powerSum q 1 = q + 1 := fun q => by simp [powerSum]; omega
    rw [h3, h11, hp p3, hp p4, hp p5]
  simp only [checkBaseDivs, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hts, hrat⟩, hhead⟩, hlast⟩, hdvd⟩, hltm⟩, hsum⟩, h2A⟩, hpref⟩, htail⟩, hMlt⟩ := hok
  set ds := divsOf5 p3 p4 p5
  set prop := ds.dropLast
  set pref := prop.take k
  set tail := prop.drop k
  have hds_dvd : ∀ d ∈ ds, d ∣ m0 := fun d hd => Nat.dvd_of_mod_eq_zero (hdvd d hd)
  refine ⟨fun x hx => hMlt x hx, ratioThree_cover hrat hhead hlast hds_dvd, ?_⟩
  have hds_nd : ds.Nodup := tightlySorted_nodup hts
  have hprop_sub_ds : ∀ d ∈ prop, d ∈ ds := fun d hd => List.dropLast_subset ds hd
  have hprop_nd : prop.Nodup := hds_nd.sublist (List.dropLast_sublist ds)
  have hpt_eq : pref ++ tail = prop := List.take_append_drop k prop
  have hpref_nd : pref.Nodup := hprop_nd.sublist (by rw [← hpt_eq]; exact List.sublist_append_left pref tail)
  have htail_nd : tail.Nodup := hprop_nd.sublist (by rw [← hpt_eq]; exact List.sublist_append_right pref tail)
  have hdisj : ∀ x ∈ tail, x ∉ pref.toFinset := by
    intro x hxt hxp
    have hxp' : x ∈ pref := List.mem_toFinset.mp hxp
    rw [← hpt_eq] at hprop_nd
    exact (List.nodup_append.mp hprop_nd).2.2 x hxp' x hxt rfl
  have hprop_sub_pd : prop.toFinset ⊆ m0.properDivisors := by
    intro d hd
    have hdp : d ∈ prop := List.mem_toFinset.mp hd
    exact Nat.mem_properDivisors.mpr ⟨hds_dvd d (hprop_sub_ds d hdp), hltm d hdp⟩
  have hpref_cov : ∀ x, x ≤ pref.sum - A → x ∉ M → IsSubsetSum pref.toFinset x := by
    intro x hx hxM
    have hmem : x ∈ List.range (pref.sum - A + 1) := List.mem_range.mpr (by omega)
    rcases hpref x hmem with hm | hcs
    · exact absurd hm hxM
    · exact canSumList_sound hpref_nd hcs
  have htail_cov := checkTailExtend_sound (by omega : A ≤ pref.sum - A) htail_nd hdisj
    (fun x hxA hxB => hpref_cov x hxB (fun hm => by have := hMlt x hm; omega)) htail
  have hunion : pref.toFinset ∪ tail.toFinset = prop.toFinset := by
    rw [← List.toFinset_append, hpt_eq]
  have hsum_split : pref.sum - A + tail.sum = sProp - A := by
    have h1 : pref.sum + tail.sum = prop.sum := by rw [← List.sum_append, hpt_eq]
    rw [hsProp, ← hsum]
    omega
  intro x hx hxM
  by_cases hxA : x < A
  · have hsub1 : pref.toFinset ⊆ prop.toFinset := by rw [← hunion]; exact subset_union_left
    exact isSubsetSum_mono (hsub1.trans hprop_sub_pd) (hpref_cov x (by omega) hxM)
  · rw [← hunion] at hprop_sub_pd
    exact isSubsetSum_mono hprop_sub_pd (htail_cov x (by omega) (by omega))

private def checkResInterval (q1 q2 q3 q4 : ℕ) (sq1 : Bool) (ku A1 q : ℕ) : Bool :=
  let u0 := (if sq1 then q1 * q1 else q1) * q2 * q3 * q4
  let ds := divsOf4 q1 q2 q3 q4 sq1
  let pref := ds.take ku
  decide (0 < u0) &&
  tightlySorted ds &&
  ds.all (fun d => decide (u0 % d == 0)) &&
  (List.range q).all (fun i => canSumList pref (A1 + i))

private lemma checkResInterval_sound {q1 q2 q3 q4 : ℕ} {sq1 : Bool} {ku A1 q : ℕ}
    (hok : checkResInterval q1 q2 q3 q4 sq1 ku A1 q = true) :
    let u0 := (if sq1 then q1 * q1 else q1) * q2 * q3 * q4
    ∀ r, A1 ≤ r → r < A1 + q → IsSubsetSum u0.divisors r := by
  intro u0
  simp only [checkResInterval, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hok
  obtain ⟨⟨⟨hpos, hts⟩, hdvd⟩, hcov⟩ := hok
  set ds := divsOf4 q1 q2 q3 q4 sq1
  set pref := ds.take ku
  have hnd : pref.Nodup := (tightlySorted_nodup hts).sublist (List.take_sublist ku ds)
  have hsub : pref.toFinset ⊆ u0.divisors := by
    intro d hd
    have hds : d ∈ ds := List.take_subset ku ds (List.mem_toFinset.mp hd)
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero (hdvd d hds), hpos.ne'⟩
  intro r hr1 hr2
  have hi : r - A1 ∈ List.range q := List.mem_range.mpr (by omega)
  have hcs := hcov (r - A1) hi
  have heq : A1 + (r - A1) = r := by omega
  rw [heq] at hcs
  exact isSubsetSum_mono hsub (canSumList_sound hnd hcs)

/- #### Inductive scaling of proper-divisor coverage: `m → q * m` -/

private lemma properDivisors_mul_prime_decomp {q e u : ℕ} (hq : q.Prime) (_he : 1 ≤ e)
    (hcop : q.Coprime u) (hu : 0 < u) :
    let m := q ^ e * u
    (q * m).properDivisors = u.divisors ∪ m.properDivisors.image (q * ·) ∧
    Disjoint u.divisors (m.properDivisors.image (q * ·)) := by
  intro m
  have hm0 : 0 < m := Nat.mul_pos (pow_pos hq.pos e) hu
  have hqm0 : 0 < q * m := Nat.mul_pos hq.pos hm0
  have hdisj : Disjoint u.divisors (m.properDivisors.image (q * ·)) := by
    rw [Finset.disjoint_left]
    intro x hxu hxq
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hxq
    have hxd : q * d ∣ u := (Nat.mem_divisors.mp hxu).1
    have hqdu : q ∣ u := dvd_trans (dvd_mul_right q d) hxd
    exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hqdu)
  refine ⟨?_, hdisj⟩
  ext x
  simp only [Nat.mem_properDivisors, Finset.mem_union, Nat.mem_divisors, Finset.mem_image]
  constructor
  · rintro ⟨hdvd, hlt⟩
    by_cases hqx : q ∣ x
    · obtain ⟨d, rfl⟩ := hqx
      right
      refine ⟨d, ⟨Nat.dvd_of_mul_dvd_mul_left hq.pos hdvd, ?_⟩, rfl⟩
      exact Nat.lt_of_mul_lt_mul_left hlt
    · left
      refine ⟨?_, hu.ne'⟩
      have hcopx : x.Coprime (q ^ (e + 1)) :=
        ((hq.coprime_iff_not_dvd.mpr hqx).symm).pow_right (e + 1)
      have hqm : q * m = q ^ (e + 1) * u := by
        change q * (q ^ e * u) = _
        rw [pow_succ']; ring
      rw [hqm] at hdvd
      exact hcopx.dvd_of_dvd_mul_left hdvd
  · rintro (⟨hxu, _⟩ | ⟨d, ⟨hdm, hdlt⟩, rfl⟩)
    · refine ⟨dvd_trans hxu (dvd_mul_of_dvd_right (dvd_mul_left u (q ^ e)) q), ?_⟩
      have hle : x ≤ u := Nat.le_of_dvd hu hxu
      have h1 : 1 < q * q ^ e := by
        have hq2 : 2 ≤ q := hq.two_le
        have hqe : 1 ≤ q ^ e := Nat.one_le_pow e q hq.pos
        nlinarith
      have : u < q * (q ^ e * u) := by nlinarith
      exact hle.trans_lt this
    · exact ⟨Nat.mul_dvd_mul_left q hdm, Nat.mul_lt_mul_of_pos_left hdlt hq.pos⟩

private lemma properDivisors_covers_mul_step {q e u A A1 : ℕ} {M : List ℕ}
    (hq : q.Prime) (hq37 : q ≤ 37) (hA : A ≤ 39) (hA1 : A1 ≤ 70)
    (he : 1 ≤ e) (hqe9 : 9 ≤ q ^ e) (hcop : q.Coprime u) (hu : 20000 ≤ u)
    (hu_div : ∃ r, 2 ≤ r ∧ r ≤ 11 ∧ r ∣ u)
    (hMlt : ∀ x ∈ M, x < A)
    (hS0 : 200000 ≤ (∑ d ∈ (q ^ e * u).properDivisors, d))
    (hres : ∀ r, A1 ≤ r → r < A1 + q → IsSubsetSum u.divisors r)
    (hIH : ∀ k, k ≤ (∑ d ∈ (q ^ e * u).properDivisors, d) - A → k ∉ M →
      IsSubsetSum (q ^ e * u).properDivisors k) :
    ∀ k, k ≤ (∑ d ∈ (q * (q ^ e * u)).properDivisors, d) - A → k ∉ M →
      IsSubsetSum (q * (q ^ e * u)).properDivisors k := by
  set m := q ^ e * u
  set S := ∑ d ∈ m.properDivisors, d
  set S' := ∑ d ∈ (q * m).properDivisors, d
  have hu0 : 0 < u := by omega
  have hm0 : 0 < m := Nat.mul_pos (pow_pos hq.pos e) hu0
  have hqm0 : 0 < q * m := Nat.mul_pos hq.pos hm0
  obtain ⟨hdecomp, hdisj⟩ := properDivisors_mul_prime_decomp hq he hcop hu0
  have hS'_eq : S' = (∑ d ∈ u.divisors, d) + q * S := by
    change ∑ d ∈ (q * m).properDivisors, d = _
    rw [hdecomp, sum_union hdisj, sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hq.pos h),
      ← mul_sum]
  have hsub_m : m.properDivisors ⊆ (q * m).properDivisors := by
    intro d hd
    obtain ⟨hdm, hdlt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_right hdm q,
      hdlt.trans (lt_mul_of_one_lt_left hm0 hq.one_lt)⟩
  -- Key overlap 2: (∑ d ∈ u.divisors, d) + (q + 1) * A ≤ S + A1 + q
  have hoverlap2 : (∑ d ∈ u.divisors, d) + (q + 1) * A ≤ S := by
    have hcop_qe : (q ^ e).Coprime u := hcop.pow_left e
    have hsig_m : ∑ d ∈ m.divisors, d = (∑ d ∈ (q ^ e).divisors, d) * (∑ d ∈ u.divisors, d) :=
      hcop_qe.sum_divisors_mul
    have hsig_qe : q ^ e + 1 ≤ ∑ d ∈ (q ^ e).divisors, d := by
      rw [← powerSum_eq_sigma hq]
      have h1 : powerSum q e = powerSum q (e - 1) + q ^ e := by
        cases e with
        | zero => omega
        | succ j => simp [powerSum]
      have hp := powerSum_pos q (e - 1)
      omega
    have hsig_u : u + u / 11 ≤ ∑ d ∈ u.divisors, d := by
      obtain ⟨r, hr2, hr11, hru⟩ := hu_div
      have hdiv_lt : u / r < u := Nat.div_lt_self hu0 (by omega)
      have hdiv_dvd : u / r ∣ u := Nat.div_dvd_of_dvd hru
      have hmem1 : u ∈ u.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hu0.ne'⟩
      have hmem2 : u / r ∈ u.divisors := Nat.mem_divisors.mpr ⟨hdiv_dvd, hu0.ne'⟩
      have hne : u / r ≠ u := hdiv_lt.ne
      have hsub2 : ({u / r, u} : Finset ℕ) ⊆ u.divisors := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      have hsum2 : ∑ d ∈ ({u / r, u} : Finset ℕ), d ≤ ∑ d ∈ u.divisors, d :=
        Finset.sum_le_sum_of_subset hsub2
      rw [sum_pair hne] at hsum2
      have hdiv_ge : u / 11 ≤ u / r := Nat.div_le_div_left hr11 (by omega)
      omega
    have hS_eq : ∑ d ∈ m.divisors, d = S + m :=
      Nat.sum_divisors_eq_sum_properDivisors_add_self
    have hge1 : (q ^ e + 1) * (∑ d ∈ u.divisors, d) ≤ S + q ^ e * u := by
      calc (q ^ e + 1) * (∑ d ∈ u.divisors, d)
          ≤ (∑ d ∈ (q ^ e).divisors, d) * (∑ d ∈ u.divisors, d) := Nat.mul_le_mul_right _ hsig_qe
        _ = ∑ d ∈ m.divisors, d := hsig_m.symm
        _ = S + q ^ e * u := hS_eq
    have hdiff : q ^ e * (u / 11) + (∑ d ∈ u.divisors, d) ≤ S := by
      nlinarith
    have h11 : 1818 ≤ u / 11 := by omega
    nlinarith
  have hS0' : 200000 ≤ S := hS0
  intro k hk hkM
  by_cases h1 : k ≤ S - A
  · exact isSubsetSum_mono hsub_m (hIH k h1 hkM)
  · by_cases h2 : k ≤ q * (S - A) + A1 + q - 1
    · have hqA_bd : q * A + A1 ≤ 37 * 39 + 70 := by nlinarith
      have hlo : q * A + A1 ≤ k := by omega
      set t := (k - A1) / q
      set r := A1 + (k - A1) % q
      have hmod : (k - A1) % q < q := Nat.mod_lt _ hq.pos
      have ht_lo : A ≤ t := by
        have : q * A ≤ k - A1 := by omega
        exact (Nat.le_div_iff_mul_le hq.pos).mpr (by rw [Nat.mul_comm]; exact this)
      have ht_hi : t ≤ S - A := by
        have hlt : k - A1 < q * (S - A + 1) := by
          have : q * (S - A + 1) = q * (S - A) + q := by ring
          omega
        have hdiv : (k - A1) / q < S - A + 1 := (Nat.div_lt_iff_lt_mul hq.pos).mpr (by rw [Nat.mul_comm]; exact hlt)
        omega
      have htM : t ∉ M := fun hm => by have := hMlt t hm; omega
      obtain ⟨T1, hT1, hsum1⟩ := hres r (by omega) (by omega)
      obtain ⟨T2, hT2, hsum2⟩ := hIH t ht_hi htM
      refine ⟨T1 ∪ T2.image (q * ·), ?_, ?_⟩
      · rw [hdecomp]
        exact union_subset_union hT1 (image_subset_image hT2)
      · have hd12 : Disjoint T1 (T2.image (q * ·)) :=
          Disjoint.mono hT1 (image_subset_image hT2) hdisj
        rw [sum_union hd12, sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hq.pos h),
          ← mul_sum, hsum1, hsum2]
        have hdm := Nat.div_add_mod (k - A1) q
        change A1 + (k - A1) % q + q * ((k - A1) / q) = k
        omega
    · have hk'_lo : A ≤ S' - k := by omega
      have hk'_hi : S' - k ≤ S - A := by
        rw [hS'_eq]
        have hqsub : q * (S - A) = q * S - q * A := Nat.mul_sub_left_distrib q S A
        have hqA_le : q * A ≤ q * S := Nat.mul_le_mul_left q (by omega)
        have hqA_expand : (q + 1) * A = q * A + A := by ring
        have hq2 : 2 ≤ q := hq.two_le
        omega
      have hk'M : S' - k ∉ M := fun hm => by have := hMlt (S' - k) hm; omega
      have hsub_sum : IsSubsetSum (q * m).properDivisors (S' - k) :=
        isSubsetSum_mono hsub_m (hIH (S' - k) hk'_hi hk'M)
      have hcompl := isSubsetSum_compl hsub_sum
      have heq : S' - (S' - k) = k := by omega
      simpa [S', heq] using hcompl

private lemma properDivisors_covers_of_five_primes {p3 p4 p5 A A1_1 A1_2 A1_3 A1_4 A1_5 : ℕ}
    {M : List ℕ}
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (h13 : 11 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h537 : p5 ≤ 37)
    (hA : A ≤ 39) (hMlt : ∀ x ∈ M, x < A)
    (hA1_1 : A1_1 ≤ 70) (hA1_2 : A1_2 ≤ 70) (hA1_3 : A1_3 ≤ 70) (hA1_4 : A1_4 ≤ 70) (hA1_5 : A1_5 ≤ 70)
    (hbase : ∀ x, x ≤ (∑ d ∈ (9 * 11 * p3 * p4 * p5).properDivisors, d) - A → x ∉ M →
      IsSubsetSum (9 * 11 * p3 * p4 * p5).properDivisors x)
    (hres1 : ∀ r, A1_1 ≤ r → r < A1_1 + 3 → IsSubsetSum (11 * p3 * p4 * p5).divisors r)
    (hres2 : ∀ r, A1_2 ≤ r → r < A1_2 + 11 → IsSubsetSum (9 * p3 * p4 * p5).divisors r)
    (hres3 : ∀ r, A1_3 ≤ r → r < A1_3 + p3 → IsSubsetSum (9 * 11 * p4 * p5).divisors r)
    (hres4 : ∀ r, A1_4 ≤ r → r < A1_4 + p4 → IsSubsetSum (9 * 11 * p3 * p5).divisors r)
    (hres5 : ∀ r, A1_5 ≤ r → r < A1_5 + p5 → IsSubsetSum (9 * 11 * p3 * p4).divisors r)
    {e1 e2 e3 e4 e5 : ℕ} (he1 : 2 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) :
    let m := 3 ^ e1 * 11 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5
    ∀ k, k ≤ (∑ d ∈ m.properDivisors, d) - A → k ∉ M → IsSubsetSum m.properDivisors k := by
  have hp1 : Nat.Prime 3 := Nat.prime_three
  have hp2 : Nat.Prime 11 := by decide
  have hp3_pos : 0 < p3 := hp3.pos
  have hp4_pos : 0 < p4 := hp4.pos
  have hp5_pos : 0 < p5 := hp5.pos
  have hp3_ge13 : 13 ≤ p3 := by
    have hne12 : p3 ≠ 12 := fun h => (by decide : ¬ Nat.Prime 12) (h ▸ hp3)
    omega
  have hp4_ge17 : 17 ≤ p4 := by
    by_contra! hlt
    interval_cases p4 <;> first | omega | exact absurd hp4 (by decide)
  have hp5_ge19 : 19 ≤ p5 := by
    have hne18 : p5 ≠ 18 := fun h => (by decide : ¬ Nat.Prime 18) (h ▸ hp5)
    omega
  have hm0_S : 200000 ≤ ∑ d ∈ (9 * 11 * p3 * p4 * p5).properDivisors, d := by
    have hsig := sigma_eq_prod_five (m := 9 * 11 * p3 * p4 * p5)
      (p1 := 3) (p2 := 11) (p3 := p3) (p4 := p4) (p5 := p5)
      (e1 := 2) (e2 := 1) (e3 := 1) (e4 := 1) (e5 := 1)
      hp1 hp2 hp3 hp4 hp5 (by decide) h13 h34 h45 (by ring)
    have hsp := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := 9 * 11 * p3 * p4 * p5)
    have h1 : powerSum 3 2 = 13 := by decide
    have h2 : powerSum 11 1 = 12 := by decide
    have hp : ∀ q, powerSum q 1 = q + 1 := fun q => by simp [powerSum]; omega
    rw [h1, h2, hp p3, hp p4, hp p5] at hsig
    have hprod3 : 13 * 17 * 19 ≤ p3 * p4 * p5 := by
      have : 13 * 17 ≤ p3 * p4 := Nat.mul_le_mul hp3_ge13 hp4_ge17
      exact Nat.mul_le_mul this hp5_ge19
    have hnum : 9 * 11 * p3 * p4 * p5 + 200000 ≤ 13 * 12 * (p3 + 1) * (p4 + 1) * (p5 + 1) := by
      have hmul : 13 * 12 * (p3 + 1) * (p4 + 1) * (p5 + 1) ≥ 156 * (p3 * p4 * p5) := by
        have : p3 * p4 * p5 ≤ (p3 + 1) * (p4 + 1) * (p5 + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
        nlinarith
      have h156 : 9 * 11 * p3 * p4 * p5 = 99 * (p3 * p4 * p5) := by ring
      omega
    omega
  have hS_mono : ∀ a b : ℕ, 0 < b → a ∣ b →
      ∑ d ∈ a.properDivisors, d ≤ ∑ d ∈ b.properDivisors, d := by
    intro a b hb hab
    have ha_le : a ≤ b := Nat.le_of_dvd hb hab
    apply Finset.sum_le_sum_of_subset
    intro d hd
    obtain ⟨hda, hdlt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans hda hab, hdlt.trans_le ha_le⟩
  have hdiv_sub : ∀ a b : ℕ, 0 < b → a ∣ b → a.divisors ⊆ b.divisors := by
    intro a b hb hab d hd
    exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hd).1 hab, hb.ne'⟩
  obtain ⟨d1, rfl⟩ : ∃ d, e1 = 2 + d := ⟨e1 - 2, by omega⟩
  obtain ⟨d2, rfl⟩ : ∃ d, e2 = 1 + d := ⟨e2 - 1, by omega⟩
  obtain ⟨d3, rfl⟩ : ∃ d, e3 = 1 + d := ⟨e3 - 1, by omega⟩
  obtain ⟨d4, rfl⟩ : ∃ d, e4 = 1 + d := ⟨e4 - 1, by omega⟩
  obtain ⟨d5, rfl⟩ : ∃ d, e5 = 1 + d := ⟨e5 - 1, by omega⟩
  clear he1 he2 he3 he4 he5
  have cop_p : ∀ a b : ℕ, Nat.Prime a → Nat.Prime b → a ≠ b → ∀ k, a.Coprime (b ^ k) :=
    fun a b ha hb hne k => ((Nat.coprime_primes ha hb).mpr hne).pow_right k
  have hpow9 : ∀ k, 9 ∣ 3 ^ (2 + k) := fun k => by
    rw [show (9 : ℕ) = 3 ^ 2 by rfl]; exact pow_dvd_pow 3 (by omega)
  have hpow1 : ∀ (p k : ℕ), p ∣ p ^ (1 + k) := fun p k => dvd_pow_self p (by omega)
  -- Step 1: induct on d1
  have step1 : ∀ d1,
      let m := 3 ^ (2 + d1) * 11 ^ 1 * p3 ^ 1 * p4 ^ 1 * p5 ^ 1
      ∀ k, k ≤ (∑ d ∈ m.properDivisors, d) - A → k ∉ M → IsSubsetSum m.properDivisors k := by
    intro d1
    induction d1 with
    | zero =>
      have h0 : 3 ^ (2 + 0) * 11 ^ 1 * p3 ^ 1 * p4 ^ 1 * p5 ^ 1 = 9 * 11 * p3 * p4 * p5 := by ring
      dsimp only; rw [h0]; exact hbase
    | succ d1 ih =>
      set u := 11 ^ 1 * p3 ^ 1 * p4 ^ 1 * p5 ^ 1
      have heq1 : 3 ^ (2 + (d1 + 1)) * 11 ^ 1 * p3 ^ 1 * p4 ^ 1 * p5 ^ 1 =
          3 * (3 ^ (2 + d1) * u) := by rw [show 2 + (d1 + 1) = (2 + d1) + 1 by omega, pow_succ']; ring
      have heq0 : 3 ^ (2 + d1) * 11 ^ 1 * p3 ^ 1 * p4 ^ 1 * p5 ^ 1 = 3 ^ (2 + d1) * u := by ring
      dsimp only; rw [heq1]; dsimp only at ih; rw [heq0] at ih
      have hu_eq : u = 11 * p3 * p4 * p5 := by dsimp [u]; ring
      refine properDivisors_covers_mul_step (q := 3) (e := 2 + d1) (u := u) (A1 := A1_1)
        hp1 (by decide) hA hA1_1 (by omega)
        (le_trans (by decide : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega)))
        ?_ ?_ ?_ hMlt ?_ ?_ ih
      · exact (((cop_p 3 11 hp1 hp2 (by decide) 1).mul_right (cop_p 3 p3 hp1 hp3 (by omega) 1)).mul_right
          (cop_p 3 p4 hp1 hp4 (by omega) 1)).mul_right (cop_p 3 p5 hp1 hp5 (by omega) 1)
      · rw [hu_eq]
        have h12 : 11 * 13 ≤ 11 * p3 := Nat.mul_le_mul_left 11 hp3_ge13
        have h123 : 11 * 13 * 17 ≤ 11 * p3 * p4 := Nat.mul_le_mul h12 hp4_ge17
        have h1234 : 11 * 13 * 17 * 19 ≤ 11 * p3 * p4 * p5 := Nat.mul_le_mul h123 hp5_ge19
        omega
      · exact ⟨11, by decide, by decide, by rw [hu_eq]; exact ⟨p3 * p4 * p5, by ring⟩⟩
      · refine hm0_S.trans (hS_mono _ _ (by dsimp [u]; positivity) ?_)
        obtain ⟨c, hc⟩ := hpow9 d1
        exact ⟨c, by rw [hu_eq, hc]; ring⟩
      · intro r hr1 hr2
        rw [hu_eq]; exact hres1 r hr1 hr2
  -- Step 2: induct on d2
  have step2 : ∀ d2,
      let m := 3 ^ (2 + d1) * 11 ^ (1 + d2) * p3 ^ 1 * p4 ^ 1 * p5 ^ 1
      ∀ k, k ≤ (∑ d ∈ m.properDivisors, d) - A → k ∉ M → IsSubsetSum m.properDivisors k := by
    intro d2
    induction d2 with
    | zero => exact step1 d1
    | succ d2 ih =>
      set u := 3 ^ (2 + d1) * p3 ^ 1 * p4 ^ 1 * p5 ^ 1
      have heq1 : 3 ^ (2 + d1) * 11 ^ (1 + (d2 + 1)) * p3 ^ 1 * p4 ^ 1 * p5 ^ 1 =
          11 * (11 ^ (1 + d2) * u) := by rw [show 1 + (d2 + 1) = (1 + d2) + 1 by omega, pow_succ']; ring
      have heq0 : 3 ^ (2 + d1) * 11 ^ (1 + d2) * p3 ^ 1 * p4 ^ 1 * p5 ^ 1 = 11 ^ (1 + d2) * u := by ring
      dsimp only; rw [heq1]; dsimp only at ih; rw [heq0] at ih
      have hu_dvd0 : 9 * p3 * p4 * p5 ∣ u := by
        obtain ⟨c, hc⟩ := hpow9 d1
        exact ⟨c, by dsimp [u]; rw [hc]; ring⟩
      have hu0_pos : 0 < u := by dsimp [u]; positivity
      refine properDivisors_covers_mul_step (q := 11) (e := 1 + d2) (u := u) (A1 := A1_2)
        hp2 (by decide) hA hA1_2 (by omega)
        (le_trans (by decide : 9 ≤ 11 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega)))
        ?_ ?_ ?_ hMlt ?_ ?_ ih
      · exact (((cop_p 11 3 hp2 hp1 (by decide) _).mul_right (cop_p 11 p3 hp2 hp3 (by omega) 1)).mul_right
          (cop_p 11 p4 hp2 hp4 (by omega) 1)).mul_right (cop_p 11 p5 hp2 hp5 (by omega) 1)
      · have hle := Nat.le_of_dvd hu0_pos hu_dvd0
        have h12 : 9 * 13 ≤ 9 * p3 := Nat.mul_le_mul_left 9 hp3_ge13
        have h123 : 9 * 13 * 17 ≤ 9 * p3 * p4 := Nat.mul_le_mul h12 hp4_ge17
        have h1234 : 9 * 13 * 17 * 19 ≤ 9 * p3 * p4 * p5 := Nat.mul_le_mul h123 hp5_ge19
        omega
      · exact ⟨3, by decide, by decide, dvd_trans ⟨3 * p3 * p4 * p5, by ring⟩ hu_dvd0⟩
      · refine hm0_S.trans (hS_mono _ _ (by dsimp [u]; positivity) ?_)
        obtain ⟨c1, hc1⟩ := hpow9 d1
        obtain ⟨c2, hc2⟩ := hpow1 11 d2
        exact ⟨c1 * c2, by dsimp [u]; rw [hc1, hc2]; ring⟩
      · intro r hr1 hr2
        exact isSubsetSum_mono (hdiv_sub _ _ hu0_pos hu_dvd0) (hres2 r hr1 hr2)
  -- Step 3: induct on d3
  have step3 : ∀ d3,
      let m := 3 ^ (2 + d1) * 11 ^ (1 + d2) * p3 ^ (1 + d3) * p4 ^ 1 * p5 ^ 1
      ∀ k, k ≤ (∑ d ∈ m.properDivisors, d) - A → k ∉ M → IsSubsetSum m.properDivisors k := by
    intro d3
    induction d3 with
    | zero => exact step2 d2
    | succ d3 ih =>
      set u := 3 ^ (2 + d1) * 11 ^ (1 + d2) * p4 ^ 1 * p5 ^ 1
      have heq1 : 3 ^ (2 + d1) * 11 ^ (1 + d2) * p3 ^ (1 + (d3 + 1)) * p4 ^ 1 * p5 ^ 1 =
          p3 * (p3 ^ (1 + d3) * u) := by rw [show 1 + (d3 + 1) = (1 + d3) + 1 by omega, pow_succ']; ring
      have heq0 : 3 ^ (2 + d1) * 11 ^ (1 + d2) * p3 ^ (1 + d3) * p4 ^ 1 * p5 ^ 1 = p3 ^ (1 + d3) * u := by ring
      dsimp only; rw [heq1]; dsimp only at ih; rw [heq0] at ih
      have hu_dvd0 : 9 * 11 * p4 * p5 ∣ u := by
        obtain ⟨c1, hc1⟩ := hpow9 d1
        obtain ⟨c2, hc2⟩ := hpow1 11 d2
        exact ⟨c1 * c2, by dsimp [u]; rw [hc1, hc2]; ring⟩
      have hu0_pos : 0 < u := by dsimp [u]; positivity
      refine properDivisors_covers_mul_step (q := p3) (e := 1 + d3) (u := u) (A1 := A1_3)
        hp3 (by omega) hA hA1_3 (by omega)
        (le_trans (by simp; omega : 9 ≤ p3 ^ 1) (Nat.pow_le_pow_right hp3.pos (by omega)))
        ?_ ?_ ?_ hMlt ?_ ?_ ih
      · exact (((cop_p p3 3 hp3 hp1 (by omega) _).mul_right (cop_p p3 11 hp3 hp2 (by omega) _)).mul_right
          (cop_p p3 p4 hp3 hp4 (by omega) 1)).mul_right (cop_p p3 p5 hp3 hp5 (by omega) 1)
      · have hle := Nat.le_of_dvd hu0_pos hu_dvd0
        have h12 : 9 * 11 * 17 ≤ 9 * 11 * p4 := Nat.mul_le_mul_left (9 * 11) hp4_ge17
        have h123 : 9 * 11 * 17 * 19 ≤ 9 * 11 * p4 * p5 := Nat.mul_le_mul h12 hp5_ge19
        omega
      · exact ⟨3, by decide, by decide, dvd_trans ⟨3 * 11 * p4 * p5, by ring⟩ hu_dvd0⟩
      · refine hm0_S.trans (hS_mono _ _ (by dsimp [u]; positivity) ?_)
        obtain ⟨c1, hc1⟩ := hpow9 d1
        obtain ⟨c2, hc2⟩ := hpow1 11 d2
        obtain ⟨c3, hc3⟩ := hpow1 p3 d3
        exact ⟨c1 * c2 * c3, by dsimp [u]; rw [hc1, hc2, hc3]; ring⟩
      · intro r hr1 hr2
        exact isSubsetSum_mono (hdiv_sub _ _ hu0_pos hu_dvd0) (hres3 r hr1 hr2)
  -- Step 4: induct on d4
  have step4 : ∀ d4,
      let m := 3 ^ (2 + d1) * 11 ^ (1 + d2) * p3 ^ (1 + d3) * p4 ^ (1 + d4) * p5 ^ 1
      ∀ k, k ≤ (∑ d ∈ m.properDivisors, d) - A → k ∉ M → IsSubsetSum m.properDivisors k := by
    intro d4
    induction d4 with
    | zero => exact step3 d3
    | succ d4 ih =>
      set u := 3 ^ (2 + d1) * 11 ^ (1 + d2) * p3 ^ (1 + d3) * p5 ^ 1
      have heq1 : 3 ^ (2 + d1) * 11 ^ (1 + d2) * p3 ^ (1 + d3) * p4 ^ (1 + (d4 + 1)) * p5 ^ 1 =
          p4 * (p4 ^ (1 + d4) * u) := by rw [show 1 + (d4 + 1) = (1 + d4) + 1 by omega, pow_succ']; ring
      have heq0 : 3 ^ (2 + d1) * 11 ^ (1 + d2) * p3 ^ (1 + d3) * p4 ^ (1 + d4) * p5 ^ 1 = p4 ^ (1 + d4) * u := by ring
      dsimp only; rw [heq1]; dsimp only at ih; rw [heq0] at ih
      have hu_dvd0 : 9 * 11 * p3 * p5 ∣ u := by
        obtain ⟨c1, hc1⟩ := hpow9 d1
        obtain ⟨c2, hc2⟩ := hpow1 11 d2
        obtain ⟨c3, hc3⟩ := hpow1 p3 d3
        exact ⟨c1 * c2 * c3, by dsimp [u]; rw [hc1, hc2, hc3]; ring⟩
      have hu0_pos : 0 < u := by dsimp [u]; positivity
      refine properDivisors_covers_mul_step (q := p4) (e := 1 + d4) (u := u) (A1 := A1_4)
        hp4 (by omega) hA hA1_4 (by omega)
        (le_trans (by simp; omega : 9 ≤ p4 ^ 1) (Nat.pow_le_pow_right hp4.pos (by omega)))
        ?_ ?_ ?_ hMlt ?_ ?_ ih
      · exact (((cop_p p4 3 hp4 hp1 (by omega) _).mul_right (cop_p p4 11 hp4 hp2 (by omega) _)).mul_right
          (cop_p p4 p3 hp4 hp3 (by omega) _)).mul_right (cop_p p4 p5 hp4 hp5 (by omega) 1)
      · have hle := Nat.le_of_dvd hu0_pos hu_dvd0
        have h12 : 9 * 11 * 13 ≤ 9 * 11 * p3 := Nat.mul_le_mul_left (9 * 11) hp3_ge13
        have h123 : 9 * 11 * 13 * 19 ≤ 9 * 11 * p3 * p5 := Nat.mul_le_mul h12 hp5_ge19
        omega
      · exact ⟨3, by decide, by decide, dvd_trans ⟨3 * 11 * p3 * p5, by ring⟩ hu_dvd0⟩
      · refine hm0_S.trans (hS_mono _ _ (by dsimp [u]; positivity) ?_)
        obtain ⟨c1, hc1⟩ := hpow9 d1
        obtain ⟨c2, hc2⟩ := hpow1 11 d2
        obtain ⟨c3, hc3⟩ := hpow1 p3 d3
        obtain ⟨c4, hc4⟩ := hpow1 p4 d4
        exact ⟨c1 * c2 * c3 * c4, by dsimp [u]; rw [hc1, hc2, hc3, hc4]; ring⟩
      · intro r hr1 hr2
        exact isSubsetSum_mono (hdiv_sub _ _ hu0_pos hu_dvd0) (hres4 r hr1 hr2)
  -- Step 5: induct on d5
  induction d5 with
  | zero => exact step4 d4
  | succ d5 ih =>
    set u := 3 ^ (2 + d1) * 11 ^ (1 + d2) * p3 ^ (1 + d3) * p4 ^ (1 + d4)
    have heq1 : 3 ^ (2 + d1) * 11 ^ (1 + d2) * p3 ^ (1 + d3) * p4 ^ (1 + d4) * p5 ^ (1 + (d5 + 1)) =
        p5 * (p5 ^ (1 + d5) * u) := by rw [show 1 + (d5 + 1) = (1 + d5) + 1 by omega, pow_succ']; ring
    have heq0 : 3 ^ (2 + d1) * 11 ^ (1 + d2) * p3 ^ (1 + d3) * p4 ^ (1 + d4) * p5 ^ (1 + d5) =
        p5 ^ (1 + d5) * u := by ring
    dsimp only
    rw [heq1]; dsimp only at ih; rw [heq0] at ih
    have hu_dvd0 : 9 * 11 * p3 * p4 ∣ u := by
      obtain ⟨c1, hc1⟩ := hpow9 d1
      obtain ⟨c2, hc2⟩ := hpow1 11 d2
      obtain ⟨c3, hc3⟩ := hpow1 p3 d3
      obtain ⟨c4, hc4⟩ := hpow1 p4 d4
      exact ⟨c1 * c2 * c3 * c4, by dsimp [u]; rw [hc1, hc2, hc3, hc4]; ring⟩
    have hu0_pos : 0 < u := by dsimp [u]; positivity
    refine properDivisors_covers_mul_step (q := p5) (e := 1 + d5) (u := u) (A1 := A1_5)
      hp5 h537 hA hA1_5 (by omega)
      (le_trans (by simp; omega : 9 ≤ p5 ^ 1) (Nat.pow_le_pow_right hp5.pos (by omega)))
      ?_ ?_ ?_ hMlt ?_ ?_ ih
    · exact (((cop_p p5 3 hp5 hp1 (by omega) _).mul_right (cop_p p5 11 hp5 hp2 (by omega) _)).mul_right
        (cop_p p5 p3 hp5 hp3 (by omega) _)).mul_right (cop_p p5 p4 hp5 hp4 (by omega) _)
    · have hle := Nat.le_of_dvd hu0_pos hu_dvd0
      have h12 : 9 * 11 * 13 ≤ 9 * 11 * p3 := Nat.mul_le_mul_left (9 * 11) hp3_ge13
      have h123 : 9 * 11 * 13 * 17 ≤ 9 * 11 * p3 * p4 := Nat.mul_le_mul h12 hp4_ge17
      omega
    · exact ⟨3, by decide, by decide, dvd_trans ⟨3 * 11 * p3 * p4, by ring⟩ hu_dvd0⟩
    · refine hm0_S.trans (hS_mono _ _ (by dsimp [u]; positivity) ?_)
      obtain ⟨c1, hc1⟩ := hpow9 d1
      obtain ⟨c2, hc2⟩ := hpow1 11 d2
      obtain ⟨c3, hc3⟩ := hpow1 p3 d3
      obtain ⟨c4, hc4⟩ := hpow1 p4 d4
      obtain ⟨c5, hc5⟩ := hpow1 p5 d5
      exact ⟨c1 * c2 * c3 * c4 * c5, by dsimp [u]; rw [hc1, hc2, hc3, hc4, hc5]; ring⟩
    · intro r hr1 hr2
      exact isSubsetSum_mono (hdiv_sub _ _ hu0_pos hu_dvd0) (hres5 r hr1 hr2)

/- #### Dense divisors and bridging to `n.Pseudoperfect` -/

private lemma dense_divisors_mul {m0 K : ℕ} (hm0 : 400000 ≤ m0)
    (hK : 0 < K) (hKfac : ∀ p ∈ K.primeFactors, p ≤ 37)
    (hbase : ∀ x, 1 ≤ x → x ≤ m0 → ∃ d, d ∣ m0 ∧ d ≤ x ∧ x ≤ 3 * d) :
    ∀ x, 1 ≤ x → x ≤ m0 * K → ∃ d, d ∣ m0 * K ∧ d ≤ x ∧ x ≤ 4 * d := by
  -- Find divisor c ∣ K with x ≤ c * m0 and either c = 1 or m0 / 37 < x / c
  have exists_c : ∀ K : ℕ, 0 < K → (∀ p ∈ K.primeFactors, p ≤ 37) →
      ∀ x, 1 ≤ x → x ≤ m0 * K → ∃ c, c ∣ K ∧ 0 < c ∧ x ≤ m0 * c ∧ (c = 1 ∨ m0 < 37 * (x / c + 1)) := by
    intro K
    induction K using Nat.strong_induction_on with
    | h K ih =>
      intro hKpos hKf x hx1 hxK
      by_cases hx0 : x ≤ m0
      · exact ⟨1, one_dvd K, by decide, by simpa using hx0, Or.inl rfl⟩
      · have hK1 : 1 < K := by nlinarith
        obtain ⟨q, hq, hqK⟩ := Nat.exists_prime_and_dvd hK1.ne'
        have hq37 : q ≤ 37 := hKf q (Nat.mem_primeFactors.mpr ⟨hq, hqK, hKpos.ne'⟩)
        obtain ⟨K', rfl⟩ := hqK
        have hK'pos : 0 < K' := Nat.pos_of_mul_pos_left hKpos
        have hK'lt : K' < q * K' := lt_mul_of_one_lt_left hK'pos hq.one_lt
        have hK'f : ∀ p ∈ K'.primeFactors, p ≤ 37 := by
          intro p hp
          have := Nat.mem_primeFactors.mp hp
          exact hKf p (Nat.mem_primeFactors.mpr ⟨this.1, dvd_mul_of_dvd_right this.2.1 q, hKpos.ne'⟩)
        by_cases hxK' : x ≤ m0 * K'
        · obtain ⟨c, hcK', hcpos, hxc, hcr⟩ := ih K' hK'lt hK'pos hK'f x hx1 hxK'
          exact ⟨c, dvd_mul_of_dvd_right hcK' q, hcpos, hxc, hcr⟩
        · refine ⟨q * K', dvd_rfl, hKpos, hxK, Or.inr ?_⟩
          have hdiv_ge : m0 < q * (x / (q * K') + 1) := by
            have h1 : x < (q * K') * (x / (q * K') + 1) := by
              have := Nat.div_add_mod x (q * K')
              have := Nat.mod_lt x hKpos
              nlinarith
            have h2 : m0 * K' < x := by omega
            have h3 : m0 * K' < K' * (q * (x / (q * K') + 1)) := by linarith
            exact Nat.lt_of_mul_lt_mul_left (by linarith : K' * m0 < K' * (q * (x / (q * K') + 1)))
          nlinarith
  intro x hx1 hxK
  obtain ⟨c, hcK, hcpos, hxc, hc1 | hclarge⟩ := exists_c K hK hKfac x hx1 hxK
  · subst hc1
    obtain ⟨d, hdm0, h1, h2⟩ := hbase x hx1 (by simpa using hxc)
    exact ⟨d, dvd_mul_of_dvd_left hdm0 K, h1, by omega⟩
  · set y := x / c
    have hy1 : 1 ≤ y := by
      by_contra! hy0
      have : y = 0 := by omega
      rw [this] at hclarge
      omega
    have hym0 : y ≤ m0 := (Nat.div_le_iff_le_mul_add_pred hcpos).mpr (by nlinarith)
    obtain ⟨d, hdm0, hd1, hd2⟩ := hbase y hy1 hym0
    refine ⟨d * c, Nat.mul_dvd_mul hdm0 hcK, ?_, ?_⟩
    · calc d * c ≤ y * c := Nat.mul_le_mul_right c hd1
        _ ≤ x := Nat.div_mul_le_self x c
    · have hmod : c * y + x % c = x := Nat.div_add_mod x c
      have hmlt := Nat.mod_lt x hcpos
      have hy_big : 10000 ≤ y := by omega
      have h3d : y ≤ 3 * d := hd2
      have h4d : y + 1 ≤ 4 * d := by omega
      have hmul : c * (y + 1) ≤ c * (4 * d) := Nat.mul_le_mul_left c h4d
      have hmul2 : c * y + c = c * (y + 1) := by ring
      have hmul3 : c * (4 * d) = 4 * (d * c) := by ring
      have hxlt : x < c * y + c := by omega
      omega

private lemma pseudoperfect_of_bridge {m p6 e6 A : ℕ} {M : List ℕ}
    (hm400 : 400000 ≤ m) (hA1 : 1 ≤ A) (hA : A ≤ 39) (hMlt : ∀ x ∈ M, x < A)
    (hp6 : p6.Prime) (hp6_23 : 23 ≤ p6) (hcop : m.Coprime p6) (he6 : 1 ≤ e6)
    (hab : (m * p6 ^ e6).Abundant)
    (hdef_m : m.Deficient)
    (hdef_prev : (m * p6 ^ (e6 - 1)).Deficient)
    (hcov_m : ∀ k, k ≤ (∑ d ∈ m.properDivisors, d) - A → k ∉ M → IsSubsetSum m.properDivisors k)
    (hdense : ∀ x, 1 ≤ x → x ≤ m → ∃ d, d ∣ m ∧ d ≤ x ∧ x ≤ 4 * d)
    (hp6_le : p6 + 2 * A ≤ (∑ d ∈ m.divisors, d) - m + 1)
    (hdeltaM : (∑ d ∈ (m * p6 ^ e6).divisors, d) - 2 * (m * p6 ^ e6) ∉ M) :
    (m * p6 ^ e6).Pseudoperfect := by
  set n := m * p6 ^ e6
  set sm := ∑ d ∈ m.divisors, d
  set sn := ∑ d ∈ n.divisors, d
  set S := ∑ d ∈ m.properDivisors, d
  have hm0 : 0 < m := by omega
  have hn0 : 0 < n := Nat.mul_pos hm0 (pow_pos hp6.pos e6)
  have hS_eq : sm = S + m := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hS_def : S = sm - m := by omega
  have hsm_lt : sm < 2 * m := deficient_sum_divisors hdef_m
  have hsn_gt : 2 * n < sn := Nat.abundant_iff_sum_divisors.mp hab
  -- Bound delta = sn - 2*n < sm
  have hdelta_lt : sn - 2 * n < sm := by
    have hprev_lt : ∑ d ∈ (m * p6 ^ (e6 - 1)).divisors, d < 2 * (m * p6 ^ (e6 - 1)) :=
      deficient_sum_divisors hdef_prev
    have hcop_n : m.Coprime (p6 ^ e6) := hcop.pow_right e6
    have hcop_prev : m.Coprime (p6 ^ (e6 - 1)) := hcop.pow_right (e6 - 1)
    have hsn_eq : sn = sm * powerSum p6 e6 := by
      change ∑ d ∈ (m * p6 ^ e6).divisors, d = _
      rw [hcop_n.sum_divisors_mul, powerSum_eq_sigma hp6]
    have hsprev_eq : ∑ d ∈ (m * p6 ^ (e6 - 1)).divisors, d = sm * powerSum p6 (e6 - 1) := by
      rw [hcop_prev.sum_divisors_mul, powerSum_eq_sigma hp6]
    have hrec : powerSum p6 e6 = 1 + p6 * powerSum p6 (e6 - 1) := by
      cases e6 with
      | zero => omega
      | succ j => simpa using powerSum_succ_eq p6 j
    have hpow_eq : p6 ^ e6 = p6 * p6 ^ (e6 - 1) := by
      cases e6 with
      | zero => omega
      | succ j => simp [pow_succ']
    rw [hsn_eq, hrec, mul_add, mul_one, ← mul_assoc, mul_comm sm p6, mul_assoc, ← hsprev_eq]
    have h2n : 2 * n = p6 * (2 * (m * p6 ^ (e6 - 1))) := by
      change 2 * (m * p6 ^ e6) = _
      rw [hpow_eq]; ring
    rw [h2n]
    have h1 : p6 * (∑ d ∈ (m * p6 ^ (e6 - 1)).divisors, d) < p6 * (2 * (m * p6 ^ (e6 - 1))) :=
      Nat.mul_lt_mul_of_pos_left hprev_lt hp6.pos
    omega
  -- Show 44 * m < 23 * sm (from n abundant and p6 >= 23)
  have hratio : 44 * m < 23 * sm := by
    have hcop_n : m.Coprime (p6 ^ e6) := hcop.pow_right e6
    have hsn_eq : sn = sm * powerSum p6 e6 := by
      change ∑ d ∈ (m * p6 ^ e6).divisors, d = _
      rw [hcop_n.sum_divisors_mul, powerSum_eq_sigma hp6]
    have hps := powerSum_step_le_ceil (p := p6) (b := 23) (e := e6) (by decide) hp6_23
    have h1 : 2 * (m * p6 ^ e6) * 22 < sm * powerSum p6 e6 * 22 := by
      rw [← hsn_eq]
      exact Nat.mul_lt_mul_of_pos_right hsn_gt (by decide)
    have h2 : sm * (powerSum p6 e6 * 22) ≤ sm * (23 * p6 ^ e6) :=
      Nat.mul_le_mul_left sm hps
    have h3 : (44 * m) * p6 ^ e6 < (23 * sm) * p6 ^ e6 := by linarith
    exact Nat.lt_of_mul_lt_mul_right h3
  -- Define L = 2*m - sm + 2*A and R = S - 2*A + 1, check 5 * L ≤ R and R < m
  set L := 2 * m - sm + 2 * A
  set R := S - 2 * A + 1
  have hS_lt : S < m := by omega
  have h5LR : 5 * L ≤ R := by dsimp only [L, R]; omega
  have hRm : R < m := by dsimp only [R]; omega
  have hp6R : p6 ≤ R := by
    change p6 + 2 * A ≤ sm - m + 1 at hp6_le
    omega
  -- Find bridging divisor k = p6 * d with d ∣ m, d < m, L ≤ k ≤ R
  have exists_k : ∃ k, k ∣ n ∧ k < n ∧ k ≠ m ∧ k ∉ m.properDivisors ∧ L ≤ k ∧ k ≤ R := by
    have hnot_dvd_m : ∀ d, ¬ (p6 * d ∣ m) := by
      intro d hdvd
      have hp6m : p6 ∣ m := dvd_trans (dvd_mul_right p6 d) hdvd
      exact hp6.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hp6m dvd_rfl)
    have exists_d : ∃ d, d ∣ m ∧ d < m ∧ L ≤ p6 * d ∧ p6 * d ≤ R := by
      by_cases hLp6 : L ≤ p6
      · exact ⟨1, one_dvd m, by omega, by simpa using hLp6, by simpa using hp6R⟩
      · have h1 : 1 ≤ R / p6 := Nat.div_pos hp6R hp6.pos
        have h2 : R / p6 ≤ m := (Nat.div_le_self R p6).trans hRm.le
        obtain ⟨d, hdm, hd1, hd2⟩ := hdense (R / p6) h1 h2
        have hleR : p6 * d ≤ R := by
          calc p6 * d ≤ p6 * (R / p6) := Nat.mul_le_mul_left p6 hd1
            _ ≤ R := Nat.mul_div_le R p6
        have hdm_lt : d < m := by
          by_contra! hge
          have : p6 * m ≤ R := le_trans (Nat.mul_le_mul_left p6 hge) hleR
          nlinarith
        have hgeL : L ≤ p6 * d := by
          have hdm_eq := Nat.div_add_mod R p6
          have hmlt := Nat.mod_lt R hp6.pos
          nlinarith
        exact ⟨d, hdm, hdm_lt, hgeL, hleR⟩
    obtain ⟨d, hdm, hdlt, hgeL, hleR⟩ := exists_d
    have hkn : p6 * d ∣ n := by
      have hp6e : p6 ∣ p6 ^ e6 := dvd_pow_self p6 (by omega)
      have := Nat.mul_dvd_mul hdm hp6e
      simpa [n, Nat.mul_comm] using this
    have hklt : p6 * d < n := by
      have : p6 * d ≤ R := hleR
      have : m < n := lt_mul_of_one_lt_right hm0 (one_lt_pow₀ hp6.one_lt (by omega))
      omega
    have hkne : p6 * d ≠ m := fun h => hnot_dvd_m d (h ▸ dvd_rfl)
    have hknotin : p6 * d ∉ m.properDivisors := fun hm => hnot_dvd_m d (Nat.mem_properDivisors.mp hm).1
    exact ⟨p6 * d, hkn, hklt, hkne, hknotin, hgeL, hleR⟩
  obtain ⟨k, hkn, hklt, hkne, hknotin, hkL, hkR⟩ := exists_k
  -- Now properDivisors m ∪ {k, m} ⊆ properDivisors n covers [0, sm] \ M
  have hm_notin : m ∉ m.properDivisors := fun h => (Nat.mem_properDivisors.mp h).2.ne rfl
  have hm_sub : m.properDivisors ⊆ n.properDivisors := by
    intro d hd
    obtain ⟨hdm, hdlt⟩ := Nat.mem_properDivisors.mp hd
    have hmn : m < n := lt_mul_of_one_lt_right hm0 (one_lt_pow₀ hp6.one_lt (by omega))
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hdm _, hdlt.trans hmn⟩
  have hS1_sub : insert m (insert k m.properDivisors) ⊆ n.properDivisors := by
    intro x hx
    simp only [mem_insert] at hx
    rcases hx with hx | hx | hx
    · rw [hx]
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right m _, lt_mul_of_one_lt_right hm0 (one_lt_pow₀ hp6.one_lt (by omega))⟩
    · rw [hx]
      exact Nat.mem_properDivisors.mpr ⟨hkn, hklt⟩
    · exact hm_sub hx
  have hcov_AB : ∀ x, A ≤ x → x ≤ S - A → IsSubsetSum m.properDivisors x :=
    fun x hxA hxB => hcov_m x hxB (fun hm => by have := hMlt x hm; omega)
  have hcov_k := isSubsetSum_insert_extend hknotin hcov_AB (by omega : k ≤ (S - A) - A + 1) (by omega)
  have hm_notin' : m ∉ insert k m.properDivisors := by
    simp only [mem_insert, not_or]
    exact ⟨hkne.symm, hm_notin⟩
  have hcov_km := isSubsetSum_insert_extend hm_notin' hcov_k (by omega : m ≤ (S - A + k) - A + 1) (by omega)
  -- Express delta = sn - 2*n as a subset sum of n.properDivisors
  set delta := sn - 2 * n
  have hdelta_ss : IsSubsetSum n.properDivisors delta := by
    by_cases hdA : delta < A
    · exact isSubsetSum_mono hm_sub (hcov_m delta (by omega) hdeltaM)
    · exact isSubsetSum_mono hS1_sub (hcov_km delta (by omega) (by omega))
  obtain ⟨T, hT, hTsum⟩ := hdelta_ss
  refine ⟨hn0, n.properDivisors \ T, sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff hT (f := fun d : ℕ => d)
  have hsn_pd := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  omega

/- ### Section 4: 5-slot branch-and-bound with GCD pruning and O(1) largest-prime check -/

private def gcdOk (g : ℕ) (M : List ℕ) : Bool :=
  decide (3 ≤ g) && M.all (fun x => decide (x % g ≠ 0))

private def checkE6Loop (m sm q : ℕ) (M : List ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, e6, pw, sp =>
    if 10 ^ 21 ≤ m * pw then true
    else
      let nn := m * pw
      let sn := sm * sp
      if 2 * nn < sn then
        decide (sn - 2 * nn ∉ M)
      else
        checkE6Loop m sm q M fuel (e6 + 1) (pw * q) (sp + pw * q)

private lemma checkE6Loop_sound {m sm q : ℕ} {M : List ℕ} {fuel ecur pw sp e6 : ℕ}
    (hq : q.Prime) (hpw : pw = q ^ ecur) (hsp : sp = powerSum q ecur)
    (he : ecur ≤ e6)
    (hn_lt : m * q ^ e6 < 10 ^ 21)
    (hab : 2 * (m * q ^ e6) < sm * powerSum q e6)
    (hprev : ∀ k, k < e6 → sm * powerSum q k < 2 * (m * q ^ k))
    (hok : checkE6Loop m sm q M fuel ecur pw sp = true) :
    sm * powerSum q e6 - 2 * (m * q ^ e6) ∉ M := by
  induction fuel generalizing ecur pw sp with
  | zero => simp [checkE6Loop] at hok
  | succ fuel ih =>
    rw [checkE6Loop] at hok
    subst hpw hsp
    have hpow_le : q ^ ecur ≤ q ^ e6 := Nat.pow_le_pow_right hq.pos he
    have hmpw_lt : m * q ^ ecur < 10 ^ 21 := (Nat.mul_le_mul_left m hpow_le).trans_lt hn_lt
    rw [if_neg (by omega)] at hok
    by_cases hlt : ecur < e6
    · have hdef := hprev ecur hlt
      rw [if_neg (by omega)] at hok
      refine ih (ecur := ecur + 1) (pw := q ^ ecur * q) (sp := powerSum q ecur + q ^ ecur * q)
        (by rw [pow_succ]) (by rw [powerSum, pow_succ]) (by omega) hok
    · have heq : ecur = e6 := by omega
      subst heq
      rw [if_pos hab, decide_eq_true_eq] at hok
      exact hok

private def checkFixedBase (p3 p4 p5 e1 e2 e3 e4 e5 p6min A : ℕ) (M : List ℕ) : Bool :=
  let m := 3 ^ e1 * 11 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5
  let sm := powerSum 3 e1 * powerSum 11 e2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5
  if 10 ^ 21 ≤ m * p6min then true
  else if 2 * m ≤ sm then true
  else
    let d := 2 * m - sm
    if sm * p6min ≤ 2 * m * (p6min - 1) then true
    else
      let p6max := (2 * m - 1) / d
      if !(decide (p6max + 2 * A ≤ sm - m + 1)) then false
      else if decide (d < A) then false
      else
        let q1 := (sm - 1) / d
        let ok1 :=
          if decide (sm - d * q1 ∈ M) then
            decide (q1 < p6min) || decide (10 ^ 21 ≤ m * q1) || decide (q1.minFac ≠ q1)
          else true
        let ok2 :=
          if sm % d == 0 then true
          else
            let q2 := sm / d + 1
            if decide (q2 < p6min) || decide (10 ^ 21 ≤ m * q2 * q2) || decide (q2.minFac ≠ q2) then true
            else checkE6Loop m sm q2 M 20 2 (q2 * q2) (1 + q2 + q2 * q2)
        ok1 && ok2

private lemma checkFixedBase_sound {p3 p4 p5 e1 e2 e3 e4 e5 p6min A p6 e6 : ℕ} {M : List ℕ}
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h13 : 11 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (hp6ge : p6min ≤ p6) (hp6min2 : 2 ≤ p6min)
    (he6 : 1 ≤ e6) (hMlt : ∀ x ∈ M, x < A)
    (hcop : (3 ^ e1 * 11 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).Coprime p6)
    (hn_lt : (3 ^ e1 * 11 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) * p6 ^ e6 < 10 ^ 21)
    (hab : ((3 ^ e1 * 11 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) * p6 ^ e6).Abundant)
    (hprim : ∀ d ∈ ((3 ^ e1 * 11 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) * p6 ^ e6).properDivisors, d.Deficient)
    (hok : checkFixedBase p3 p4 p5 e1 e2 e3 e4 e5 p6min A M = true) :
    let m := 3 ^ e1 * 11 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5
    let sm := ∑ d ∈ m.divisors, d
    let sn := ∑ d ∈ (m * p6 ^ e6).divisors, d
    p6 + 2 * A ≤ sm - m + 1 ∧ sn - 2 * (m * p6 ^ e6) ∉ M := by
  set m := 3 ^ e1 * 11 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5
  set sm := powerSum 3 e1 * powerSum 11 e2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5
  have hsm_eq : ∑ d ∈ m.divisors, d = sm :=
    sigma_eq_prod_five Nat.prime_three (by decide) hp3 hp4 hp5 (by decide) h13 h34 h45 rfl
  have hsn_eq : ∑ d ∈ (m * p6 ^ e6).divisors, d = sm * powerSum p6 e6 := by
    rw [(hcop.pow_right e6).sum_divisors_mul, hsm_eq, powerSum_eq_sigma hp6]
  have hm0 : 0 < m := by
    dsimp [m]
    have : 0 < p3 := hp3.pos; have : 0 < p4 := hp4.pos; have : 0 < p5 := hp5.pos
    positivity
  have hmp6_lt : m * p6min < 10 ^ 21 := by
    have h1 : p6min ≤ p6 ^ e6 := hp6ge.trans (le_self_pow₀ hp6.pos (by omega))
    exact (Nat.mul_le_mul_left m h1).trans_lt hn_lt
  have hm_def : sm < 2 * m := by
    have hmem : m ∈ (m * p6 ^ e6).properDivisors :=
      Nat.mem_properDivisors.mpr ⟨dvd_mul_right m _, lt_mul_of_one_lt_right hm0 (one_lt_pow₀ hp6.one_lt (by omega))⟩
    have := deficient_sum_divisors (hprim m hmem)
    rw [hsm_eq] at this
    exact this
  have hsn_gt : 2 * (m * p6 ^ e6) < sm * powerSum p6 e6 := by
    rw [← hsn_eq]
    exact Nat.abundant_iff_sum_divisors.mp hab
  -- d * p6 < 2 * m
  set d := 2 * m - sm
  have hd_pos : 0 < d := by omega
  have hsm_pos : 0 < sm := by
    dsimp [sm]
    have := powerSum_pos 3 e1; have := powerSum_pos 11 e2; have := powerSum_pos p3 e3
    have := powerSum_pos p4 e4; have := powerSum_pos p5 e5
    positivity
  have hdp6 : d * p6 < 2 * m := by
    have hps := powerSum_mul_sub_lt hp6.two_le e6
    have h1 : 2 * (m * p6 ^ e6) * (p6 - 1) < sm * (powerSum p6 e6 * (p6 - 1)) := by
      have hp1 : 0 < p6 - 1 := by have := hp6.two_le; omega
      calc 2 * (m * p6 ^ e6) * (p6 - 1)
          < (sm * powerSum p6 e6) * (p6 - 1) := Nat.mul_lt_mul_of_pos_right hsn_gt hp1
        _ = sm * (powerSum p6 e6 * (p6 - 1)) := by ring
    have h2 : sm * (powerSum p6 e6 * (p6 - 1)) < sm * p6 ^ (e6 + 1) :=
      Nat.mul_lt_mul_of_pos_left hps hsm_pos
    have h3 : 2 * m * (p6 - 1) * p6 ^ e6 < sm * p6 * p6 ^ e6 := by
      rw [pow_succ'] at h2
      linarith
    have h4 : 2 * m * (p6 - 1) < sm * p6 := Nat.lt_of_mul_lt_mul_right h3
    have h5 : 2 * m * (p6 - 1) = 2 * m * p6 - 2 * m := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    have h6 : 2 * m ≤ 2 * m * p6 := Nat.le_mul_of_pos_right _ hp6.pos
    have h7 : d * p6 = 2 * m * p6 - sm * p6 := Nat.sub_mul (2 * m) sm p6
    omega
  have hp6min_bound : 2 * m * (p6min - 1) < sm * p6min := by
    have hps := powerSum_step_le_ceil (p := p6) (b := p6min) (e := e6) hp6min2 hp6ge
    have h1 : 2 * (m * p6 ^ e6) * (p6min - 1) < sm * (powerSum p6 e6 * (p6min - 1)) := by
      have : 0 < p6min - 1 := by omega
      calc 2 * (m * p6 ^ e6) * (p6min - 1)
          < (sm * powerSum p6 e6) * (p6min - 1) := Nat.mul_lt_mul_of_pos_right hsn_gt this
        _ = sm * (powerSum p6 e6 * (p6min - 1)) := by ring
    have h2 : sm * (powerSum p6 e6 * (p6min - 1)) ≤ sm * (p6min * p6 ^ e6) :=
      Nat.mul_le_mul_left sm hps
    have h3 : (2 * m * (p6min - 1)) * p6 ^ e6 < (sm * p6min) * p6 ^ e6 := by linarith
    exact Nat.lt_of_mul_lt_mul_right h3
  unfold checkFixedBase at hok
  dsimp only at hok
  change (if 10 ^ 21 ≤ m * p6min then true else if 2 * m ≤ sm then true else
    if sm * p6min ≤ 2 * m * (p6min - 1) then true else _) = true at hok
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hok
  have hmax : (2 * m - 1) / d + 2 * A ≤ sm - m + 1 := by
    by_contra hbad
    have hc : (!decide ((2 * m - 1) / d + 2 * A ≤ sm - m + 1)) = true := by simp [hbad]
    rw [if_pos hc] at hok
    exact Bool.false_ne_true hok
  have hmax_f : (!decide ((2 * m - 1) / d + 2 * A ≤ sm - m + 1)) = false := by simp [hmax]
  rw [if_neg (by rw [hmax_f]; exact Bool.false_ne_true)] at hok
  have hdA : A ≤ d := by
    by_contra! hlt
    rw [if_pos (decide_eq_true hlt)] at hok
    exact Bool.false_ne_true hok
  have hdA_f : decide (d < A) = false := decide_eq_false (Nat.not_lt.mpr hdA)
  rw [if_neg (by rw [hdA_f]; exact Bool.false_ne_true)] at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hok1, hok2⟩ := hok
  have hp6_le_max : p6 ≤ (2 * m - 1) / d :=
    (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [Nat.mul_comm]; omega)
  change p6 + 2 * A ≤ (∑ d ∈ m.divisors, d) - m + 1 ∧ _
  rw [hsm_eq, hsn_eq]
  refine ⟨by omega, ?_⟩
  by_cases he1_case : e6 = 1
  · subst he1_case
    have hps1 : powerSum p6 1 = p6 + 1 := by simp [powerSum]; omega
    rw [pow_one, hps1] at hsn_gt ⊢
    have hdp6_eq : d * p6 = 2 * m * p6 - sm * p6 := Nat.sub_mul (2 * m) sm p6
    have hsm_mul : sm * (p6 + 1) = sm * p6 + sm := by ring
    have h2m_mul : 2 * (m * p6) = 2 * m * p6 := by ring
    have hle_2m : sm * p6 ≤ 2 * m * p6 := Nat.mul_le_mul_right p6 hm_def.le
    have hdp6_lt_sm : d * p6 < sm := by omega
    have hdel_eq : sm * (p6 + 1) - 2 * (m * p6) = sm - d * p6 := by omega
    rw [hdel_eq]
    set q1 := (sm - 1) / d
    have hp6_le_q1 : p6 ≤ q1 := (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [Nat.mul_comm]; omega)
    by_cases hlt : p6 < q1
    · have hdq1 : d * q1 ≤ sm - 1 := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self (sm - 1) d
      have hgeA : A ≤ sm - d * p6 := by
        have : d * (p6 + 1) ≤ d * q1 := Nat.mul_le_mul_left d (by omega)
        have : d * p6 + d = d * (p6 + 1) := by ring
        omega
      intro hmem
      have := hMlt _ hmem
      omega
    · have heq : q1 = p6 := by omega
      intro hmem
      have hmem' : sm - d * q1 ∈ M := by rwa [heq]
      change (if decide (sm - d * q1 ∈ M) = true then _ else true) = true at hok1
      rw [if_pos (decide_eq_true hmem')] at hok1
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hok1
      rw [heq] at hok1
      have hmn_lt : m * p6 < 10 ^ 21 := by simpa using hn_lt
      rcases hok1 with (h1 | h2) | h3
      · omega
      · change 10 ^ 21 ≤ m * p6 at h2; omega
      · exact h3 hp6.minFac_eq
  · have he2 : 2 ≤ e6 := by omega
    have hprev_def : ∀ k, k < e6 → sm * powerSum p6 k < 2 * (m * p6 ^ k) := by
      intro k hk
      have hmem : m * p6 ^ k ∈ (m * p6 ^ e6).properDivisors := by
        refine Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left m (pow_dvd_pow p6 hk.le), ?_⟩
        exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hp6.one_lt hk) hm0
      have hdef := deficient_sum_divisors (hprim _ hmem)
      rw [(hcop.pow_right k).sum_divisors_mul, hsm_eq, ← powerSum_eq_sigma hp6] at hdef
      exact hdef
    have h1def := hprev_def 1 (by omega)
    have hps1 : powerSum p6 1 = p6 + 1 := by simp [powerSum]; omega
    rw [pow_one, hps1] at h1def
    have hsm_lt_dp6 : sm < d * p6 := by
      have hsm_mul : sm * (p6 + 1) = sm * p6 + sm := by ring
      have h2m_mul : 2 * (m * p6) = 2 * m * p6 := by ring
      have hle_2m : sm * p6 ≤ 2 * m * p6 := Nat.mul_le_mul_right p6 hm_def.le
      have hdp6_eq : d * p6 = 2 * m * p6 - sm * p6 := Nat.sub_mul (2 * m) sm p6
      omega
    have hmod_ne : sm % d ≠ 0 := by
      intro h0
      have hdm := Nat.div_add_mod sm d
      rw [h0, add_zero] at hdm
      have hlt1 : sm / d < p6 := Nat.lt_of_mul_lt_mul_left (by omega : d * (sm / d) < d * p6)
      have hlt2 : p6 < sm / d + 1 := Nat.lt_of_mul_lt_mul_left (by rw [mul_add, mul_one]; omega : d * p6 < d * (sm / d + 1))
      omega
    have hp6_eq : p6 = sm / d + 1 := by
      have hdm := Nat.div_add_mod sm d
      have hmlt := Nat.mod_lt sm hd_pos
      have hlt1 : sm / d < p6 := Nat.lt_of_mul_lt_mul_left (by omega : d * (sm / d) < d * p6)
      have hlt2 : p6 < sm / d + 2 := Nat.lt_of_mul_lt_mul_left (by rw [mul_add]; omega : d * p6 < d * (sm / d + 2))
      omega
    change (if (sm % d == 0) = true then true else _) = true at hok2
    rw [if_neg (by simp [hmod_ne])] at hok2
    set q2 := sm / d + 1
    have hq2_eq : q2 = p6 := hp6_eq.symm
    have hnot_guard : ¬ (q2 < p6min ∨ 10 ^ 21 ≤ m * q2 * q2 ∨ q2.minFac ≠ q2) := by
      rw [hq2_eq]
      intro hbad
      rcases hbad with h1 | h2 | h3
      · omega
      · have h1 : m * p6 * p6 = m * p6 ^ 2 := by ring
        have hlt := (Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp6.pos he2)).trans_lt hn_lt
        omega
      · exact h3 hp6.minFac_eq
    have hguard_false : (decide (q2 < p6min) || decide (10 ^ 21 ≤ m * q2 * q2) || decide (q2.minFac ≠ q2)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      tauto
    change (if (decide (q2 < p6min) || decide (10 ^ 21 ≤ m * q2 * q2) || decide (q2.minFac ≠ q2)) = true then true else _) = true at hok2
    rw [hguard_false] at hok2
    simp only [Bool.false_eq_true, ↓reduceIte] at hok2
    rw [hq2_eq] at hok2
    exact checkE6Loop_sound hp6 (by ring : p6 * p6 = p6 ^ 2)
      (by simp [powerSum]; ring : 1 + p6 + p6 * p6 = powerSum p6 2)
      he2 hn_lt hsn_gt hprev_def hok2

private def check5 (p3 p4 p5 p6min A : ℕ) (M : List ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Bool → Bool → Bool → Bool → Bool
  | 0, _, _, _, _, _, _, _, _, _, _ => false
  | fuel + 1, e1, e2, e3, e4, e5, f1, f2, f3, f4, f5 =>
    let m := 3 ^ e1 * 11 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5
    if 10 ^ 21 ≤ m * p6min then true
    else
      let s1 := powerSum 3 e1; let s2 := powerSum 11 e2
      let s3 := powerSum p3 e3; let s4 := powerSum p4 e4; let s5 := powerSum p5 e5
      let sm := s1 * s2 * s3 * s4 * s5
      if 2 * m ≤ sm then true
      else
        let unNum := p6min * (if f1 then s1 else 3) * (if f2 then s2 else 11) *
          (if f3 then s3 else p3) * (if f4 then s4 else p4) * (if f5 then s5 else p5)
        let unDen := (p6min - 1) * (if f1 then 3 ^ e1 else 2) * (if f2 then 11 ^ e2 else 10) *
          (if f3 then p3 ^ e3 else p3 - 1) * (if f4 then p4 ^ e4 else p4 - 1) * (if f5 then p5 ^ e5 else p5 - 1)
        if unNum ≤ 2 * unDen then true
        else
          let gsig := (if f1 then s1 else 1) * (if f2 then s2 else 1) *
            (if f3 then s3 else 1) * (if f4 then s4 else 1) * (if f5 then s5 else 1)
          if gcdOk (Nat.gcd gsig (2 * m)) M then true
          else
            if f1 && f2 && f3 && f4 && f5 then
              checkFixedBase p3 p4 p5 e1 e2 e3 e4 e5 p6min A M
            else
              let pick : ℕ :=
                if !f1 && gcdOk (Nat.gcd (gsig * s1) (2 * m)) M then 0
                else if !f2 && gcdOk (Nat.gcd (gsig * s2) (2 * m)) M then 1
                else if !f3 && gcdOk (Nat.gcd (gsig * s3) (2 * m)) M then 2
                else if !f4 && gcdOk (Nat.gcd (gsig * s4) (2 * m)) M then 3
                else if !f5 && gcdOk (Nat.gcd (gsig * s5) (2 * m)) M then 4
                else
                  let k1 := if f1 then 10 ^ 25 else 3 ^ (e1 + 1)
                  let k2 := if f2 then 10 ^ 25 else 11 ^ (e2 + 1)
                  let k3 := if f3 then 10 ^ 25 else p3 ^ (e3 + 1)
                  let k4 := if f4 then 10 ^ 25 else p4 ^ (e4 + 1)
                  let k5 := if f5 then 10 ^ 25 else p5 ^ (e5 + 1)
                  if k1 ≤ k2 && k1 ≤ k3 && k1 ≤ k4 && k1 ≤ k5 then 0
                  else if k2 ≤ k3 && k2 ≤ k4 && k2 ≤ k5 then 1
                  else if k3 ≤ k4 && k3 ≤ k5 then 2
                  else if k4 ≤ k5 then 3
                  else 4
              match pick with
              | 0 => check5 p3 p4 p5 p6min A M fuel e1 e2 e3 e4 e5 true f2 f3 f4 f5 &&
                     check5 p3 p4 p5 p6min A M fuel (e1 + 1) e2 e3 e4 e5 f1 f2 f3 f4 f5
              | 1 => check5 p3 p4 p5 p6min A M fuel e1 e2 e3 e4 e5 f1 true f3 f4 f5 &&
                     check5 p3 p4 p5 p6min A M fuel e1 (e2 + 1) e3 e4 e5 f1 f2 f3 f4 f5
              | 2 => check5 p3 p4 p5 p6min A M fuel e1 e2 e3 e4 e5 f1 f2 true f4 f5 &&
                     check5 p3 p4 p5 p6min A M fuel e1 e2 (e3 + 1) e4 e5 f1 f2 f3 f4 f5
              | 3 => check5 p3 p4 p5 p6min A M fuel e1 e2 e3 e4 e5 f1 f2 f3 true f5 &&
                     check5 p3 p4 p5 p6min A M fuel e1 e2 e3 (e4 + 1) e5 f1 f2 f3 f4 f5
              | _ => check5 p3 p4 p5 p6min A M fuel e1 e2 e3 e4 e5 f1 f2 f3 f4 true &&
                     check5 p3 p4 p5 p6min A M fuel e1 e2 e3 e4 (e5 + 1) f1 f2 f3 f4 f5

private lemma slot_ratio_le {p a e : ℕ} {f : Bool} (hp : 2 ≤ p) (_hle : a ≤ e) (hfx : f = true → e = a) :
    powerSum p e * (if f then p ^ a else p - 1) ≤ (if f then powerSum p a else p) * p ^ e := by
  cases f
  · simpa using powerSum_le_ceil_mul hp e
  · simp [hfx rfl]

private lemma slot_dvd_sigma {p a e : ℕ} {f : Bool} (hfx : f = true → e = a) :
    (if f then powerSum p a else 1) ∣ powerSum p e := by
  cases f
  · exact one_dvd _
  · simp [hfx rfl]

private lemma check5_sound {p3 p4 p5 p6min A : ℕ} {M : List ℕ}
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (h13 : 11 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (hp6min23 : 23 ≤ p6min)
    (hA : A ≤ 39) (hMlt : ∀ x ∈ M, x < A)
    {e1 e2 e3 e4 e5 p6 e6 : ℕ}
    (hp6 : p6.Prime) (hp6ge : p6min ≤ p6) (he6 : 1 ≤ e6)
    (hcop : (3 ^ e1 * 11 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).Coprime p6)
    (hm400 : 400000 ≤ 3 ^ e1 * 11 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5)
    (hn_lt : (3 ^ e1 * 11 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) * p6 ^ e6 < 10 ^ 21)
    (hab : ((3 ^ e1 * 11 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) * p6 ^ e6).Abundant)
    (hprim : ∀ d ∈ ((3 ^ e1 * 11 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) * p6 ^ e6).properDivisors, d.Deficient)
    {fuel a1 a2 a3 a4 a5 : ℕ} {f1 f2 f3 f4 f5 : Bool}
    (h1 : a1 ≤ e1 ∧ (f1 = true → e1 = a1))
    (h2 : a2 ≤ e2 ∧ (f2 = true → e2 = a2))
    (h3 : a3 ≤ e3 ∧ (f3 = true → e3 = a3))
    (h4 : a4 ≤ e4 ∧ (f4 = true → e4 = a4))
    (h5 : a5 ≤ e5 ∧ (f5 = true → e5 = a5))
    (hok : check5 p3 p4 p5 p6min A M fuel a1 a2 a3 a4 a5 f1 f2 f3 f4 f5 = true) :
    let m := 3 ^ e1 * 11 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5
    let sm := ∑ d ∈ m.divisors, d
    let sn := ∑ d ∈ (m * p6 ^ e6).divisors, d
    p6 + 2 * A ≤ sm - m + 1 ∧ sn - 2 * (m * p6 ^ e6) ∉ M := by
  set m := 3 ^ e1 * 11 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5
  set sm := ∑ d ∈ m.divisors, d
  set sn := ∑ d ∈ (m * p6 ^ e6).divisors, d
  have hsm_eq : sm = powerSum 3 e1 * powerSum 11 e2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 :=
    sigma_eq_prod_five Nat.prime_three (by decide) hp3 hp4 hp5 (by decide) h13 h34 h45 rfl
  have hsn_eq : sn = sm * powerSum p6 e6 := by
    change ∑ d ∈ (m * p6 ^ e6).divisors, d = _
    rw [(hcop.pow_right e6).sum_divisors_mul, powerSum_eq_sigma hp6]
  have hm0 : 0 < m := by omega
  have hsn_gt : 2 * (m * p6 ^ e6) < sn := Nat.abundant_iff_sum_divisors.mp hab
  induction fuel generalizing a1 a2 a3 a4 a5 f1 f2 f3 f4 f5 with
  | zero => simp [check5] at hok
  | succ fuel ih =>
    rw [check5] at hok
    dsimp only at hok
    set mMin := 3 ^ a1 * 11 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
    set s1 := powerSum 3 a1; set s2 := powerSum 11 a2
    set s3 := powerSum p3 a3; set s4 := powerSum p4 a4; set s5 := powerSum p5 a5
    set smMin := s1 * s2 * s3 * s4 * s5
    have hmMin_dvd : mMin ∣ m :=
      Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
        (pow_dvd_pow 3 h1.1) (pow_dvd_pow 11 h2.1)) (pow_dvd_pow p3 h3.1))
        (pow_dvd_pow p4 h4.1)) (pow_dvd_pow p5 h5.1)
    have hmMin_le : mMin ≤ m := Nat.le_of_dvd hm0 hmMin_dvd
    have h1_neg : ¬ (10 ^ 21 ≤ mMin * p6min) := by
      have hp6pow : p6min ≤ p6 ^ e6 := hp6ge.trans (le_self_pow₀ hp6.pos (by omega))
      have : mMin * p6min ≤ m * p6 ^ e6 := Nat.mul_le_mul hmMin_le hp6pow
      omega
    rw [if_neg h1_neg] at hok
    have h2_neg : ¬ (2 * mMin ≤ smMin) := by
      have hmem : mMin ∈ (m * p6 ^ e6).properDivisors := by
        refine Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hmMin_dvd _, ?_⟩
        exact hmMin_le.trans_lt (lt_mul_of_one_lt_right hm0 (one_lt_pow₀ hp6.one_lt (by omega)))
      have hdef := deficient_sum_divisors (hprim mMin hmem)
      have hsig_min : ∑ d ∈ mMin.divisors, d = smMin :=
        sigma_eq_prod_five Nat.prime_three (by decide) hp3 hp4 hp5 (by decide) h13 h34 h45 rfl
      rw [hsig_min] at hdef
      omega
    rw [if_neg h2_neg] at hok
    set unNum := p6min * (if f1 then s1 else 3) * (if f2 then s2 else 11) *
      (if f3 then s3 else p3) * (if f4 then s4 else p4) * (if f5 then s5 else p5)
    set unDen := (p6min - 1) * (if f1 then 3 ^ a1 else 2) * (if f2 then 11 ^ a2 else 10) *
      (if f3 then p3 ^ a3 else p3 - 1) * (if f4 then p4 ^ a4 else p4 - 1) * (if f5 then p5 ^ a5 else p5 - 1)
    have h3_neg : ¬ (unNum ≤ 2 * unDen) := by
      intro hle
      have r1 := slot_ratio_le (by decide : 2 ≤ 3) h1.1 h1.2
      have r2 := slot_ratio_le (by decide : 2 ≤ 11) h2.1 h2.2
      have r3 := slot_ratio_le hp3.two_le h3.1 h3.2
      have r4 := slot_ratio_le hp4.two_le h4.1 h4.2
      have r5 := slot_ratio_le hp5.two_le h5.1 h5.2
      have r6 := powerSum_step_le_ceil (p := p6) (b := p6min) (e := e6) (by omega) hp6ge
      have hprod : sn * unDen ≤ unNum * (m * p6 ^ e6) := by
        rw [hsn_eq, hsm_eq]
        change (powerSum 3 e1 * powerSum 11 e2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6) * unDen ≤
          unNum * (3 ^ e1 * 11 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6)
        calc (powerSum 3 e1 * powerSum 11 e2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 * powerSum p6 e6) * unDen
            = (powerSum p6 e6 * (p6min - 1)) *
              (powerSum 3 e1 * (if f1 then 3 ^ a1 else 2)) *
              (powerSum 11 e2 * (if f2 then 11 ^ a2 else 10)) *
              (powerSum p3 e3 * (if f3 then p3 ^ a3 else p3 - 1)) *
              (powerSum p4 e4 * (if f4 then p4 ^ a4 else p4 - 1)) *
              (powerSum p5 e5 * (if f5 then p5 ^ a5 else p5 - 1)) := by dsimp [unDen]; ring
          _ ≤ (p6min * p6 ^ e6) *
              ((if f1 then s1 else 3) * 3 ^ e1) *
              ((if f2 then s2 else 11) * 11 ^ e2) *
              ((if f3 then s3 else p3) * p3 ^ e3) *
              ((if f4 then s4 else p4) * p4 ^ e4) *
              ((if f5 then s5 else p5) * p5 ^ e5) := by gcongr
          _ = unNum * (3 ^ e1 * 11 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := by dsimp [unNum]; ring
      have hden_pos : 0 < unDen := by
        dsimp [unDen]
        have : 0 < p6min - 1 := by omega
        have : 0 < if f1 then 3 ^ a1 else 2 := by cases f1 <;> positivity
        have : 0 < if f2 then 11 ^ a2 else 10 := by cases f2 <;> positivity
        have : 0 < if f3 then p3 ^ a3 else p3 - 1 := by cases f3; exact Nat.sub_pos_of_lt hp3.one_lt; exact pow_pos hp3.pos _
        have : 0 < if f4 then p4 ^ a4 else p4 - 1 := by cases f4; exact Nat.sub_pos_of_lt hp4.one_lt; exact pow_pos hp4.pos _
        have : 0 < if f5 then p5 ^ a5 else p5 - 1 := by cases f5; exact Nat.sub_pos_of_lt hp5.one_lt; exact pow_pos hp5.pos _
        positivity
      have hlt : 2 * (m * p6 ^ e6) * unDen < unNum * (m * p6 ^ e6) :=
        (Nat.mul_lt_mul_of_pos_right hsn_gt hden_pos).trans_le hprod
      have : unNum * (m * p6 ^ e6) ≤ 2 * unDen * (m * p6 ^ e6) := Nat.mul_le_mul_right _ hle
      linarith
    rw [if_neg h3_neg] at hok
    set gsig := (if f1 then s1 else 1) * (if f2 then s2 else 1) *
      (if f3 then s3 else 1) * (if f4 then s4 else 1) * (if f5 then s5 else 1)
    by_cases hgcd : gcdOk (Nat.gcd gsig (2 * mMin)) M = true
    · set g := Nat.gcd gsig (2 * mMin)
      simp only [gcdOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hgcd
      obtain ⟨hg3, hgM⟩ := hgcd
      have hgsig_dvd : gsig ∣ sm := by
        rw [hsm_eq]
        exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
          (slot_dvd_sigma h1.2) (slot_dvd_sigma h2.2)) (slot_dvd_sigma h3.2))
          (slot_dvd_sigma h4.2)) (slot_dvd_sigma h5.2)
      have hg_sm : g ∣ sm := dvd_trans (Nat.gcd_dvd_left _ _) hgsig_dvd
      have hg_2m : g ∣ 2 * m := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.mul_dvd_mul_left 2 hmMin_dvd)
      have hm_def : sm < 2 * m := by
        have hmem : m ∈ (m * p6 ^ e6).properDivisors :=
          Nat.mem_properDivisors.mpr ⟨dvd_mul_right m _, lt_mul_of_one_lt_right hm0 (one_lt_pow₀ hp6.one_lt (by omega))⟩
        exact deficient_sum_divisors (hprim m hmem)
      have hg_d : g ∣ 2 * m - sm := Nat.dvd_sub hg_2m hg_sm
      have hd_ge3 : 3 ≤ 2 * m - sm := hg3.trans (Nat.le_of_dvd (by omega) hg_d)
      have hsm_pos : 0 < sm := by
        rw [hsm_eq]
        have := powerSum_pos 3 e1; have := powerSum_pos 11 e2; have := powerSum_pos p3 e3
        have := powerSum_pos p4 e4; have := powerSum_pos p5 e5
        positivity
      have hdp6 : (2 * m - sm) * p6 < 2 * m := by
        have hps := powerSum_mul_sub_lt hp6.two_le e6
        have hp1 : 0 < p6 - 1 := by have := hp6.two_le; omega
        have h1 : 2 * (m * p6 ^ e6) * (p6 - 1) < sm * (powerSum p6 e6 * (p6 - 1)) := by
          rw [hsn_eq] at hsn_gt
          calc 2 * (m * p6 ^ e6) * (p6 - 1)
              < (sm * powerSum p6 e6) * (p6 - 1) := Nat.mul_lt_mul_of_pos_right hsn_gt hp1
            _ = sm * (powerSum p6 e6 * (p6 - 1)) := by ring
        have h2 : sm * (powerSum p6 e6 * (p6 - 1)) < sm * p6 ^ (e6 + 1) :=
          Nat.mul_lt_mul_of_pos_left hps hsm_pos
        have h3 : 2 * m * (p6 - 1) * p6 ^ e6 < sm * p6 * p6 ^ e6 := by
          rw [pow_succ'] at h2; linarith
        have h4 : 2 * m * (p6 - 1) < sm * p6 := Nat.lt_of_mul_lt_mul_right h3
        have h5 : 2 * m * (p6 - 1) = 2 * m * p6 - 2 * m := by rw [Nat.mul_sub_left_distrib, mul_one]
        have h6 : 2 * m ≤ 2 * m * p6 := Nat.le_mul_of_pos_right _ hp6.pos
        have h7 : (2 * m - sm) * p6 = 2 * m * p6 - sm * p6 := Nat.sub_mul (2 * m) sm p6
        omega
      have hratio : 44 * m < 23 * sm := by
        have hps := powerSum_step_le_ceil (p := p6) (b := 23) (e := e6) (by decide) (hp6min23.trans hp6ge)
        rw [hsn_eq] at hsn_gt
        have h1 : 2 * (m * p6 ^ e6) * 22 < sm * (powerSum p6 e6 * 22) := by
          calc 2 * (m * p6 ^ e6) * 22
              < (sm * powerSum p6 e6) * 22 := Nat.mul_lt_mul_of_pos_right hsn_gt (by decide)
            _ = sm * (powerSum p6 e6 * 22) := by ring
        have h2 : sm * (powerSum p6 e6 * 22) ≤ sm * (23 * p6 ^ e6) := Nat.mul_le_mul_left sm hps
        have h3 : (44 * m) * p6 ^ e6 < (23 * sm) * p6 ^ e6 := by linarith
        exact Nat.lt_of_mul_lt_mul_right h3
      have h3p6 : 3 * p6 < 2 * m := lt_of_le_of_lt (Nat.mul_le_mul_right p6 hd_ge3) hdp6
      refine ⟨by omega, ?_⟩
      intro hmem
      have hg_sn : g ∣ sn := by rw [hsn_eq]; exact dvd_mul_of_dvd_left hg_sm _
      have hg_2n : g ∣ 2 * (m * p6 ^ e6) := by
        have : 2 * (m * p6 ^ e6) = (2 * m) * p6 ^ e6 := by ring
        rw [this]; exact dvd_mul_of_dvd_left hg_2m _
      have hg_del : g ∣ sn - 2 * (m * p6 ^ e6) := Nat.dvd_sub hg_sn hg_2n
      exact hgM _ hmem (Nat.mod_eq_zero_of_dvd hg_del)
    · rw [if_neg (by simp [hgcd])] at hok
      by_cases hall : (f1 && f2 && f3 && f4 && f5) = true
      · rw [if_pos hall] at hok
        simp only [Bool.and_eq_true] at hall
        obtain ⟨⟨⟨⟨hf1, hf2⟩, hf3⟩, hf4⟩, hf5⟩ := hall
        have he1 := h1.2 hf1; have he2 := h2.2 hf2; have he3 := h3.2 hf3
        have he4 := h4.2 hf4; have he5 := h5.2 hf5
        subst he1 he2 he3 he4 he5
        exact checkFixedBase_sound hp3 hp4 hp5 hp6 h13 h34 h45 hp6ge (by omega) he6 hMlt
          hcop hn_lt hab hprim hok
      · rw [if_neg hall] at hok
        set pick : ℕ :=
          if !f1 && gcdOk (Nat.gcd (gsig * s1) (2 * mMin)) M then 0
          else if !f2 && gcdOk (Nat.gcd (gsig * s2) (2 * mMin)) M then 1
          else if !f3 && gcdOk (Nat.gcd (gsig * s3) (2 * mMin)) M then 2
          else if !f4 && gcdOk (Nat.gcd (gsig * s4) (2 * mMin)) M then 3
          else if !f5 && gcdOk (Nat.gcd (gsig * s5) (2 * mMin)) M then 4
          else
            let k1 := if f1 then 10 ^ 25 else 3 ^ (a1 + 1)
            let k2 := if f2 then 10 ^ 25 else 11 ^ (a2 + 1)
            let k3 := if f3 then 10 ^ 25 else p3 ^ (a3 + 1)
            let k4 := if f4 then 10 ^ 25 else p4 ^ (a4 + 1)
            let k5 := if f5 then 10 ^ 25 else p5 ^ (a5 + 1)
            if k1 ≤ k2 && k1 ≤ k3 && k1 ≤ k4 && k1 ≤ k5 then 0
            else if k2 ≤ k3 && k2 ≤ k4 && k2 ≤ k5 then 1
            else if k3 ≤ k4 && k3 ≤ k5 then 2
            else if k4 ≤ k5 then 3
            else 4
        match pick, hok with
        | 0, hok =>
          obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hok
          rcases eq_or_lt_of_le h1.1 with heq | hlt
          · exact ih ⟨h1.1, fun _ => heq.symm⟩ h2 h3 h4 h5 ha
          · exact ih ⟨by omega, fun hf => absurd (h1.2 hf) (by omega)⟩ h2 h3 h4 h5 hb
        | 1, hok =>
          obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hok
          rcases eq_or_lt_of_le h2.1 with heq | hlt
          · exact ih h1 ⟨h2.1, fun _ => heq.symm⟩ h3 h4 h5 ha
          · exact ih h1 ⟨by omega, fun hf => absurd (h2.2 hf) (by omega)⟩ h3 h4 h5 hb
        | 2, hok =>
          obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hok
          rcases eq_or_lt_of_le h3.1 with heq | hlt
          · exact ih h1 h2 ⟨h3.1, fun _ => heq.symm⟩ h4 h5 ha
          · exact ih h1 h2 ⟨by omega, fun hf => absurd (h3.2 hf) (by omega)⟩ h4 h5 hb
        | 3, hok =>
          obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hok
          rcases eq_or_lt_of_le h4.1 with heq | hlt
          · exact ih h1 h2 h3 ⟨h4.1, fun _ => heq.symm⟩ h5 ha
          · exact ih h1 h2 h3 ⟨by omega, fun hf => absurd (h4.2 hf) (by omega)⟩ h5 hb
        | _ + 4, hok =>
          obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hok
          rcases eq_or_lt_of_le h5.1 with heq | hlt
          · exact ih h1 h2 h3 h4 ⟨h5.1, fun _ => heq.symm⟩ ha
          · exact ih h1 h2 h3 h4 ⟨by omega, fun hf => absurd (h5.2 hf) (by omega)⟩ hb

/- ### Section 5: Unified triple solver and the 10 concrete cases -/

private lemma solve_triple {n p3 p4 p5 p6 p6min k A ku1 ku2 ku3 ku4 ku5 A1_1 A1_2 A1_3 A1_4 A1_5 : ℕ}
    {M : List ℕ}
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (h13 : 11 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h537 : p5 ≤ 37)
    (hp6min23 : 23 ≤ p6min) (hp6ge : p6min ≤ p6)
    (hA1 : 1 ≤ A) (hA39 : A ≤ 39)
    (hA1_1 : A1_1 ≤ 70) (hA1_2 : A1_2 ≤ 70) (hA1_3 : A1_3 ≤ 70) (hA1_4 : A1_4 ≤ 70) (hA1_5 : A1_5 ≤ 70)
    (hbase_ok : checkBaseDivs p3 p4 p5 k A M = true)
    (hres1_ok : checkResInterval 11 p3 p4 p5 false ku1 A1_1 3 = true)
    (hres2_ok : checkResInterval 3 p3 p4 p5 true ku2 A1_2 11 = true)
    (hres3_ok : checkResInterval 3 11 p4 p5 true ku3 A1_3 p3 = true)
    (hres4_ok : checkResInterval 3 11 p3 p5 true ku4 A1_4 p4 = true)
    (hres5_ok : checkResInterval 3 11 p3 p4 true ku5 A1_5 p5 = true)
    (hcheck5_ok : check5 p3 p4 p5 p6min A M 60 2 1 1 1 1 false false false false false = true)
    (hn_lt : n < 10 ^ 21) (ha : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (h3 : 2 ≤ n.factorization 3)
    (hs : n.primeFactors.sort = [3, 11, p3, p4, p5, p6])
    (hp6 : p6.Prime) (h56 : p5 < p6) :
    n.Pseudoperfect := by
  have hn : n ≠ 0 := ha.pos.ne'
  obtain ⟨hneq, _⟩ := sigma_eq_prod_six hn hs
  set e1 := n.factorization 3
  set e2 := n.factorization 11
  set e3 := n.factorization p3
  set e4 := n.factorization p4
  set e5 := n.factorization p5
  set e6 := n.factorization p6
  have he_pos : ∀ p, p ∈ ([3, 11, p3, p4, p5, p6] : List ℕ) → 1 ≤ n.factorization p := by
    intro p hp
    have hpf : p ∈ n.primeFactors := by rw [← Finset.mem_sort (r := (· ≤ ·)), hs]; exact hp
    exact (Nat.prime_of_mem_primeFactors hpf).factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hpf)
  have he2 : 1 ≤ e2 := he_pos 11 (by simp)
  have he3 : 1 ≤ e3 := he_pos p3 (by simp)
  have he4 : 1 ≤ e4 := he_pos p4 (by simp)
  have he5 : 1 ≤ e5 := he_pos p5 (by simp)
  have he6 : 1 ≤ e6 := he_pos p6 (by simp)
  set m := 3 ^ e1 * 11 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5
  have hn_eq : n = m * p6 ^ e6 := hneq
  have hcop : m.Coprime p6 := by
    have c1 : (3 ^ e1).Coprime p6 := ((Nat.coprime_primes Nat.prime_three hp6).mpr (by omega)).pow_left e1
    have c2 : (11 ^ e2).Coprime p6 := ((Nat.coprime_primes (by decide) hp6).mpr (by omega)).pow_left e2
    have c3 : (p3 ^ e3).Coprime p6 := ((Nat.coprime_primes hp3 hp6).mpr (by omega)).pow_left e3
    have c4 : (p4 ^ e4).Coprime p6 := ((Nat.coprime_primes hp4 hp6).mpr (by omega)).pow_left e4
    have c5 : (p5 ^ e5).Coprime p6 := ((Nat.coprime_primes hp5 hp6).mpr (by omega)).pow_left e5
    exact (((c1.mul_left c2).mul_left c3).mul_left c4).mul_left c5
  set m0 := 9 * 11 * p3 * p4 * p5
  have hm0_dvd : m0 ∣ m := by
    have d1 : 9 ∣ 3 ^ e1 := by rw [show (9 : ℕ) = 3 ^ 2 by rfl]; exact pow_dvd_pow 3 h3
    have d2 : 11 ∣ 11 ^ e2 := dvd_pow_self 11 (by omega)
    have d3 : p3 ∣ p3 ^ e3 := dvd_pow_self p3 (by omega)
    have d4 : p4 ∣ p4 ^ e4 := dvd_pow_self p4 (by omega)
    have d5 : p5 ∣ p5 ^ e5 := dvd_pow_self p5 (by omega)
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul d1 d2) d3) d4) d5
  have hm0_ge400 : 400000 ≤ m0 := by
    have h13' : 13 ≤ p3 := by have : p3 ≠ 12 := fun h => (by decide : ¬ Nat.Prime 12) (h ▸ hp3); omega
    have h17' : 17 ≤ p4 := by by_contra! h; interval_cases p4 <;> first | omega | exact absurd hp4 (by decide)
    have h19' : 19 ≤ p5 := by have : p5 ≠ 18 := fun h => (by decide : ¬ Nat.Prime 18) (h ▸ hp5); omega
    have a1 : 13 * 17 ≤ p3 * p4 := Nat.mul_le_mul h13' h17'
    have a2 : 13 * 17 * 19 ≤ p3 * p4 * p5 := Nat.mul_le_mul a1 h19'
    have a3 : m0 = 99 * (p3 * p4 * p5) := by dsimp [m0]; ring
    omega
  have hm_pos : 0 < m := by
    dsimp [m]
    have := hp3.pos; have := hp4.pos; have := hp5.pos
    positivity
  have hm400 : 400000 ≤ m := hm0_ge400.trans (Nat.le_of_dvd hm_pos hm0_dvd)
  obtain ⟨hMlt, hbase_dense, hbase_cov_raw⟩ := checkBaseDivs_sound hp3 hp4 hp5 h13 h34 h45 hbase_ok
  have hbase_cov : ∀ x, x ≤ (∑ d ∈ m0.properDivisors, d) - A → x ∉ M → IsSubsetSum m0.properDivisors x := by
    intro x hx hxM
    have hsp := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := m0)
    have : (∑ d ∈ m0.divisors, d) - m0 = ∑ d ∈ m0.properDivisors, d := by omega
    exact hbase_cov_raw x (by rw [this]; exact hx) hxM
  have hres1 := checkResInterval_sound hres1_ok
  have hres2 := checkResInterval_sound hres2_ok
  have hres3 := checkResInterval_sound hres3_ok
  have hres4 := checkResInterval_sound hres4_ok
  have hres5 := checkResInterval_sound hres5_ok
  have hcov_m := properDivisors_covers_of_five_primes hp3 hp4 hp5 h13 h34 h45 h537 hA39 hMlt
    hA1_1 hA1_2 hA1_3 hA1_4 hA1_5 hbase_cov
    (by simpa using hres1) (by simpa [show 3 * 3 = 9 by rfl] using hres2)
    (by simpa [show 3 * 3 = 9 by rfl] using hres3) (by simpa [show 3 * 3 = 9 by rfl] using hres4)
    (by simpa [show 3 * 3 = 9 by rfl] using hres5) h3 he2 he3 he4 he5
  have hdense : ∀ x, 1 ≤ x → x ≤ m → ∃ d, d ∣ m ∧ d ≤ x ∧ x ≤ 4 * d := by
    obtain ⟨K, hKeq⟩ := hm0_dvd
    have hKpos : 0 < K := by
      by_contra! h0
      have : K = 0 := by omega
      rw [this, mul_zero] at hKeq
      omega
    have hKfac : ∀ p ∈ K.primeFactors, p ≤ 37 := by
      intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hpdK : p ∣ K := Nat.dvd_of_mem_primeFactors hp
      have hpdm : p ∣ m := hKeq ▸ dvd_mul_of_dvd_right hpdK m0
      have hpdn : p ∣ n := hn_eq ▸ dvd_mul_of_dvd_left hpdm _
      have hpin : p ∈ ([3, 11, p3, p4, p5, p6] : List ℕ) := by
        rw [← hs]
        exact (Finset.mem_sort (r := (· ≤ ·))).mpr (Nat.mem_primeFactors.mpr ⟨hp', hpdn, hn⟩)
      have hne6 : p ≠ p6 := by
        intro heq
        subst heq
        exact hp6.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpdm dvd_rfl)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpin
      omega
    rw [hKeq]
    exact dense_divisors_mul hm0_ge400 hKpos hKfac hbase_dense
  have hn_lt' : m * p6 ^ e6 < 10 ^ 21 := hn_eq ▸ hn_lt
  have ha' : (m * p6 ^ e6).Abundant := hn_eq ▸ ha
  have hprim' : ∀ d ∈ (m * p6 ^ e6).properDivisors, d.Deficient := hn_eq ▸ hprim
  obtain ⟨hp6_le, hdeltaM⟩ := check5_sound hp3 hp4 hp5 h13 h34 h45 hp6min23 hA39 hMlt
    hp6 hp6ge he6 hcop hm400 hn_lt' ha' hprim'
    ⟨h3, fun hf => by simp at hf⟩ ⟨he2, fun hf => by simp at hf⟩
    ⟨he3, fun hf => by simp at hf⟩ ⟨he4, fun hf => by simp at hf⟩
    ⟨he5, fun hf => by simp at hf⟩ hcheck5_ok
  have hdef_m : m.Deficient :=
    hprim' m (Nat.mem_properDivisors.mpr ⟨dvd_mul_right m _, lt_mul_of_one_lt_right hm_pos (one_lt_pow₀ hp6.one_lt (by omega))⟩)
  have hdef_prev : (m * p6 ^ (e6 - 1)).Deficient :=
    hprim' (m * p6 ^ (e6 - 1)) (Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_left m (pow_dvd_pow p6 (Nat.sub_le e6 1)),
       Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hp6.one_lt (by omega)) hm_pos⟩)
  rw [hn_eq]
  exact pseudoperfect_of_bridge hm400 hA1 hA39 hMlt hp6 (hp6min23.trans hp6ge) hcop he6
    ha' hdef_m hdef_prev hcov_m hdense hp6_le hdeltaM

-- Kernel-verified certificates for all 10 triples
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private lemma case1_base : checkBaseDivs 13 17 19 7 9 [2, 5, 6, 7, 8] = true := by decide +kernel
private lemma case1_r1 : checkResInterval 11 13 17 19 false 3 11 3 = true := by decide +kernel
private lemma case1_r2 : checkResInterval 3 13 17 19 true 6 25 11 = true := by decide +kernel
private lemma case1_r3 : checkResInterval 3 11 17 19 true 7 36 13 = true := by decide +kernel
private lemma case1_r4 : checkResInterval 3 11 13 19 true 6 19 17 = true := by decide +kernel
private lemma case1_r5 : checkResInterval 3 11 13 17 true 8 36 19 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private lemma case1_c5 : check5 13 17 19 23 9 [2, 5, 6, 7, 8] 60 2 1 1 1 1 false false false false false = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private lemma case2_base : checkBaseDivs 13 17 23 7 20 [2, 5, 6, 7, 8, 19] = true := by decide +kernel
private lemma case2_r1 : checkResInterval 11 13 17 23 false 3 11 3 = true := by decide +kernel
private lemma case2_r2 : checkResInterval 3 13 17 23 true 8 59 11 = true := by decide +kernel
private lemma case2_r3 : checkResInterval 3 11 17 23 true 6 26 13 = true := by decide +kernel
private lemma case2_r4 : checkResInterval 3 11 13 23 true 8 42 17 = true := by decide +kernel
private lemma case2_r5 : checkResInterval 3 11 13 17 true 8 36 23 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private lemma case2_c5 : check5 13 17 23 29 20 [2, 5, 6, 7, 8, 19] 60 2 1 1 1 1 false false false false false = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private lemma case3_base : checkBaseDivs 13 17 29 8 36 [2, 5, 6, 7, 8, 19, 35] = true := by decide +kernel
private lemma case3_r1 : checkResInterval 11 13 17 29 false 3 11 3 = true := by decide +kernel
private lemma case3_r2 : checkResInterval 3 13 17 29 true 7 45 11 = true := by decide +kernel
private lemma case3_r3 : checkResInterval 3 11 17 29 true 7 36 13 = true := by decide +kernel
private lemma case3_r4 : checkResInterval 3 11 13 29 true 7 36 17 = true := by decide +kernel
private lemma case3_r5 : checkResInterval 3 11 13 17 true 8 36 29 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private lemma case3_c5 : check5 13 17 29 31 36 [2, 5, 6, 7, 8, 19, 35] 60 2 1 1 1 1 false false false false false = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private lemma case4_base : checkBaseDivs 13 17 31 7 20 [2, 5, 6, 7, 8, 19] = true := by decide +kernel
private lemma case4_r1 : checkResInterval 11 13 17 31 false 3 11 3 = true := by decide +kernel
private lemma case4_r2 : checkResInterval 3 13 17 31 true 7 51 11 = true := by decide +kernel
private lemma case4_r3 : checkResInterval 3 11 17 31 true 7 26 13 = true := by decide +kernel
private lemma case4_r4 : checkResInterval 3 11 13 31 true 7 40 17 = true := by decide +kernel
private lemma case4_r5 : checkResInterval 3 11 13 17 true 8 36 31 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private lemma case4_c5 : check5 13 17 31 37 20 [2, 5, 6, 7, 8, 19] 60 2 1 1 1 1 false false false false false = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private lemma case5_base : checkBaseDivs 13 17 37 8 36 [2, 5, 6, 7, 8, 19, 35] = true := by decide +kernel
private lemma case5_r1 : checkResInterval 11 13 17 37 false 3 11 3 = true := by decide +kernel
private lemma case5_r2 : checkResInterval 3 13 17 37 true 7 46 11 = true := by decide +kernel
private lemma case5_r3 : checkResInterval 3 11 17 37 true 7 40 13 = true := by decide +kernel
private lemma case5_r4 : checkResInterval 3 11 13 37 true 7 40 17 = true := by decide +kernel
private lemma case5_r5 : checkResInterval 3 11 13 17 true 8 36 37 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private lemma case5_c5 : check5 13 17 37 41 36 [2, 5, 6, 7, 8, 19, 35] 60 2 1 1 1 1 false false false false false = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private lemma case6_base : checkBaseDivs 13 19 23 7 19 [2, 5, 6, 7, 8, 18] = true := by decide +kernel
private lemma case6_r1 : checkResInterval 11 13 19 23 false 3 11 3 = true := by decide +kernel
private lemma case6_r2 : checkResInterval 3 13 19 23 true 8 51 11 = true := by decide +kernel
private lemma case6_r3 : checkResInterval 3 11 19 23 true 6 26 13 = true := by decide +kernel
private lemma case6_r4 : checkResInterval 3 11 13 23 true 8 42 19 = true := by decide +kernel
private lemma case6_r5 : checkResInterval 3 11 13 19 true 8 39 23 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private lemma case6_c5 : check5 13 19 23 29 19 [2, 5, 6, 7, 8, 18] 60 2 1 1 1 1 false false false false false = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private lemma case7_base : checkBaseDivs 13 19 29 7 19 [2, 5, 6, 7, 8, 18] = true := by decide +kernel
private lemma case7_r1 : checkResInterval 11 13 19 29 false 3 11 3 = true := by decide +kernel
private lemma case7_r2 : checkResInterval 3 13 19 29 true 7 51 11 = true := by decide +kernel
private lemma case7_r3 : checkResInterval 3 11 19 29 true 7 36 13 = true := by decide +kernel
private lemma case7_r4 : checkResInterval 3 11 13 29 true 7 36 19 = true := by decide +kernel
private lemma case7_r5 : checkResInterval 3 11 13 19 true 8 39 29 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private lemma case7_c5 : check5 13 19 29 31 19 [2, 5, 6, 7, 8, 18] 60 2 1 1 1 1 false false false false false = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private lemma case8_base : checkBaseDivs 13 19 31 8 39 [2, 5, 6, 7, 8, 18, 38] = true := by decide +kernel
private lemma case8_r1 : checkResInterval 11 13 19 31 false 3 11 3 = true := by decide +kernel
private lemma case8_r2 : checkResInterval 3 13 19 31 true 7 47 11 = true := by decide +kernel
private lemma case8_r3 : checkResInterval 3 11 19 31 true 8 50 13 = true := by decide +kernel
private lemma case8_r4 : checkResInterval 3 11 13 31 true 7 40 19 = true := by decide +kernel
private lemma case8_r5 : checkResInterval 3 11 13 19 true 8 39 31 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private lemma case8_c5 : check5 13 19 31 37 39 [2, 5, 6, 7, 8, 18, 38] 60 2 1 1 1 1 false false false false false = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private lemma case9_base : checkBaseDivs 13 23 29 8 32 [2, 5, 6, 7, 8, 18, 19, 31] = true := by decide +kernel
private lemma case9_r1 : checkResInterval 11 13 23 29 false 3 11 3 = true := by decide +kernel
private lemma case9_r2 : checkResInterval 3 13 23 29 true 8 68 11 = true := by decide +kernel
private lemma case9_r3 : checkResInterval 3 11 23 29 true 6 32 13 = true := by decide +kernel
private lemma case9_r4 : checkResInterval 3 11 13 29 true 7 36 23 = true := by decide +kernel
private lemma case9_r5 : checkResInterval 3 11 13 23 true 8 42 29 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private lemma case9_c5 : check5 13 23 29 31 32 [2, 5, 6, 7, 8, 18, 19, 31] 60 2 1 1 1 1 false false false false false = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private lemma case10_base : checkBaseDivs 17 19 23 10 26 [2, 5, 6, 7, 8, 16, 25] = true := by decide +kernel
private lemma case10_r1 : checkResInterval 11 17 19 23 false 4 17 3 = true := by decide +kernel
private lemma case10_r2 : checkResInterval 3 17 19 23 true 8 66 11 = true := by decide +kernel
private lemma case10_r3 : checkResInterval 3 11 19 23 true 8 51 17 = true := by decide +kernel
private lemma case10_r4 : checkResInterval 3 11 17 23 true 8 59 19 = true := by decide +kernel
private lemma case10_r5 : checkResInterval 3 11 17 19 true 8 59 23 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private lemma case10_c5 : check5 17 19 23 29 26 [2, 5, 6, 7, 8, 16, 25] 60 2 1 1 1 1 false false false false false = true := by decide +kernel

theorem h4_main :
    ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
      n.primeFactors.card = 6 → 2 ≤ n.factorization 3 → ¬ 5 ∣ n → ¬ 7 ∣ n →
      11 ∣ n → n.Pseudoperfect := by
  intro n hn ho ha hprim hc h3 hn5 hn7 h11
  obtain ⟨p3, p4, p5, p6, hs, hp6, h56, hcases⟩ := classify_support ho ha hc h3 hn5 hn7 h11
  rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have hp6ge := next_prime_ge 20 23 hp6 (by omega) (by intro k h1 h2; interval_cases k <;> decide)
    exact solve_triple (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hp6ge (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      case1_base case1_r1 case1_r2 case1_r3 case1_r4 case1_r5 case1_c5 hn ha hprim h3 hs hp6 h56
  · have hp6ge := next_prime_ge 24 29 hp6 (by omega) (by intro k h1 h2; interval_cases k <;> decide)
    exact solve_triple (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hp6ge (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      case2_base case2_r1 case2_r2 case2_r3 case2_r4 case2_r5 case2_c5 hn ha hprim h3 hs hp6 h56
  · have hp6ge := next_prime_ge 30 31 hp6 (by omega) (by intro k h1 h2; interval_cases k <;> decide)
    exact solve_triple (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hp6ge (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      case3_base case3_r1 case3_r2 case3_r3 case3_r4 case3_r5 case3_c5 hn ha hprim h3 hs hp6 h56
  · have hp6ge := next_prime_ge 32 37 hp6 (by omega) (by intro k h1 h2; interval_cases k <;> decide)
    exact solve_triple (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hp6ge (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      case4_base case4_r1 case4_r2 case4_r3 case4_r4 case4_r5 case4_c5 hn ha hprim h3 hs hp6 h56
  · have hp6ge := next_prime_ge 38 41 hp6 (by omega) (by intro k h1 h2; interval_cases k <;> decide)
    exact solve_triple (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hp6ge (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      case5_base case5_r1 case5_r2 case5_r3 case5_r4 case5_r5 case5_c5 hn ha hprim h3 hs hp6 h56
  · have hp6ge := next_prime_ge 24 29 hp6 (by omega) (by intro k h1 h2; interval_cases k <;> decide)
    exact solve_triple (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hp6ge (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      case6_base case6_r1 case6_r2 case6_r3 case6_r4 case6_r5 case6_c5 hn ha hprim h3 hs hp6 h56
  · have hp6ge := next_prime_ge 30 31 hp6 (by omega) (by intro k h1 h2; interval_cases k <;> decide)
    exact solve_triple (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hp6ge (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      case7_base case7_r1 case7_r2 case7_r3 case7_r4 case7_r5 case7_c5 hn ha hprim h3 hs hp6 h56
  · have hp6ge := next_prime_ge 32 37 hp6 (by omega) (by intro k h1 h2; interval_cases k <;> decide)
    exact solve_triple (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hp6ge (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      case8_base case8_r1 case8_r2 case8_r3 case8_r4 case8_r5 case8_c5 hn ha hprim h3 hs hp6 h56
  · have hp6ge := next_prime_ge 30 31 hp6 (by omega) (by intro k h1 h2; interval_cases k <;> decide)
    exact solve_triple (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hp6ge (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      case9_base case9_r1 case9_r2 case9_r3 case9_r4 case9_r5 case9_c5 hn ha hprim h3 hs hp6 h56
  · have hp6ge := next_prime_ge 24 29 hp6 (by omega) (by intro k h1 h2; interval_cases k <;> decide)
    exact solve_triple (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hp6ge (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      case10_base case10_r1 case10_r2 case10_r3 case10_r4 case10_r5 case10_c5 hn ha hprim h3 hs hp6 h56

end OMA.OddWeirdSixNo5No7

/-- Odd primitive abundant numbers below `10^21` with six prime factors, `9 ∣ n`, `5, 7 ∤ n`,
and `11 ∣ n` are pseudoperfect. -/
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1.H4 :=
  OMA.OddWeirdSixNo5No7.h4_main
