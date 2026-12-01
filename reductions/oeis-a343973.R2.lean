import OMAStatements.S_oeis_a343973

/-!
# A periodic sieve for the two consecutive prime pairs in A343973

The two forms of the pair appear in OEIS A343973 (https://oeis.org/A343973).
The equivalence with the index problem at the end of this file is adapted
from @loopstudioapp's reduction, https://github.com/lefttosolve2/open-math-agents/pull/68753.

We sieve both forms by the divisors of 2^60 - 1. The residue tables and the
proper-divisor certificates for the small exponents were computed independently.
-/
namespace OMA.R_oeis_a343973_R2

open OMA.S_oeis_a343973

/-- Any period of 2 modulo M lets us compute the power from the exponent remainder. -/
private theorem pow_period {M T : ℕ} (h : 2^T ≡ 1 [MOD M]) (j : ℕ) :
    2^j ≡ 2^(j % T) [MOD M] := by
  nth_rewrite 1 [← Nat.mod_add_div j T]
  rw [pow_add, pow_mul]
  simpa using (h.pow (j / T)).mul_left (2^(j % T))

private theorem gcd_residue {n r M : ℕ} (hn : n.Prime) (hM : 0 < M) (h : M < n)
    (he : n ≡ r [MOD M]) : r.gcd M = 1 := by
  rw [← he.gcd_eq]
  exact hn.coprime_iff_not_dvd.mpr (fun hd => (Nat.le_of_dvd hM hd).not_gt h)

private theorem factor_obstruction {n p : ℕ} (hn : n.Prime)
    (h : 1 < p ∧ p < n ∧ p ∣ n) : False := by
  rcases hn.eq_one_or_self_of_dvd p h.2.2 with h' | h' <;> omega

/-- The surviving plus residues for the infinite tail, after sieving both terms. -/
def H1 : Prop := ∀ j : ℕ, 60 ≤ j → j % 60 ∈ ([5, 8, 20, 29, 32, 41, 44, 53] : List ℕ) →
  (3 * 2^j + 1).Prime → ¬ (3 * 2^(j+1) + 1).Prime

theorem plus_sieve (remaining : H1) (j : ℕ) (hj : 6 ≤ j)
    (hp : (3 * 2^j + 1).Prime) (hq : (3 * 2^(j+1) + 1).Prime) : False := by
  have hq' : (6 * 2^j + 1).Prime := by
    rwa [pow_succ, show 3 * (2^j * 2) = 6 * 2^j by ring] at hq
  by_cases hsmall : j < 60
  · have cert : ∀ r : Fin 60, 6 ≤ r.val →
        ([5, 7, 11, 19, 29, 79, 97, 103, 347, 128413] : List ℕ).any (fun p =>
          decide ((1 < p ∧ p < 3 * 2^r.val + 1 ∧ p ∣ 3 * 2^r.val + 1) ∨
                  (1 < p ∧ p < 6 * 2^r.val + 1 ∧ p ∣ 6 * 2^r.val + 1))) := by decide +kernel
    obtain ⟨p, _, hd⟩ := List.any_eq_true.mp (cert ⟨j, hsmall⟩ hj)
    rcases of_decide_eq_true hd with hd | hd
    · exact factor_obstruction hp hd
    · exact factor_obstruction hq' hd
  · have hlarge : 60 ≤ j := by omega
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hlarge
    have per := pow_period (M := 2^60 - 1) (T := 60) (by decide) j
    have three := per.mul_left 3
    have six := per.mul_left 6
    have ha : Nat.gcd (3 * 2^(j % 60) + 1) (2^60-1) = 1 :=
      gcd_residue hp (by decide) (by omega) (three.add_right 1)
    have hb : Nat.gcd (6 * 2^(j % 60) + 1) (2^60-1) = 1 :=
      gcd_residue hq' (by decide) (by omega) (six.add_right 1)
    have table : ∀ r : Fin 60,
        Nat.gcd (3 * 2^r.val + 1) (2^60-1) = 1 → Nat.gcd (6 * 2^r.val + 1) (2^60-1) = 1 →
        r.val ∈ ([5, 8, 20, 29, 32, 41, 44, 53] : List ℕ) := by decide +kernel
    exact remaining j hlarge (table ⟨j % 60, Nat.mod_lt _ (by decide)⟩ ha hb) hp hq

/-- The surviving minus residues for the infinite tail, after sieving both terms. -/
def H2 : Prop := ∀ j : ℕ, 60 ≤ j → j % 60 ∈ ([3, 6, 10, 14, 15, 18, 23, 26, 27, 30, 34, 35, 38, 39, 46, 47, 50, 58, 59] : List ℕ) →
  (3 * 2^j - 1).Prime → ¬ (3 * 2^(j+1) - 1).Prime

theorem minus_sieve (remaining : H2) (j : ℕ) (hj : 7 ≤ j)
    (hp : (3 * 2^j - 1).Prime) (hq : (3 * 2^(j+1) - 1).Prime) : False := by
  have hq' : (6 * 2^j - 1).Prime := by
    rwa [pow_succ, show 3 * (2^j * 2) = 6 * 2^j by ring] at hq
  by_cases hsmall : j < 60
  · have cert : ∀ r : Fin 60, 7 ≤ r.val →
        ([5, 11, 13, 19, 23, 29, 37, 47, 53, 61, 71, 101, 197, 577] : List ℕ).any (fun p =>
          decide ((1 < p ∧ p < 3 * 2^r.val - 1 ∧ p ∣ 3 * 2^r.val - 1) ∨
                  (1 < p ∧ p < 6 * 2^r.val - 1 ∧ p ∣ 6 * 2^r.val - 1))) := by decide +kernel
    obtain ⟨p, _, hd⟩ := List.any_eq_true.mp (cert ⟨j, hsmall⟩ hj)
    rcases of_decide_eq_true hd with hd | hd
    · exact factor_obstruction hp hd
    · exact factor_obstruction hq' hd
  · have hlarge : 60 ≤ j := by omega
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hlarge
    have per := pow_period (M := 2^60 - 1) (T := 60) (by decide) j
    have three := per.mul_left 3
    have six := per.mul_left 6
    have ha : Nat.gcd (3 * 2^(j % 60) - 1) (2^60-1) = 1 :=
      gcd_residue hp (by decide) (by omega) (Nat.ModEq.sub_right (by have := Nat.one_le_two_pow (n := j); omega) (by have := Nat.one_le_two_pow (n := j % 60); omega) three)
    have hb : Nat.gcd (6 * 2^(j % 60) - 1) (2^60-1) = 1 :=
      gcd_residue hq' (by decide) (by omega) (Nat.ModEq.sub_right (by have := Nat.one_le_two_pow (n := j); omega) (by have := Nat.one_le_two_pow (n := j % 60); omega) six)
    have table : ∀ r : Fin 60,
        Nat.gcd (3 * 2^r.val - 1) (2^60-1) = 1 → Nat.gcd (6 * 2^r.val - 1) (2^60-1) = 1 →
        r.val ∈ ([3, 6, 10, 14, 15, 18, 23, 26, 27, 30, 34, 35, 38, 39, 46, 47, 50, 58, 59] : List ℕ) := by decide +kernel
    exact remaining j hlarge (table ⟨j % 60, Nat.mod_lt _ (by decide)⟩ ha hb) hp hq

/-- An element `2 m` of A093641 with `m` odd and `m > 1` has `m` prime. -/
theorem odd_part (n m : ℕ) (h : InA093641 n) (hn : n = 2 * m) (hm : m % 2 = 1) (hm1 : 1 < m) :
    m.Prime := by
  obtain ⟨_, i, _, hdvd, hr⟩ := h
  rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with h0 | h1 | h2
  · subst h0
    simp only [pow_zero, Nat.div_one] at hr
    exfalso
    rcases hr with hr | hr
    · omega
    · have := hr.eq_one_or_self_of_dvd 2 ⟨m, hn⟩
      omega
  · subst h1
    rw [hn, pow_one, Nat.mul_div_cancel_left m (by norm_num)] at hr
    rcases hr with hr | hr
    · omega
    · exact hr
  · exfalso
    have h4 : 4 ∣ n := (show 4 = 2 ^ 2 by norm_num) ▸ (pow_dvd_pow 2 h2).trans hdvd
    omega

/-- An element of A093641 divisible by `3` is `3 * 2^i`. -/
theorem three_part (n : ℕ) (h : InA093641 n) (h3 : 3 ∣ n) : ∃ i : ℕ, n = 3 * 2 ^ i := by
  obtain ⟨_, i, _, hdvd, hr⟩ := h
  have hn : n = 2 ^ i * (n / 2 ^ i) := (Nat.mul_div_cancel' hdvd).symm
  have hcop : Nat.Coprime 3 (2 ^ i) := Nat.Coprime.pow_right i (by norm_num)
  have h3r : 3 ∣ n / 2 ^ i := hcop.dvd_of_dvd_mul_left (hn ▸ h3)
  rcases hr with hr | hr
  · rw [hr] at h3r; norm_num at h3r
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp h3r
    exact ⟨i, by rw [hn, ← this, mul_comm]⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a343973.main := by
  intro plus minus p
  have h1 := plus_sieve plus
  have h2 := minus_sieve minus
  constructor
  · rintro ⟨hp, hA, hB⟩
    by_cases hp7 : p ≤ 7
    · interval_cases p <;> first | decide | (exfalso; norm_num at hp)
    push Not at hp7
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have h3 : p % 3 ≠ 0 := by
      intro h
      have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
      omega
    rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with hr | hr
    · obtain ⟨i, hi⟩ := three_part (p - 1) hA (by omega)
      obtain ⟨u, hu⟩ : ∃ u, u = 2 ^ i := ⟨_, rfl⟩
      rw [← hu] at hi
      have hi2 : 2 ≤ i := by
        by_contra hlt
        interval_cases i <;> simp at hu <;> omega
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      obtain ⟨v, hv⟩ : ∃ v, v = 2 ^ j := ⟨_, rfl⟩
      have huv : u = 2 * v := by rw [hu, hv, pow_succ]; ring
      have hve : v % 2 = 0 := by
        rw [hv]; exact Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
      have hm := odd_part (p + 1) (3 * v + 1) hB (by omega) (by omega) (by omega)
      by_cases hj : 6 ≤ j
      · exfalso
        refine h1 j hj (hv ▸ hm) ?_
        rw [← hu]
        convert hp using 1
        omega
      · push Not at hj
        have hpeq : p = 6 * v + 1 := by omega
        subst hpeq
        interval_cases j <;> norm_num at hv <;> subst hv <;>
          first | decide | (exfalso; norm_num at hm; done) | (exfalso; norm_num at hp)
    · obtain ⟨i, hi⟩ := three_part (p + 1) hB (by omega)
      obtain ⟨u, hu⟩ : ∃ u, u = 2 ^ i := ⟨_, rfl⟩
      rw [← hu] at hi
      have hi2 : 2 ≤ i := by
        by_contra hlt
        interval_cases i <;> simp at hu <;> omega
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      obtain ⟨v, hv⟩ : ∃ v, v = 2 ^ j := ⟨_, rfl⟩
      have huv : u = 2 * v := by rw [hu, hv, pow_succ]; ring
      have hve : v % 2 = 0 := by
        rw [hv]; exact Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
      have hv1 : 1 ≤ v := by rw [hv]; exact Nat.one_le_two_pow
      have hm := odd_part (p - 1) (3 * v - 1) hA (by omega) (by omega) (by omega)
      by_cases hj : 7 ≤ j
      · exfalso
        refine h2 j hj (hv ▸ hm) ?_
        rw [← hu]
        convert hp using 1
        omega
      · push Not at hj
        have hpeq : p = 6 * v - 1 := by omega
        subst hpeq
        interval_cases j <;> norm_num at hv <;> subst hv <;>
          first | decide | (exfalso; norm_num at hm; done) | (exfalso; norm_num at hp)
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end OMA.R_oeis_a343973_R2

