import OMAStatements.S_oeis_a323250

/-!
# Local restrictions in the conjecture of Jinyuan Wang on OEIS A323250

Paolo P. Lava introduced the sequence in January 2019. The parity assertion is attributed
to Jinyuan Wang, February 2019. Source: https://oeis.org/A323250
-/

namespace OMA.R_oeis_a323250_R1


theorem odd_tau {k : ℕ} (ho : Odd k) (h : (k ^ 3 ≡ (k.divisors.card) [MOD (∑ d ∈ k.divisors, d)])) : Odd ((k.divisors.card)) := by
  have parity : (∑ d ∈ k.divisors, d) ≡ (k.divisors.card) [MOD 2] := by
    have hh : ∀ d ∈ k.divisors, d ≡ 1 [MOD 2] := by
      intro d hd
      have od := Odd.of_dvd_nat ho (Nat.dvd_of_mem_divisors hd)
      change d % 2 = 1
      exact Nat.odd_iff.mp od
    simpa using Nat.ModEq.sum hh
  by_contra! hnot
  have ev := Nat.not_odd_iff_even.mp hnot
  have td : 2 ∣ (k.divisors.card) := even_iff_two_dvd.mp ev
  have sd : 2 ∣ (∑ d ∈ k.divisors, d) := (parity.dvd_iff (dvd_refl 2)).mpr td
  have kd : 2 ∣ k ^ 3 := (h.dvd_iff sd).mpr td
  exact (Nat.not_even_iff_odd.mpr (ho.pow (n := 3))) (even_iff_two_dvd.mpr kd)

theorem even_exponents {k : ℕ} (ho : Odd k) (h : (k ^ 3 ≡ (k.divisors.card) [MOD (∑ d ∈ k.divisors, d)]))
    {p : ℕ} (hp : p ∈ k.primeFactors) : Even (k.factorization p) := by
  have kne : k ≠ 0 := by obtain ⟨u, hu⟩ := ho; omega
  have div : k.factorization p + 1 ∣ (k.divisors.card) := by
    rw [Nat.card_divisors kne]
    exact Finset.dvd_prod_of_mem _ hp
  obtain ⟨t, ht⟩ := Odd.of_dvd_nat (odd_tau ho h) div
  exact ⟨t, by omega⟩

theorem odd_square {k : ℕ} (ho : Odd k) (h : (k ^ 3 ≡ (k.divisors.card) [MOD (∑ d ∈ k.divisors, d)])) : IsSquare k := by
  have kne : k ≠ 0 := by obtain ⟨u, hu⟩ := ho; omega
  refine (isSquare_iff_exists_sq _).mpr ⟨∏ p ∈ k.primeFactors, p ^ (k.factorization p / 2), ?_⟩
  rw [← Finset.prod_pow]
  calc
    k = ∏ p ∈ k.primeFactors, p ^ k.factorization p := by
      simpa [Finsupp.prod, Nat.support_factorization] using (Nat.prod_factorization_pow_eq_self kne).symm
    _ = _ := Finset.prod_congr rfl (by
      intro p hp
      obtain ⟨u, hu⟩ := even_exponents ho h hp
      rw [← pow_mul, show k.factorization p / 2 * 2 = k.factorization p by omega])

theorem tau_pow {p e : ℕ} (hp : p.Prime) : ((p ^ e).divisors.card) = e + 1 := by
  rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp]

private theorem sigma_pow {p e : ℕ} (hp : p.Prime) :
    (∑ d ∈ (p ^ e).divisors, d) = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  rw [← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow hp]

theorem period {p e : ℕ} (hp : p.Prime) :
    p ^ (e + 1) ≡ 1 [MOD (∑ d ∈ (p ^ e).divisors, d)] := by
  have ep := geom_sum_mul_of_one_le (show 1 ≤ p by have := hp.two_le; omega) (e + 1)
  have eq : p ^ (e+1) = (∑ d ∈ (p^e).divisors, d) * (p-1) + 1 := by
    rw [sigma_pow hp]
    have pp : 0 < p ^ (e + 1) := pow_pos hp.pos _
    omega
  rw [eq]
  simp

private theorem restrict_factor {p e r : ℕ} (hp : p.Prime) (hr : ¬ p ∣ r)
    (h : ((p^e*r) ^ 3 ≡ ((p^e*r).divisors.card) [MOD (∑ d ∈ (p^e*r).divisors, d)])) : (p^e*r)^3 ≡ ((p^e*r).divisors.card) [MOD (∑ d ∈ (p^e).divisors, d)] := by
  apply h.of_dvd
  have cp := (hp.coprime_iff_not_dvd.mpr hr).pow_left e
  rw [show (∑ d ∈ (p^e*r).divisors, d) = (∑ d ∈ (p^e).divisors, d) * (∑ d ∈ r.divisors, d) from cp.sum_divisors_mul]
  exact dvd_mul_right _ _

/-- Removing the prime power from the left side costs just a factor `p³` on the right. -/
theorem local_cofactor {p e r : ℕ} (hp : p.Prime) (hr : ¬ p ∣ r)
    (h : ((p^e*r) ^ 3 ≡ ((p^e*r).divisors.card) [MOD (∑ d ∈ (p^e*r).divisors, d)])) : r^3 ≡ ((p^e*r).divisors.card)*p^3 [MOD (∑ d ∈ (p^e).divisors, d)] := by
  have x := (restrict_factor hp hr h).mul_right (p^3)
  have per := ((period (e := e) hp).pow 3).mul_right (r^3)
  calc
    r^3 ≡ (p^(e+1))^3 * r^3 [MOD (∑ d ∈ (p^e).divisors, d)] := by simpa using per.symm
    _ = (p^e*r)^3 * p^3 := by rw [pow_succ]; ring
    _ ≡ _ [MOD (∑ d ∈ (p^e).divisors, d)] := x

/-- Reducing the exponent modulo `e+1` makes both sides small for a dominant prime. -/
theorem local_reduced {p e r : ℕ} (hp : p.Prime) (he : 2 ≤ e) (hr : ¬ p ∣ r)
    (h : ((p^e*r) ^ 3 ≡ ((p^e*r).divisors.card) [MOD (∑ d ∈ (p^e*r).divisors, d)])) : p^(e-2)*r^3 ≡ ((p^e*r).divisors.card) [MOD (∑ d ∈ (p^e).divisors, d)] := by
  have x := ((period (e := e) hp).pow 2).mul_right (p^(e-2)*r^3)
  calc
    _ ≡ (p^(e+1))^2 * (p^(e-2)*r^3) [MOD (∑ d ∈ (p^e).divisors, d)] := by simpa using x.symm
    _ = (p^e*r)^3 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add]
      congr 2
      omega
    _ ≡ _ [MOD (∑ d ∈ (p^e).divisors, d)] := restrict_factor hp hr h

theorem pow_lt_sigma {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    p ^ e < (∑ d ∈ (p ^ e).divisors, d) := by
  rw [sigma_pow hp, Finset.sum_range_succ]
  have one := Finset.single_le_sum (f := fun i => p ^ i) (s := Finset.range e)
    (fun i _ => Nat.zero_le (p ^ i)) (Finset.mem_range.mpr he)
  simp only [pow_zero] at one
  omega

/-- No prime power greater than one except 2 can satisfy the sequence congruence. -/
theorem prime_power_only_two {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (h : ((p^e) ^ 3 ≡ ((p^e).divisors.card) [MOD (∑ d ∈ (p^e).divisors, d)])) : p = 2 ∧ e = 1 := by
  have cap := pow_lt_sigma hp he
  have count : e+1 < (∑ d ∈ (p^e).divisors, d) := by have := Nat.lt_pow_self (n := e) hp.one_lt; omega
  by_cases early : e = 1
  · subst e
    have pc : p^3 ≡ 2 [MOD (∑ d ∈ (p^1).divisors, d)] := by
      change (p^1)^3 ≡ ((p^1).divisors.card) [MOD (∑ d ∈ (p^1).divisors, d)] at h
      rw [tau_pow hp] at h
      simpa using h
    have per : p^3 ≡ p [MOD (∑ d ∈ (p^1).divisors, d)] := by
      simpa [pow_succ] using (period (e := 1) hp).mul_right p
    exact ⟨(per.symm.trans pc).eq_of_lt_of_lt (by simpa using cap) count, rfl⟩
  have he2 : 2 ≤ e := by omega
  have eqn := local_reduced (e := e) (r := 1) hp he2 hp.not_dvd_one (by simpa using h)
  simp only [one_pow, mul_one, tau_pow hp] at eqn
  have eu := eqn.eq_of_lt_of_lt
    ((Nat.pow_le_pow_right hp.pos (show e - 2 ≤ e by omega)).trans_lt cap) count
  have big (j : ℕ) : j+6 < 2^(j+3) := by
    induction j with
    | zero => decide
    | succ j ih => rw [show j+1+3 = (j+3)+1 by omega, pow_succ]; omega
  have es : e ≤ 4 := by
    by_contra! high
    have v := big (e-5)
    rw [show e - 5 + 3 = e - 2 by omega] at v
    have zz := Nat.pow_le_pow_left hp.two_le (e-2)
    omega
  interval_cases e
  · norm_num at eu
  · norm_num at eu
    subst p
    norm_num at hp
  · norm_num at eu
    have pt := hp.two_le
    by_cases j : p = 2
    · subst p; norm_num at eu
    · nlinarith [show 3 ≤ p by omega]


/-- The base and exponent of every exact prime power in a solution satisfy the
cofactor bounds. In the main problem these apply to all prime factors of an odd solution. -/
def H1 : Prop := ∀ p e r : ℕ, p.Prime → 2 ≤ e → 2 ≤ r → ¬ p ∣ r →
  ((p^e*r) ^ 3 ≡ ((p^e*r).divisors.card) [MOD (∑ d ∈ (p^e*r).divisors, d)]) → (p^2 < r^3 ∧ (∀ t : ℕ, r ≤ 2^t → e < 3*t+7) ∧
    p^(e-2)*r^3 ≡ ((p^e*r).divisors.card) [MOD (∑ d ∈ (p^e).divisors, d)])

/-- What remains is the case of odd squares having at least two distinct prime factors.
Every exact prime power must satisfy both size bounds and the reduced congruence. -/
def H2 : Prop := ∀ k : ℕ, 1 < k → Odd k → IsSquare k → ¬ IsPrimePow k →
  (∀ p e r : ℕ, p.Prime → 2 ≤ e → 2 ≤ r → ¬ p ∣ r → k = p^e*r → (p^2 < r^3 ∧ (∀ t : ℕ, r ≤ 2^t → e < 3*t+7) ∧
    p^(e-2)*r^3 ≡ ((p^e*r).divisors.card) [MOD (∑ d ∈ (p^e).divisors, d)])) →
  ¬ (k ^ 3 ≡ (k.divisors.card) [MOD (∑ d ∈ k.divisors, d)])

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a323250.main := by
  intro bounds residual k hk candidate
  by_contra neven
  have odd := Nat.not_even_iff_odd.mp neven
  have np : ¬ IsPrimePow k := by
    rintro h
    obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff k).mp h
    obtain ⟨rfl,rfl⟩ := prime_power_only_two hp he candidate
    norm_num at odd
  exact residual k hk odd (odd_square odd candidate) np
    (by rintro p e r hp he hr cp rfl; exact bounds p e r hp he hr cp candidate) candidate

end OMA.R_oeis_a323250_R1
