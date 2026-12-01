import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R3
import Mathlib

namespace OMAA6deTopPrime


theorem aux (p n : ℕ) (hp : 0 < p) :
    ∀ j : ℕ, (∀ r < j, 2 * ((n / p ^ r) % p) < p) → 2 * (n % p ^ j) < p ^ j := by
  intro j
  induction j with
  | zero => intro _; simp [Nat.mod_one]
  | succ j ih =>
    intro h
    have h1 : 2 * (n % p ^ j) < p ^ j := ih (fun r hr => h r (by omega))
    have h2 : 2 * ((n / p ^ j) % p) < p := h j (by omega)
    have e : n % p ^ (j + 1) = n % p ^ j + p ^ j * ((n / p ^ j) % p) := Nat.mod_pow_succ
    have m : p ^ j * (2 * ((n / p ^ j) % p) + 1) ≤ p ^ j * p := Nat.mul_le_mul_left _ h2
    have e2 : p ^ j * (2 * ((n / p ^ j) % p) + 1) = 2 * (p ^ j * ((n / p ^ j) % p)) + p ^ j := by ring
    have e3 : p ^ (j + 1) = p ^ j * p := pow_succ p j
    rw [e, e3]
    omega

theorem carry_to_digit : ∀ p n : ℕ, p.Prime → (∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)) →
    (p ≤ 2 * (n % p) ∨ ∃ r : ℕ, 1 ≤ r ∧ p ≤ 2 * ((n / p ^ r) % p)) := by
  intro p n hp ⟨j, _, hc⟩
  by_contra hne
  push Not at hne
  obtain ⟨h0, hr⟩ := hne
  have hall : ∀ r < j, 2 * ((n / p ^ r) % p) < p := by
    intro r _
    rcases Nat.eq_zero_or_pos r with rfl | hr1
    · simpa using h0
    · exact hr r hr1
  have := aux p n hp.pos j hall
  omega


theorem digit_to_carry (p m s : ℕ) (hr : p ≤ 2 * (m / p ^ s % p)) : p ^ (s + 1) ≤ 2 * (m % p ^ (s + 1)) := by
  rw [Nat.mod_pow_succ, pow_succ]
  calc p ^ s * p = p * p ^ s := by ring
    _ ≤ 2 * (m / p ^ s % p) * p ^ s := Nat.mul_le_mul_right _ hr
    _ = 2 * (p ^ s * (m / p ^ s % p)) := by ring
    _ ≤ 2 * (m % p ^ s + p ^ s * (m / p ^ s % p)) := Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)

theorem kummer : ∀ p n : ℕ, p.Prime → (p ∣ n.centralBinom ↔ ∃ r : ℕ, p ≤ 2 * ((n / p ^ r) % p)) := by
  intro p n hp
  haveI := Fact.mk hp
  have hv : padicValNat p n.centralBinom =
      ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun i => p ^ i ≤ n % p ^ i + (2 * n - n) % p ^ i)).card := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact padicValNat_choose (by omega) (by omega)
  have hsub : 2 * n - n = n := by omega
  rw [hsub] at hv
  rw [dvd_iff_padicValNat_ne_zero (Nat.centralBinom_ne_zero n), hv, Ne, Finset.card_eq_zero,
    ← Ne, ← Finset.nonempty_iff_ne_empty]
  constructor
  · rintro ⟨i, hi⟩
    rw [Finset.mem_filter, Finset.mem_Ico] at hi
    have hc : p ^ i ≤ 2 * (n % p ^ i) := by rw [two_mul]; exact hi.2
    rcases carry_to_digit p n hp ⟨i, hi.1.1, hc⟩ with h0 | ⟨r, _, hr⟩
    · exact ⟨0, by simpa using h0⟩
    · exact ⟨r, hr⟩
  · rintro ⟨r, hr⟩
    have hc := digit_to_carry p n r hr
    have hle : 2 * (n % p ^ (r + 1)) ≤ 2 * n := Nat.mul_le_mul_left 2 (Nat.mod_le _ _)
    have hlog := Nat.le_log_of_pow_le hp.one_lt (hc.trans hle)
    refine ⟨r + 1, ?_⟩
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [← two_mul]; exact hc


theorem main : ∀ k n i p : ℕ, k + 2 ≤ n → i < k + 2 → p.Prime → k + 2 < p → p ∣ n - i →
    2 * n < p ^ 2 → p ≤ 2 * i → (n - i).factorization p ≤ n.centralBinom.factorization p := by
  intro k n i p hkn hik hp hkp hd h2n hpi
  have hni : n - i ≠ 0 := by omega
  have hle1 : (n - i).factorization p ≤ 1 := by
    by_contra hc
    have h2 : p ^ 2 ∣ n - i := (hp.pow_dvd_iff_le_factorization hni).mpr (by omega)
    have := Nat.le_of_dvd (by omega) h2
    omega
  have hmod : n % p = i := by
    obtain ⟨c, hc⟩ := hd
    have hn : n = p * c + i := by omega
    rw [hn, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hdiv : p ∣ n.centralBinom := (kummer p n hp).mpr ⟨0, by simpa [hmod] using hpi⟩
  have hpos := hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero n) hdiv
  omega

end OMAA6deTopPrime

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R3.H1 := OMAA6deTopPrime.main
