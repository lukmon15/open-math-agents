import OMAReductions.R_oeis_a398768_R1_H2_R1
import Mathlib

-- Reduction oeis-a398768.R1.H2.R1.H2.R1 of step oeis-a398768.R1.H2.R1.H2
-- Credit: @Mob1K7105

namespace OMA.R_oeis_a398768_R1_H2_R1_H2_R1

-- Appending two sevens cycles the odd-length residues modulo 49.
private lemma repSevensOdd (n : ℕ) :
    let r := Nat.ofDigits 10 (List.replicate (2 * n + 1) 7) % 49
    r = 7 ∨ r = 42 ∨ r = 14 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change (Nat.ofDigits 10 (List.replicate (2 * n + 1) 7) % 49 = 7 ∨
      Nat.ofDigits 10 (List.replicate (2 * n + 1) 7) % 49 = 42 ∨
      Nat.ofDigits 10 (List.replicate (2 * n + 1) 7) % 49 = 14) at ih
    rw [show 2 * (n + 1) + 1 = (2 * n + 1 + 1) + 1 by omega]
    rw [List.replicate_succ, Nat.ofDigits_cons, List.replicate_succ, Nat.ofDigits_cons]
    rcases ih with h | h | h
    · right; left; omega
    · right; right; omega
    · left; omega

private lemma sevensDvd (digits : List ℕ) (h : ∀ d ∈ digits, d = 7) :
    7 ∣ Nat.ofDigits 10 digits := by
  induction digits with
  | nil => simp
  | cons d tail ih =>
    have hd := h d (by simp)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [Nat.dvd_iff_mod_eq_zero] at ht ⊢
    rw [Nat.ofDigits_cons, hd]
    omega

-- One exceptional digit has a nonzero contribution modulo 7.
private lemma singleNonseven (digits : List ℕ)
    (h : ∀ d ∈ digits, d = 3 ∨ d = 7 ∨ d = 9)
    (hc : digits.countP (· != 7) = 1) : ¬ 7 ∣ Nat.ofDigits 10 digits := by
  induction digits with
  | nil => simp at hc
  | cons d tail ih =>
    have ht := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hzero (hz : tail.countP (· != 7) = 0) : Nat.ofDigits 10 tail % 7 = 0 := by
      apply Nat.dvd_iff_mod_eq_zero.mp
      apply sevensDvd
      have hnone := List.countP_eq_zero.mp hz
      simpa using hnone
    rw [Nat.dvd_iff_mod_eq_zero, Nat.ofDigits_cons]
    rcases h d (by simp) with rfl | rfl | rfl
    · have hr := hzero (by simpa using hc)
      omega
    · have hr := ih ht (by simpa [List.countP_cons] using hc)
      rw [Nat.dvd_iff_mod_eq_zero] at hr
      omega
    · have hr := hzero (by simpa using hc)
      omega

private lemma threePowDvdProduct (digits : List ℕ)
    (h : ∀ d ∈ digits, d = 3 ∨ d = 7 ∨ d = 9) :
    3 ^ digits.countP (· != 7) ∣ digits.prod := by
  induction digits with
  | nil => simp
  | cons d tail ih =>
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rcases h d (by simp) with rfl | rfl | rfl
    · simpa [List.countP_cons, pow_succ'] using (mul_dvd_mul (dvd_refl 3) ht)
    · simpa [List.countP_cons] using (dvd_mul_of_dvd_right ht 7)
    · simpa [List.countP_cons, pow_succ'] using (mul_dvd_mul (by decide : 3 ∣ 9) ht)

private lemma manyNonsevens (digits : List ℕ)
    (h : ∀ d ∈ digits, d = 3 ∨ d = 7 ∨ d = 9)
    (hodd : Odd digits.length)
    (hdiv : digits.prod * digits.sum ∣ Nat.ofDigits 10 digits) :
    3 ≤ digits.length ∧ 2 ≤ digits.countP (· != 7) := by
  have hlen : 3 ≤ digits.length := by
    rcases hodd with ⟨n, hn⟩
    by_contra! hlt
    have hone : digits.length = 1 := by omega
    obtain ⟨d, rfl⟩ := List.length_eq_one_iff.mp hone
    rcases h d (by simp) with rfl | rfl | rfl <;> simp [Nat.ofDigits_cons] at hdiv
  have hp : digits.prod ∣ Nat.ofDigits 10 digits :=
    (dvd_mul_right _ _).trans hdiv
  refine ⟨hlen, ?_⟩
  by_contra! hc
  have hcases : digits.countP (· != 7) = 0 ∨ digits.countP (· != 7) = 1 := by omega
  rcases hcases with h0 | h1
  · have heq : ∀ d ∈ digits, d = 7 := by simpa using List.countP_eq_zero.mp h0
    have hform := List.eq_replicate_of_mem heq
    have hp49 : 49 ∣ digits.prod := by
      nth_rw 1 [hform]
      rw [List.prod_replicate]
      exact pow_dvd_pow 7 (by omega : 2 ≤ digits.length)
    have hmod := Nat.dvd_iff_mod_eq_zero.mp (hp49.trans hp)
    nth_rw 1 [hform] at hmod
    obtain ⟨m, hm⟩ := hodd
    rw [hm] at hmod
    have hr := repSevensOdd m
    omega
  · have h7 : 7 ∈ digits := by
      by_contra hn
      have hcount : digits.countP (· != 7) = digits.length := by
        apply List.countP_eq_length.mpr
        intro d hd
        have hne : d ≠ 7 := fun he => hn (he ▸ hd)
        simpa using hne
      omega
    exact singleNonseven digits h h1 ((List.dvd_prod h7).trans hp)

-- The digit product supplies two factors of 3, and 10 is 1 modulo 9.
private lemma nineDvdDigitSum (k : ℕ)
    (h : ∀ d ∈ Nat.digits 10 k, d = 3 ∨ d = 7 ∨ d = 9)
    (hc : 2 ≤ (Nat.digits 10 k).countP (· != 7))
    (hdiv : (Nat.digits 10 k).prod * (Nat.digits 10 k).sum ∣ k) :
    9 ∣ (Nat.digits 10 k).sum := by
  have hprod : 9 ∣ (Nat.digits 10 k).prod :=
    (pow_dvd_pow 3 hc).trans (threePowDvdProduct (Nat.digits 10 k) h)
  have hk : 9 ∣ k := hprod.trans ((dvd_mul_right _ _).trans hdiv)
  exact (Nat.modEq_digits_sum 9 10 (by decide) k).dvd_iff (dvd_refl 9) |>.mp hk

/-- The part of the problem involving only the digits 3 and 9. -/
def H1 : Prop := ∀ k : ℕ,
  (∀ d ∈ Nat.digits 10 k, d = 3 ∨ d = 9) →
  Odd (Nat.digits 10 k).length → 3 ≤ (Nat.digits 10 k).length →
  9 ∣ (Nat.digits 10 k).sum → ¬ ((Nat.digits 10 k).prod * (Nat.digits 10 k).sum) ∣ k

/-- The mixed case after ruling out zero or one occurrence of a digit other than 7. -/
def H2 : Prop := ∀ k : ℕ,
  (∀ d ∈ Nat.digits 10 k, d = 3 ∨ d = 7 ∨ d = 9) → 7 ∈ Nat.digits 10 k →
  Odd (Nat.digits 10 k).length → 2 ≤ (Nat.digits 10 k).countP (· != 7) →
  9 ∣ (Nat.digits 10 k).sum → ¬ ((Nat.digits 10 k).prod * (Nat.digits 10 k).sum) ∣ k

theorem main : H1 → H2 → OMA.R_oeis_a398768_R1_H2_R1.H2 := by
  intro h1 h2 k _ hdigits h5 hodd hdiv
  have hd (d : ℕ) (hm : d ∈ Nat.digits 10 k) : d = 3 ∨ d = 7 ∨ d = 9 := by
    rcases hdigits d hm with h3 | hfive | h7 | h9
    · exact Or.inl h3
    · exact (h5 (hfive ▸ hm)).elim
    · exact Or.inr (Or.inl h7)
    · exact Or.inr (Or.inr h9)
  have ⟨hlen, hc⟩ := manyNonsevens (Nat.digits 10 k) hd hodd
    (by simpa only [Nat.ofDigits_digits] using hdiv)
  have hs := nineDvdDigitSum k hd hc hdiv
  by_cases h7 : 7 ∈ Nat.digits 10 k
  · exact h2 k hd h7 hodd hc hs hdiv
  · apply h1 k _ hodd hlen hs hdiv
    intro d hm
    rcases hd d hm with hthree | hseven | hnine
    · exact Or.inl hthree
    · exact (h7 (hseven ▸ hm)).elim
    · exact Or.inr hnine

end OMA.R_oeis_a398768_R1_H2_R1_H2_R1
