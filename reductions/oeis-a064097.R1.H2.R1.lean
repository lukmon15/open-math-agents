import OMAReductions.R_oeis_a064097_R1
import Mathlib

/-!
# A064097: a sieve for the logarithmic upper bound

The finite test below is stronger than the desired upper bound: it saves a whole
unit at `2*q`. That unit pays for the prime step whenever `2*q ∣ p-1`, even for
arbitrarily large `p`. Failure is consequently confined to primes for which
`p-1` is not divisible by twice any small prime. No test of the first few
*arguments* of the conjecture alone yields this conclusion.

Source: OEIS A064097. The prime-deficit sieve and cutoff 2000000 were suggested
by the campaign's ra-9; the finite test is a hypothesis here, not an appeal to
an external program or a claimed proof of the conjecture.
-/

namespace OMA.R_oeis_a064097_R1_H2_R1

open Real

/-- A finite collection of surplus estimates at twice a prime. -/
def H1 : Prop := ∀ a : ℕ → ℕ, a 1 = 0 →
  (∀ p : ℕ, p.Prime → a p = 1 + a (p - 1)) →
  (∀ n m : ℕ, 1 < n → 1 < m → a (n*m) = a n + a m) →
  ∀ q : ℕ, q.Prime → q ≤ 2000000 →
    1 + (a (2*q) : ℝ) ≤ (5/2 : ℝ) * log ((2*q : ℕ) : ℝ)

/-- The remaining primes; apart from 2 and 3, the odd part of `p-1`
is rough and `p-1` is exactly twice that odd part. -/
def H2 : Prop := ∀ a : ℕ → ℕ, a 1 = 0 →
  (∀ p : ℕ, p.Prime → a p = 1 + a (p - 1)) →
  (∀ n m : ℕ, 1 < n → 1 < m → a (n*m) = a n + a m) →
  ∀ p : ℕ, p.Prime → (∀ q : ℕ, q.Prime → q ≤ 2000000 → ¬ 2*q ∣ p-1) →
    (a p : ℝ) < (5/2 : ℝ) * log (p : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a064097_R1.H2 := by
  intro small rough a hone hprime hmul n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hp : n.Prime
    · by_cases h : ∀ q : ℕ, q.Prime → q ≤ 2000000 → ¬ 2*q ∣ n-1
      · exact rough a hone hprime hmul n hp h
      push_neg at h
      obtain ⟨q, hq, hlim, m, hm⟩ := h
      have hq2 := hq.two_le
      have hD : 1 < 2*q := by omega
      have hmpos : 0 < m := by
        by_contra! hz
        have he : m = 0 := by omega
        simp [he] at hm
        omega
      have hmlt : m < n := (Nat.le_of_dvd (by omega : 0 < n-1)
        (show m ∣ n-1 from ⟨2*q, by simpa [Nat.mul_comm] using hm⟩)).trans_lt (by omega)
      have hbound : (a m : ℝ) ≤ (5/2 : ℝ)*log (m : ℝ) := by
        by_cases hm1 : m = 1
        · simp [hm1, hone]
        · exact (ih m hmlt (by omega)).le
      have hadd : a (n-1) = a (2*q) + a m := by
        rw [hm]
        by_cases hm1 : m = 1
        · simp [hm1, hone]
        · exact hmul _ _ hD (by omega)
      have hlog : log ((n-1 : ℕ) : ℝ) = log ((2*q : ℕ) : ℝ) + log (m : ℝ) := by
        rw [hm, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      have hlt : log ((n-1 : ℕ) : ℝ) < log (n : ℝ) :=
        Real.log_lt_log (by exact_mod_cast (show 0 < n-1 by omega))
          (by exact_mod_cast (show n-1 < n by omega))
      have hs := small a hone hprime hmul q hq hlim
      rw [hprime n hp, hadd]
      push_cast
      linarith
    · obtain ⟨d, ⟨m, rfl⟩, hd, hdlt⟩ := Nat.exists_dvd_of_not_prime2 hn hp
      have hm : 1 < m := by nlinarith
      have hmb : m < d*m := by nlinarith
      have hd' := ih d hdlt hd
      have hm' := ih m hmb hm
      rw [hmul d m hd hm, Nat.cast_add, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      linarith

end OMA.R_oeis_a064097_R1_H2_R1
