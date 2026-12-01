import FormalConjectures.ErdosProblems.«396»
import Mathlib

-- Reduction Erdos396.erdos_396.R25 of Erdős Problem 396

/-!
# Cubic Factorial Divisibility Equivalence and Three-Point Legendre Convexity Law (`R25`)

We reformulate and reduce Erdős Problem 396 via the exact cubic factorial identity
`n.centralBinom * (n.descFactorial (k + 1))⁻¹ = (2 * n)! * (n - (k + 1))! / (n!)³`:

1. **Cubic Factorial Identity & Three-Point Legendre Valuation Equivalence (`H1`)**:
   - for all `m ≤ n`, `n.descFactorial m * (n - m).factorial = n.factorial`, and for all `n : ℕ`,
     `n.centralBinom * n.factorial * n.factorial = (2 * n).factorial`;
   - consequently, for all `k < n`:
     - `n.descFactorial (k + 1) ∣ n.centralBinom ↔
         (n.factorial) ^ 3 ∣ (2 * n).factorial * (n - (k + 1)).factorial`, and
     - for every `p : ℕ`,
       `(n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p ↔
         3 * (n.factorial).factorization p ≤
           ((2 * n).factorial).factorization p + ((n - (k + 1)).factorial).factorization p`.
2. **Unconditional `p > n` Factorial Support Vanishing & `p ≤ n` Legendre Convexity Core (`main`)**:
   we prove unconditionally that every prime `p > n` satisfies `(n.factorial).factorization p = 0`
   (so `3 * v_p(n!) = 0 ≤ v_p((2n)!) + v_p((n - k - 1)!)` holds automatically), reducing Erdős
   Problem 396 strictly to primes `p ≤ n` in the three-point factorial valuation inequality.
-/

namespace OMA.R_Erdos396_erdos_396_R25

/-- Exact factorial-product identities, cubic factorial divisibility equivalence
`(n!)³ ∣ (2n)! * (n - (k + 1))!`, and three-point Legendre valuation convexity equivalence. -/
def H1 : Prop :=
  (∀ n m : ℕ, m ≤ n → n.descFactorial m * (n - m).factorial = n.factorial) ∧
  (∀ n : ℕ, n.centralBinom * n.factorial * n.factorial = (2 * n).factorial) ∧
  (∀ k n : ℕ, k < n →
    (n.descFactorial (k + 1) ∣ n.centralBinom ↔
      (n.factorial) ^ 3 ∣ (2 * n).factorial * (n - (k + 1)).factorial) ∧
    (∀ p : ℕ,
      (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p ↔
        3 * (n.factorial).factorization p ≤
          ((2 * n).factorial).factorization p + ((n - (k + 1)).factorial).factorization p))

/-- Three-point factorial valuation convexity core restricted to primes `p ≤ n`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ,
    k < n ∧
    ∀ p : ℕ, p.Prime → p ≤ n →
      3 * (n.factorial).factorization p ≤
        ((2 * n).factorial).factorization p + ((n - (k + 1)).factorial).factorization p

lemma not_prime_dvd_factorial_of_gt {p m : ℕ} (hp : p.Prime) (hgt : m < p) :
    ¬ p ∣ m.factorial := by
  induction m with
  | zero => exact hp.not_dvd_one
  | succ m ih =>
    rw [Nat.factorial_succ]
    intro hd
    rcases hp.dvd_mul.mp hd with h1 | h2
    · have hle := Nat.le_of_dvd (by omega) h1
      omega
    · exact ih (by omega) h2

theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  rintro ⟨_, _, h_equiv⟩ h2 k
  obtain ⟨n, hkn, h_le_n⟩ := h2 k
  refine ⟨n, ?_⟩
  obtain ⟨h_cubic, h_val⟩ := h_equiv k n hkn
  rw [h_cubic]
  have hlhs_nz : (n.factorial) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.factorial_ne_zero n)
  have hrhs_nz : (2 * n).factorial * (n - (k + 1)).factorial ≠ 0 :=
    mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
  rw [← Nat.factorization_le_iff_dvd hlhs_nz hrhs_nz]
  intro p
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _), Finsupp.add_apply]
  by_cases hp : p.Prime
  · by_cases hple : p ≤ n
    · exact h_le_n p hp hple
    · push Not at hple
      have hf0 : (n.factorial).factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (not_prime_dvd_factorial_of_gt hp hple)
      rw [hf0, mul_zero]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, mul_zero]
    exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R25
