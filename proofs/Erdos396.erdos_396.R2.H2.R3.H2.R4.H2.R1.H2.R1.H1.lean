import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R1
import Mathlib

namespace OMAA6deShiftCarry

theorem digit_to_carry (p m s : ℕ) (hr : p ≤ 2 * (m / p ^ s % p)) : p ^ (s + 1) ≤ 2 * (m % p ^ (s + 1)) := by
  rw [Nat.mod_pow_succ, pow_succ]
  calc p ^ s * p = p * p ^ s := by ring
    _ ≤ 2 * (m / p ^ s % p) * p ^ s := Nat.mul_le_mul_right _ hr
    _ = 2 * (p ^ s * (m / p ^ s % p)) := by ring
    _ ≤ 2 * (m % p ^ s + p ^ s * (m / p ^ s % p)) := Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)

theorem main : ∀ n p i s : ℕ, 0 < p → i < p → i ≤ n → p ∣ n - i →
    p ≤ 2 * ((((n - i) / p) / p ^ s) % p) → p ^ (s + 2) ≤ 2 * (n % p ^ (s + 2)) := by
  intro n p i s hp hip hin hd hr
  obtain ⟨q, hq⟩ := hd
  have hq' : (n - i) / p = q := by rw [hq, Nat.mul_div_cancel_left _ hp]
  have hn : n = p * q + i := by omega
  have h1 : n / p = q := by
    rw [hn, Nat.mul_add_div hp, Nat.div_eq_of_lt hip, add_zero]
  have h2 : n / p ^ (s + 1) = q / p ^ s := by
    rw [pow_succ', ← Nat.div_div_eq_div_mul, h1]
  rw [hq'] at hr
  have := digit_to_carry p n (s + 1) (by rw [h2]; exact hr)
  simpa using this

end OMAA6deShiftCarry

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R1.H1 := OMAA6deShiftCarry.main
