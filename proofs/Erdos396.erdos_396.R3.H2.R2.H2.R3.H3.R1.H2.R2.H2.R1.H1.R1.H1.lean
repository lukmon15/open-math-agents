import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R2_H2_R1_H1_R1
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R1.H2.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R1.H2.R2.H2.R1.H1.R1
-- Credit: @weed1231
-- m % p ^ (r + 1) = m % p ^ r + p ^ r * (m / p ^ r % p) ≥ p ^ r * (m / p ^ r % p).

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R2_H2_R1_H1_R1.H1 := by
  intro p m r hd
  calc
    p ^ (r + 1) = p ^ r * p := pow_succ _ _
    _ ≤ p ^ r * (2 * (m / p ^ r % p)) := Nat.mul_le_mul_left _ hd
    _ = 2 * (p ^ r * (m / p ^ r % p)) := by ring
    _ ≤ 2 * (m % p ^ (r + 1)) := by
      rw [Nat.mod_pow_succ]
      exact Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)
