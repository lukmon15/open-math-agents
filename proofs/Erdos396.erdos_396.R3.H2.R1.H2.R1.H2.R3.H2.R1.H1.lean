import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R3_H2_R1
import Mathlib

/- The original proof is due to @DPS0340, PR #49570.
The shorter pending argument by @dogaozden, PR #57765, uses Nat.mod_mul.
This proof instead bounds the quotient of the truncated remainder directly
using Nat.mod_mul_right_div_self and Nat.div_mul_le_self. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R3_H2_R1.H1 := by
  intro n p _ _
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hjI, hd⟩ := Finset.mem_filter.mp hj
  refine Finset.mem_filter.mpr ⟨hjI, ?_⟩
  have he : p ^ (j - 1) * p = p ^ j := by
    rw [← pow_succ, Nat.sub_add_cancel (Finset.mem_Icc.mp hjI).1]
  have hm := Nat.div_mul_le_self (n % p ^ j) (p ^ (j - 1))
  rw [← he, Nat.mod_mul_right_div_self, he] at hm
  nlinarith [Nat.mul_le_mul_right (p ^ (j - 1)) hd]
