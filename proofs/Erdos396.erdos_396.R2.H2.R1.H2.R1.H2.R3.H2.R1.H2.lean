import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R3_H2_R1
import Mathlib

namespace Erdos396erdos396R1H2R2H2R1H2R1H2

private lemma pow_le_two_mul_of_high_digit {n p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    (hd : p ≤ 2 * ((n / p ^ (j - 1)) % p)) : p ^ j ≤ 2 * n := by
  have hj_eq : j = (j - 1) + 1 := by omega
  have hpow : p ^ j = p * p ^ (j - 1) := by
    conv_lhs => rw [hj_eq, pow_succ']
  have hdle : (n / p ^ (j - 1)) % p ≤ n / p ^ (j - 1) := Nat.mod_le _ _
  have hmul1 : ((n / p ^ (j - 1)) % p) * p ^ (j - 1) ≤ n := by
    calc ((n / p ^ (j - 1)) % p) * p ^ (j - 1)
        ≤ (n / p ^ (j - 1)) * p ^ (j - 1) := Nat.mul_le_mul_right _ hdle
      _ ≤ n := Nat.div_mul_le_self n _
  rw [hpow]
  calc p * p ^ (j - 1) ≤ (2 * ((n / p ^ (j - 1)) % p)) * p ^ (j - 1) := Nat.mul_le_mul_right _ hd
    _ = 2 * (((n / p ^ (j - 1)) % p) * p ^ (j - 1)) := by ring
    _ ≤ 2 * n := Nat.mul_le_mul_left 2 hmul1

end Erdos396erdos396R1H2R2H2R1H2R1H2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R3_H2_R1.H2 := by
  intro n p hp _
  refine Finset.card_le_card fun j hj => ?_
  obtain ⟨hjI, hdig⟩ := Finset.mem_filter.mp hj
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hjI).1
  have hpow := Erdos396erdos396R1H2R2H2R1H2R1H2.pow_le_two_mul_of_high_digit hp hj1 hdig
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, Nat.le_log_of_pow_le hp.one_lt hpow⟩, hdig⟩
