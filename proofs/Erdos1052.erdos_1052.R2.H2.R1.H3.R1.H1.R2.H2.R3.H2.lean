import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H2_R3
import Mathlib

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H2_R3.H2 := by
  intro P e
  let F := P.filter (fun p => p % 3 = 2 ∧ Odd (e p))
  have h1 : ∏ _p ∈ F, 3 ∣ ∏ p ∈ F, (1 + p ^ e p) := by
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    obtain ⟨_, hp3, k, hk⟩ := Finset.mem_filter.mp hp
    have h4 : 4 ^ k % 3 = 1 := by rw [Nat.pow_mod]; norm_num
    rw [hk, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, hp3, pow_succ, pow_mul,
      Nat.mul_mod, show (2 : ℕ) ^ 2 = 4 by norm_num, h4]
  have h2 : ∏ p ∈ F, (1 + p ^ e p) ∣ ∏ p ∈ P, (1 + p ^ e p) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  rw [Finset.prod_const] at h1
  have hne : (∏ p ∈ P, (1 + p ^ e p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
  exact (Nat.prime_three.pow_dvd_iff_le_factorization hne).mp (h1.trans h2)
