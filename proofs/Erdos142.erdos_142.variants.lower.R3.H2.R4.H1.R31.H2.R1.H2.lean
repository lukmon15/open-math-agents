import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R31_H2_R1
import Mathlib
open Real

/-!
# Summability of exp(-c (log b^j)^ε)

Step H2 of reduction R3.H2.R4.H1.R31.H2.R1 of Erdős 142 (reduction by @bennybuoy): for b > 1 and
c, ε > 0 the series Σ_j exp(-c (log b^j)^ε) converges. Elementary calculus.

Proof. log b^j = j log b, so the term is exp(-a j^ε) with a = c (log b)^ε > 0. Since
log j = o(j^ε), eventually 2 log j ≤ a j^ε, so the term is at most exp(-2 log j) = j^(-2),
which is summable.
-/

open Asymptotics in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R31_H2_R1.H2 := by
  intro b c ε hb hc hε
  have hlb : 0 < log b := log_pos hb
  have ha : 0 < c * (log b) ^ ε := mul_pos hc (rpow_pos_of_pos hlb ε)
  have hlo := (isLittleO_log_rpow_atTop hε).bound (half_pos ha)
  have hev : ∀ᶠ j : ℕ in Filter.atTop,
      ‖log (j : ℝ)‖ ≤ c * (log b) ^ ε / 2 * ‖(j : ℝ) ^ ε‖ :=
    tendsto_natCast_atTop_atTop.eventually hlo
  have hs : Summable (fun j : ℕ => (((j : ℝ)) ^ 2)⁻¹) :=
    summable_nat_pow_inv.mpr (by norm_num)
  refine Summable.of_norm_bounded_eventually_nat hs ?_
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with j hj h1
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast h1
  have hj0 : (0 : ℝ) < j := lt_of_lt_of_le one_pos hj1
  rw [norm_of_nonneg (exp_pos _).le]
  have hlogj : 0 ≤ log (j : ℝ) := log_nonneg hj1
  rw [norm_of_nonneg hlogj, norm_of_nonneg (rpow_nonneg hj0.le ε)] at hj
  have e1 : log (b ^ j) = (j : ℝ) * log b := log_pow b j
  have e2 : ((j : ℝ) * log b) ^ ε = (j : ℝ) ^ ε * (log b) ^ ε :=
    mul_rpow hj0.le hlb.le
  have e4 : log ((j : ℝ) ^ 2) = 2 * log (j : ℝ) := by
    rw [log_pow]; norm_num
  have e3 : (((j : ℝ)) ^ 2)⁻¹ = exp (-(2 * log (j : ℝ))) := by
    rw [← e4, exp_neg, exp_log (by positivity)]
  rw [e1, e2, e3]
  apply exp_le_exp.mpr
  linarith
