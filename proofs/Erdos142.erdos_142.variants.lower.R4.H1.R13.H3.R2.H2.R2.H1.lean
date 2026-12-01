import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2_H2_R2
import Mathlib
-- Step Erdos142.erdos_142.variants.lower.R4.H1.R13.H3.R2.H2.R2.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R4.H1.R13.H3.R2.H2.R2
-- Credit: @weed1231

open Filter

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2_H2_R2.H1 := by
  intro C δ hδ
  have hlog : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun p : ℕ => Real.log (p : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp hlog
  filter_upwards [hlog.eventually_gt_atTop 0, hpow.eventually_ge_atTop (max C 1)] with p hL hLd
  set L := Real.log (p : ℝ)
  have hA : 0 < L ^ (1 + δ) := Real.rpow_pos_of_pos hL _
  have hB : 0 < L ^ δ := Real.rpow_pos_of_pos hL _
  have hsplit : L ^ (1 + 2 * δ) = L ^ (1 + δ) * L ^ δ := by
    rw [← Real.rpow_add hL]; ring_nf
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hC : C ≤ L ^ δ := le_trans (le_max_left _ _) hLd
  rw [hsplit, div_le_div_iff₀ (mul_pos hA hB) hA]
  have : C * (p : ℝ) ≤ L ^ δ * (p : ℝ) := mul_le_mul_of_nonneg_right hC hp0
  nlinarith [mul_le_mul_of_nonneg_left this hA.le]
