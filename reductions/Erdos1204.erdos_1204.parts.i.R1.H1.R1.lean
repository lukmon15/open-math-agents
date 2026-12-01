import OMAReductions.R_Erdos1204_erdos_1204_parts_i_R1
import Mathlib

open Filter Finset
open scoped Classical

namespace OMA.R_Erdos1204_erdos_1204_parts_i_R1_H1_R1

/-- The upper integral-sum comparison for the harmonic series. -/
def H1 : Prop := ∀ n : ℕ, Real.log (n + 1 : ℝ) ≤
  ∑ i ∈ range n, (1 : ℝ) / (i + 1)

/-- A sieve bound tested at rational harmonic-number cutoffs and integer precisions. -/
def H2 : Prop := ∀ d : ℕ, ∀ᶠ k : ℕ in atTop, ∀ m t : ℕ,
  ((d + 1 : ℕ) : ℚ) * m < (d : ℚ) * k * (∑ i ∈ range k, (1 : ℚ) / (i + 1)) →
    ((Icc 0 m).filter (fun a => ∀ p : ℕ, p.Prime → p ≤ k → ¬ p ∣ t+a)).card < k

theorem main : H1 → H2 → OMA.R_Erdos1204_erdos_1204_parts_i_R1.H1 := by
  intro hl hs ε hε
  obtain ⟨d, hd⟩ := exists_nat_gt (1 / ε)
  have hd' : 1 ≤ (d + 1 : ℝ) * ε := by
    have hh := (div_lt_iff₀ hε).mp hd
    nlinarith
  filter_upwards [hs d, eventually_ge_atTop (1 : ℕ)] with k hk hk1
  intro m t hm
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hnon : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hkR
  have hlog : Real.log (k : ℝ) ≤ (((∑ i ∈ range k, (1 : ℚ) / (i + 1)) : ℚ) : ℝ) :=
    by
      push_cast
      exact (Real.log_le_log (by linarith) (by linarith : (k : ℝ) ≤ k + 1)).trans (hl k)
  have hd'' : (d + 1 : ℝ) * (1 - ε) ≤ d := by nlinarith
  have hb := mul_le_mul_of_nonneg_right hd'' (show 0 ≤ (k : ℝ) * Real.log (k : ℝ) by positivity)
  have hh := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (d : ℝ) * k by positivity)
  apply hk m t
  have hc : (d + 1 : ℝ) * m < (d : ℝ) * k * (((∑ i ∈ range k, (1 : ℚ) / (i + 1)) : ℚ) : ℝ) := by
    have hm' := mul_lt_mul_of_pos_left hm (show 0 < (d + 1 : ℝ) by positivity)
    calc
      (d + 1 : ℝ) * m < (d + 1 : ℝ) * ((1 - ε) * k * Real.log (k : ℝ)) := hm'
      _ = ((d + 1 : ℝ) * (1 - ε)) * ((k : ℝ) * Real.log (k : ℝ)) := by ring
      _ ≤ (d : ℝ) * ((k : ℝ) * Real.log (k : ℝ)) := hb
      _ = (d : ℝ) * k * Real.log (k : ℝ) := by ring
      _ ≤ _ := hh
  exact_mod_cast hc

end OMA.R_Erdos1204_erdos_1204_parts_i_R1_H1_R1
