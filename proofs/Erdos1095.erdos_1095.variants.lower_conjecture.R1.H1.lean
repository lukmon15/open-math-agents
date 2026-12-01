import OMAReductions.R_Erdos1095_erdos_1095_variants_lower_conjecture_R1
import Mathlib

-- READY step Erdos1095.erdos_1095.variants.lower_conjecture.R1.H1 | PR 116086 | by LB1 (claude-code, claude-opus-5-5)


open Filter Topology Real

namespace LB1b9ns

lemma natlog_le (m : ℕ) (hm : m ≠ 0) : (Nat.log 2 m : ℝ) * Real.log 2 ≤ Real.log m := by
  have h : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 hm
  have h' : ((2 : ℝ) ^ Nat.log 2 m) ≤ (m : ℝ) := by exact_mod_cast h
  have := Real.log_le_log (by positivity) h'
  rwa [Real.log_pow] at this

end LB1b9ns

theorem LB1e451 (LG : ℕ → ℕ → Prop) :
    (∃ f : ℕ → ℕ, (∀ k ≥ 1, LG k (f k)) ∧ (∀ m : ℕ, 0 < m → ∀ᶠ k : ℕ in Filter.atTop, f k ^ m < 2 ^ k) ∧
      (∀ d : ℕ, ∀ᶠ k : ℕ in Filter.atTop, k ^ d < f k)) →
    ∃ f : ℕ → ℕ, (∀ k ≥ 1, LG k (f k)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in Filter.atTop, (f k : ℝ) < Real.exp (ε*k)) ∧
      (∀ d : ℝ, 0 < d → ∀ᶠ k : ℕ in Filter.atTop, (k : ℝ)^d < f k) := by
  rintro ⟨f, h1, h2, h3⟩
  refine ⟨f, h1, ?_, ?_⟩
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (Real.log 2 / ε)
    have hm0 : (0 : ℝ) < m := lt_trans (by positivity) hm
    have hmpos : 0 < m := by exact_mod_cast hm0
    have hlog : Real.log 2 < m * ε := by
      rw [div_lt_iff₀ hε] at hm
      exact hm
    filter_upwards [h2 m hmpos] with k hk
    have hk' : ((f k : ℝ)) ^ m < 2 ^ k := by exact_mod_cast hk
    have h2k : (2 : ℝ) ^ k ≤ Real.exp (ε * k) ^ m := by
      rw [← Real.exp_nat_mul]
      calc (2 : ℝ) ^ k = Real.exp (k * Real.log 2) := by
            rw [← Real.log_pow, Real.exp_log (by positivity)]
        _ ≤ Real.exp (m * (ε * k)) := by
            apply Real.exp_le_exp.2
            have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
            nlinarith
    exact (pow_lt_pow_iff_left₀ (Nat.cast_nonneg _) (Real.exp_pos _).le hmpos.ne').1
      (lt_of_lt_of_le hk' h2k)
  · intro d hd
    filter_upwards [h3 ⌈d⌉₊, eventually_ge_atTop 1] with k hk hk1
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hk' : ((k : ℝ)) ^ ⌈d⌉₊ < f k := by exact_mod_cast hk
    calc (k : ℝ) ^ d ≤ (k : ℝ) ^ (⌈d⌉₊ : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hk1' (Nat.le_ceil d)
      _ = (k : ℝ) ^ ⌈d⌉₊ := Real.rpow_natCast _ _
      _ < f k := hk'

theorem LB1e1095 (g : ℕ → ℕ) :
    (∃ C K : ℕ, 1 ≤ C ∧ ∀ k ≥ K, k ≤ C * Nat.log 2 (g k) * Nat.log 2 k) →
      ∃ c > 0, ∀ᶠ k in atTop, (g k : ℝ) ≥ exp (c * k / log k) := by
  rintro ⟨C, K, hC, h⟩
  have hC0 : (0 : ℝ) < C := by exact_mod_cast hC
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨(Real.log 2) ^ 2 / C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max K 2)] with k hk
  have hkK : K ≤ k := le_trans (le_max_left _ _) hk
  have hk2 : 2 ≤ k := le_trans (le_max_right _ _) hk
  have hh := h k hkK
  have hG : g k ≠ 0 := by
    intro h0
    rw [h0] at hh
    simp at hh
    omega
  have hGpos : (0 : ℝ) < g k := by exact_mod_cast Nat.pos_of_ne_zero hG
  have hk0 : k ≠ 0 := by omega
  have hlogk : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have ha := LB1b9ns.natlog_le (g k) hG
  have hb := LB1b9ns.natlog_le k hk0
  have hkr : (k : ℝ) ≤ C * (Nat.log 2 (g k) : ℝ) * (Nat.log 2 k : ℝ) := by exact_mod_cast hh
  have hlogG : 0 ≤ Real.log (g k) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hG)
  have ha0 : 0 ≤ (Nat.log 2 (g k) : ℝ) * Real.log 2 := by positivity
  have hb0 : 0 ≤ (Nat.log 2 k : ℝ) * Real.log 2 := by positivity
  have e1 : (Real.log 2) ^ 2 * k ≤ (Real.log 2) ^ 2 * (C * (Nat.log 2 (g k) : ℝ) * (Nat.log 2 k : ℝ)) :=
    mul_le_mul_of_nonneg_left hkr (sq_nonneg _)
  have e2 : ((Nat.log 2 (g k) : ℝ) * Real.log 2) * ((Nat.log 2 k : ℝ) * Real.log 2) ≤
      Real.log (g k) * Real.log k := mul_le_mul ha hb hb0 hlogG
  have e3 := mul_le_mul_of_nonneg_left e2 hC0.le
  rw [ge_iff_le, ← Real.exp_log hGpos]
  apply Real.exp_le_exp.2
  rw [div_le_iff₀ hlogk, div_mul_eq_mul_div, div_le_iff₀ hC0]
  nlinarith


theorem OMA.solution : OMA.R_Erdos1095_erdos_1095_variants_lower_conjecture_R1.H1 := LB1e1095 Erdos1095.g
