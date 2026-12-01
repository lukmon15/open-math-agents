import OMAReductions.R_Erdos564_erdos_564_R1
import Mathlib

/-! A single finite coloring certificate at each integer double-exponential cutoff. -/

open Filter

namespace OMA.R_Erdos564_erdos_564_R1_H1_R3

/-- Restricting colors to fewer vertices transports the finite Ramsey property. -/
def H1 : Prop := ∀ m n k : ℕ, m ≤ n → (∀ f : Finset (Fin m) → Fin 3, ∃ S : Finset (Fin m), S.card = k ∧
    ∃ b : Fin 3, ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b) → (∀ f : Finset (Fin n) → Fin 3, ∃ S : Finset (Fin n), S.card = k ∧
    ∃ b : Fin 3, ∀ e : Finset (Fin n), e ⊆ S → e.card = 3 → f e = b)

/-- A single avoiding coloring at the integer cutoff for each sufficiently large order. -/
def H2 : Prop := ∃ d : ℕ, 0 < d ∧ ∀ᶠ k : ℕ in atTop,
  ¬ (∀ f : Finset (Fin (2 ^ (2 ^ (k / d)))) → Fin 3, ∃ S : Finset (Fin (2 ^ (2 ^ (k / d)))), S.card = k ∧
    ∃ b : Fin 3, ∀ e : Finset (Fin (2 ^ (2 ^ (k / d)))), e ⊆ S → e.card = 3 → f e = b)

theorem main : H1 → H2 → OMA.R_Erdos564_erdos_564_R1.H1 := by
  intro hmono h
  obtain ⟨d, hd, h⟩ := h
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨1 / (2 * (d : ℝ)), by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop (2 * d)] with k hk hk'
  intro m hm
  have hm' : 2 ^ (2 ^ (k / d)) ≤ m := by
    by_contra! hc
    exact hk (hmono m _ k hc.le hm)
  have hmul : k ≤ (k / d) * d * 2 := by
    have hdiv : 1 ≤ k / d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
    have hle : d ≤ (k / d) * d := by simpa using Nat.mul_le_mul_right d hdiv
    have hmod := Nat.mod_lt k hd
    have hsum := Nat.mod_add_div k d
    rw [mul_comm d (k / d)] at hsum
    omega
  have hb : (1 / (2 * (d : ℝ))) * k ≤ (k / d : ℕ) := by
    have hmulR : (k : ℝ) ≤ ((k / d : ℕ) : ℝ) * (d : ℝ) * 2 := by exact_mod_cast hmul
    rw [one_div, inv_mul_eq_div]
    exact (div_le_iff₀ (by positivity : 0 < 2 * (d : ℝ))).mpr (by linarith)
  have hpow : (2 : ℝ) ^ ((1 / (2 * (d : ℝ))) * k) ≤ (2 : ℝ) ^ ((k / d : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hb
  apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hpow).trans
  rw [Real.rpow_natCast]
  have hcast : (2 : ℝ) ^ (k / d) = ((2 ^ (k / d) : ℕ) : ℝ) := by norm_cast
  rw [hcast, Real.rpow_natCast]
  exact_mod_cast hm'

end OMA.R_Erdos564_erdos_564_R1_H1_R3
