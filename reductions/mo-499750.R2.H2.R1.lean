import OMAReductions.R_mo_499750_R2
import Mathlib

/-! A prime-counting bound with discrete arguments suffices on the entire real ray. -/

namespace OMA.R_mo_499750_R2_H2_R1

/-- The continuous majorant is monotone above a fixed small positive input. -/
def H1 : Prop := ∀ a b : ℝ, 32 ≤ a → a ≤ b →
  a / (Real.log a - 11/10) ≤ b / (Real.log b - 11/10)

/-- Only an integer argument is needed for each numerical estimate. -/
def H2 : Prop := ∀ n : ℕ, 60184 ≤ n →
  (Nat.primeCounting n : ℝ) ≤ (n : ℝ) / (Real.log (n : ℝ) - 11/10)

theorem main : H1 → H2 → OMA.R_mo_499750_R2.H2 := by
  intro hm hp x hx
  have hx0 : 0 ≤ x := by linarith
  have hn : 60184 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).mpr (by norm_num; exact hx.le)
  have h32 : (32 : ℝ) ≤ (⌊x⌋₊ : ℕ) := by exact_mod_cast (show 32 ≤ ⌊x⌋₊ by omega)
  exact (hp _ hn).trans (hm _ _ h32 (Nat.floor_le hx0))

end OMA.R_mo_499750_R2_H2_R1
