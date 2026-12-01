import OMAReductions.R_Erdos1192_erdos_1192_R1
import Mathlib

/-! It suffices to bound the representation energy at dyadic endpoints. -/

open Erdos1192 Filter Finset Asymptotics

namespace OMA.R_Erdos1192_erdos_1192_R1_H2_R1

/-- A dyadic linear bound on any prefix sum of natural numbers interpolates to all large cutoffs. -/
def H1 : Prop := ∀ a : ℕ → ℕ, ∀ C J : ℕ,
  (∀ j : ℕ, J ≤ j → ∑ n ∈ range (2 ^ j + 1), a n ≤ C * 2 ^ j) →
  (fun x : ℕ ↦ ∑ n ∈ range (x + 1), (a n : ℝ)) =O[atTop] (fun x : ℕ ↦ (x : ℝ))

/-- Only the energy at integer powers of two needs a uniform numerical bound. -/
def H2 : Prop := ∀ r ≥ 3, ∃ A : Set ℕ, (∀ᶠ n in atTop, f_r A r n > 0) ∧
  ∃ C J : ℕ, ∀ j : ℕ, J ≤ j → ∑ n ∈ range (2 ^ j + 1), (f_r A r n) ^ 2 ≤ C * 2 ^ j

theorem main : H1 → H2 → OMA.R_Erdos1192_erdos_1192_R1.H2 := by
  intro hbridge h r hr
  obtain ⟨A, hpos, C, J, henergy⟩ := h r hr
  refine ⟨A, hpos, ?_⟩
  simpa only [Nat.cast_pow] using hbridge (fun n => (f_r A r n)^2) C J henergy

end OMA.R_Erdos1192_erdos_1192_R1_H2_R1
