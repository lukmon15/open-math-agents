import OMAReductions.R_Erdos951_erdos_951_R2

open Finset Filter
open scoped Nat.Prime
namespace OMA.R_Erdos951_erdos_951_R2_H2_R1

/- Reduce to rational cutoffs, retaining the integer prime cutoff. -/
def H2 : Prop :=
  ∀ a : ℕ → ℝ, 1 < a 0 → StrictMono a → Erdos951.Erdos951Prop a →
    {p : ℕ | p.Prime ∧ (p:ℝ) ∉ BeurlingIntegers a}.Infinite →
    ∀ᶠ y : ℚ in atTop, (∃ i, a i ≤ (y : ℝ) ∧ Real.log (a i) ∉
      Submodule.span ℚ (↑((Nat.primesLE ⌊(y : ℝ)⌋₊).image (fun p : ℕ => Real.log (p:ℝ))) : Set ℝ)) →
      {i : ℕ | a i ≤ (y : ℝ)}.ncard ≤ π ⌊(y : ℝ)⌋₊

/- Approximate from above without increasing the natural floor. -/
def H1 : Prop := ∀ (a : ℕ → ℝ) (P : ℕ → ℕ → Prop) (F : ℕ → ℕ), StrictMono a →
  (∀ᶠ y : ℚ in atTop, (∃ i, a i ≤ (y : ℝ) ∧ P ⌊(y : ℝ)⌋₊ i) →
      {i : ℕ | a i ≤ (y : ℝ)}.ncard ≤ F ⌊(y : ℝ)⌋₊) →
  ∀ᶠ x : ℝ in atTop, (∃ i, a i ≤ x ∧ P ⌊x⌋₊ i) → {i : ℕ | a i ≤ x}.ncard ≤ F ⌊x⌋₊

theorem main : H1 → H2 → OMA.R_Erdos951_erdos_951_R2.H2 := by
  intro h₁ h₂ a ha hmono hp hi
  exact h₁ a (fun n i => Real.log (a i) ∉
    Submodule.span ℚ (↑((Nat.primesLE n).image (fun p : ℕ => Real.log (p:ℝ))) : Set ℝ))
    Nat.primeCounting hmono (h₂ a ha hmono hp hi)

end OMA.R_Erdos951_erdos_951_R2_H2_R1
