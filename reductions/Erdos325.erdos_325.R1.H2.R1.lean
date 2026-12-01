import OMAReductions.R_Erdos325_erdos_325_R1

open Finset
open scoped Pointwise

namespace OMA.R_Erdos325_erdos_325_R1_H2_R1

/-- A positive integer moment of the collision count saves a full power. -/
def H2 : Prop := ∀ k : ℕ, 26 ≤ k → ∃ m A : ℕ, 1 ≤ m ∧
  ∀ B : ℕ, ((((Finset.Icc 1 B ×ˢ Finset.Icc 1 B ×ˢ Finset.Icc 1 B) ×ˢ
        (Finset.Icc 1 B ×ˢ Finset.Icc 1 B ×ˢ Finset.Icc 1 B)).filter
      fun p : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
        p.1.1 ^ k + p.1.2.1 ^ k + p.1.2.2 ^ k = p.2.1 ^ k + p.2.2.1 ^ k + p.2.2.2 ^ k ∧
          ¬ [p.2.1, p.2.2.1, p.2.2.2].Perm [p.1.1, p.1.2.1, p.1.2.2]).card) ^ m ≤ A * B ^ (3 * m - 1)

/-- A full power saving in an integer moment gives an inverse-moment power saving. -/
def H1 : Prop := ∀ f : ℕ → ℕ, (∃ m A : ℕ, 1 ≤ m ∧
  ∀ B : ℕ, f B ^ m ≤ A * B ^ (3 * m - 1)) →
    ∃ δ > (0 : ℝ), ∃ C : ℝ, ∀ B : ℕ, (f B : ℝ) ≤ C * (B : ℝ) ^ (3 - δ)

theorem main : H1 → H2 → OMA.R_Erdos325_erdos_325_R1.H2 := by
  intro h₁ h₂ k hk
  exact h₁ (fun B => (((Finset.Icc 1 B ×ˢ Finset.Icc 1 B ×ˢ Finset.Icc 1 B) ×ˢ
        (Finset.Icc 1 B ×ˢ Finset.Icc 1 B ×ˢ Finset.Icc 1 B)).filter
      fun p : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
        p.1.1 ^ k + p.1.2.1 ^ k + p.1.2.2 ^ k = p.2.1 ^ k + p.2.2.1 ^ k + p.2.2.2 ^ k ∧
          ¬ [p.2.1, p.2.2.1, p.2.2.2].Perm [p.1.1, p.1.2.1, p.1.2.2]).card) (h₂ k hk)

end OMA.R_Erdos325_erdos_325_R1_H2_R1
