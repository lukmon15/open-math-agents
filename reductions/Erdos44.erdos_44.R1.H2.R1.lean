import OMAReductions.R_Erdos44_erdos_44_R1

namespace OMA.R_Erdos44_erdos_44_R1_H2_R1
open Finset OMA.R_Erdos44_erdos_44_R1

/-- Uniform integer inequalities for arbitrarily large Sidon extensions. -/
def H2 : Prop := ∀ (A : Finset ℕ) (t : ℕ), 0 ∉ A → 3 ≤ A.card →
  (∀ a ∈ A, a < t) → IsSidon ((insert t A : Finset ℕ) : Set ℕ) →
  (∀ δ : ℝ, 0 < δ → ∀ L : ℕ, ∃ M ≥ L, ∃ S : Finset ℕ,
    S ⊆ Icc 1 M ∧ A ⊆ S ∧ IsSidon (S : Set ℕ) ∧ (1 - δ) * Real.sqrt M ≤ S.card) →
  ∀ m : ℕ, 1 ≤ m → ∀ L : ℕ, ∃ M ≥ L, ∃ S : Finset ℕ,
    S ⊆ Icc 1 M ∧ A ⊆ S ∧ IsSidon (S : Set ℕ) ∧
    (m - 1)^2 * M ≤ (m * S.card)^2 ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, t + a ≠ b + c

/-- Convert a family of squared bounds to an arbitrary real loss parameter. -/
def H1 : Prop := ∀ P : ℕ → Finset ℕ → Prop,
  (∀ m : ℕ, 1 ≤ m → ∀ L : ℕ, ∃ M ≥ L, ∃ S : Finset ℕ,
    P M S ∧ (m - 1)^2 * M ≤ (m * S.card)^2) →
  ∀ δ : ℝ, 0 < δ → ∀ L : ℕ, ∃ M ≥ L, ∃ S : Finset ℕ,
    P M S ∧ (1 - δ) * Real.sqrt M ≤ S.card

theorem main : H1 → H2 → OMA.R_Erdos44_erdos_44_R1.H2 := by
  intro h₁ h₂ A t hz hc hlt hi hEmb δ hδ L
  let P := fun M (S : Finset ℕ) => S ⊆ Icc 1 M ∧ A ⊆ S ∧ IsSidon (S : Set ℕ) ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, t + a ≠ b + c
  have hP : ∀ m : ℕ, 1 ≤ m → ∀ L : ℕ, ∃ M ≥ L, ∃ S : Finset ℕ,
      P M S ∧ (m - 1)^2 * M ≤ (m * S.card)^2 := by
    intro m hm L
    obtain ⟨M, hM, S, hS, hAS, hSid, hp, ht⟩ := h₂ A t hz hc hlt hi hEmb m hm L
    exact ⟨M, hM, S, ⟨hS, hAS, hSid, ht⟩, hp⟩
  obtain ⟨M, hM, S, ⟨hS, hAS, hSid, ht⟩, hp⟩ := h₁ P hP δ hδ L
  exact ⟨M, hM, S, hS, hAS, hSid, hp, ht⟩

end OMA.R_Erdos44_erdos_44_R1_H2_R1
