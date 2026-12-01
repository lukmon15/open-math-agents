import OMAReductions.R_Erdos587_erdos_587_variants_nguyen_vu_R1

namespace OMA.R_Erdos587_erdos_587_variants_nguyen_vu_R1_H1_R1

open scoped BigOperators

/-- An integer third-moment bound for sets with the stated obstructions. -/
def H2 : Prop := ∃ D C : ℕ, 0 < D ∧ 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
    ∀ p : ℕ, 0 < p → ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 (N / p) →
      (∀ d : ℕ, 2 ≤ d → B.card ≤ 2 * (N.log2 + 1) * (B.filter (fun b => ¬ d ∣ b)).card) →
      (∀ a k d : ℕ, 0 < k → 0 < d → 16 * N ≤ k * k * k →
        ¬ (Finset.Icc a (a + 2 * k)).image (fun b => d * b) ⊆ B) →
      (∀ S ⊆ B, S.Nonempty → ∀ z : ℕ, (∑ b ∈ S, b) ≠ p * (z * z)) →
      B.card^3 ≤ C^3 * N * (Nat.log 3 N)^(3*D)

/-- A third-moment estimate bounds cardinality by a cubic root times a logarithmic factor. -/
def H1 : Prop := (∃ D C : ℕ, 0 < D ∧ 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
    ∀ p : ℕ, 0 < p → ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 (N / p) →
      (∀ d : ℕ, 2 ≤ d → B.card ≤ 2 * (N.log2 + 1) * (B.filter (fun b => ¬ d ∣ b)).card) →
      (∀ a k d : ℕ, 0 < k → 0 < d → 16 * N ≤ k * k * k →
        ¬ (Finset.Icc a (a + 2 * k)).image (fun b => d * b) ⊆ B) →
      (∀ S ⊆ B, S.Nonempty → ∀ z : ℕ, (∑ b ∈ S, b) ≠ p * (z * z)) →
      B.card^3 ≤ C^3 * N * (Nat.log 3 N)^(3*D)) →
  ∃ᵉ (D > 0) (C > 0), ∀ᶠ N : ℕ in Filter.atTop,
    ∀ p : ℕ, 0 < p → ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 (N / p) →
      (∀ d : ℕ, 2 ≤ d → B.card ≤ 2 * (N.log2 + 1) * (B.filter (fun b => ¬ d ∣ b)).card) →
      (∀ a k d : ℕ, 0 < k → 0 < d → 16 * N ≤ k * k * k →
        ¬ (Finset.Icc a (a + 2 * k)).image (fun b => d * b) ⊆ B) →
      (∀ S ⊆ B, S.Nonempty → ∀ z : ℕ, (∑ b ∈ S, b) ≠ p * (z * z)) →
      (B.card : ℝ) ≤ C * Real.nthRoot 3 N * (N : ℝ).log ^ D

theorem main : H1 → H2 → OMA.R_Erdos587_erdos_587_variants_nguyen_vu_R1.H1 := fun h1 h2 => h1 h2

end OMA.R_Erdos587_erdos_587_variants_nguyen_vu_R1_H1_R1
