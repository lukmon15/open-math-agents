import OMAReductions.R_Erdos52_erdos_52_R2

namespace OMA.R_Erdos52_erdos_52_R2_H2_R1

open scoped Pointwise

/-- Simultaneous integer moment thresholds for the inverse progression assertion. -/
def H2 : Prop := ∀ k : ℕ, 3 ≤ k → ∃ K M : ℕ, 1 ≤ M ∧ ∀ A : Finset ℤ, 2 ≤ A.card →
    (M * max (A + A).card (A * A).card) ^ k < A.card ^ (2*k-2) →
    ∃ (I : Finset ℤ) (a d : ℤ), d ≠ 0 ∧
      (∀ i ∈ I, 0 ≤ i ∧ i ≤ (A.card ^ K : ℕ) ∧ a + d * i ∈ A ∧ a + d * i ≠ 0) ∧
      A.card ^ (2*k-1) ≤ (I.card ^ 2) ^ k

/-- Arbitrary positive epsilon is recovered by choosing a sufficiently high integer moment. -/
def H1 : Prop := (∀ k : ℕ, 3 ≤ k → ∃ K M : ℕ, 1 ≤ M ∧ ∀ A : Finset ℤ, 2 ≤ A.card →
    (M * max (A + A).card (A * A).card) ^ k < A.card ^ (2*k-2) →
    ∃ (I : Finset ℤ) (a d : ℤ), d ≠ 0 ∧
      (∀ i ∈ I, 0 ≤ i ∧ i ≤ (A.card ^ K : ℕ) ∧ a + d * i ∈ A ∧ a + d * i ≠ 0) ∧
      A.card ^ (2*k-1) ≤ (I.card ^ 2) ^ k) →
  ∀ ε : ℝ, 0 < ε → ε < 1 →
  ∃ K : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℤ, 2 ≤ A.card →
    (max (A + A).card (A * A).card : ℝ) < c * (A.card : ℝ) ^ (2 - ε) →
    ∃ (I : Finset ℤ) (a d : ℤ), d ≠ 0 ∧
      (∀ i ∈ I, 0 ≤ i ∧ i ≤ (A.card ^ K : ℕ) ∧ a + d * i ∈ A ∧ a + d * i ≠ 0) ∧
      (A.card : ℝ) ^ (2 - ε / 2) ≤ (I.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos52_erdos_52_R2.H2 := fun h1 h2 => h1 h2

end OMA.R_Erdos52_erdos_52_R2_H2_R1
