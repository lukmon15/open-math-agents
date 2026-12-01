import OMAReductions.R_Erdos679_erdos_679_parts_i_R1

namespace OMA.R_Erdos679_erdos_679_parts_i_R1_H2_R1

/-- A power comparison between the binary length of the position and the position itself. -/
def H2 : Prop := ∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, 3 ≤ K ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ∀ k : ℕ, K < k → k < n →
      (Nat.log 2 k + 1) ^ (m * (n - k).primeFactors.card) < k ^ (m + 1)

/-- Taking logarithms of the power comparison recovers the sharp logarithmic bound. -/
def H1 : Prop := (∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, 3 ≤ K ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ∀ k : ℕ, K < k → k < n →
      (Nat.log 2 k + 1) ^ (m * (n - k).primeFactors.card) < k ^ (m + 1)) →
  ∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, 3 ≤ K ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ∀ k : ℕ, K < k → k < n →
      ((n - k).primeFactors.card : ℝ) * Real.log (Real.log (k : ℝ)) <
        (1 + 1 / (m : ℝ)) * Real.log (k : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos679_erdos_679_parts_i_R1.H2 := fun h1 h2 => h1 h2

end OMA.R_Erdos679_erdos_679_parts_i_R1_H2_R1
