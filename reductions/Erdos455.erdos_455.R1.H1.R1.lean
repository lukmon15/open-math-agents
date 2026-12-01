import OMAReductions.R_Erdos455_erdos_455_R1

open Filter
namespace OMA.R_Erdos455_erdos_455_R1_H1_R1

/- A bound on each dyadic block of gap values, with no prefix count in the premise. -/
def H2 : Prop :=
  ∀ q : ℕ → ℕ, StrictMono q →
    (∀ n, (q n).Prime ∧ q (n + 2) - q (n + 1) ≥ q (n + 1) - q n) →
    ∀ m : ℕ, 0 < m → ∀ᶠ k : ℕ in atTop,
      m * {v : ℕ | v ∈ Set.Ico (2^k) (2^(k+1)) ∧ ¬ 3 ∣ v ∧ ∃ n, q (n + 1) - q n = v}.ncard ≤ 2^k

/- Summing geometric blocks transfers local decay to prefix density, for any set. -/
def H1 : Prop := ∀ S : Set ℕ,
  (∀ m : ℕ, 0 < m → ∀ᶠ k : ℕ in atTop,
    m * {v : ℕ | v ∈ Set.Ico (2^k) (2^(k+1)) ∧ v ∈ S}.ncard ≤ 2^k) →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ D : ℕ in atTop,
    ({v : ℕ | v ≤ D ∧ v ∈ S}.ncard : ℝ) ≤ ε * D

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos455_erdos_455_R1.H1 := by
  intro h₁ h₂ q hq h ε hε
  exact h₁ {v | ¬ 3 ∣ v ∧ ∃ n, q (n + 1) - q n = v} (h₂ q hq h) ε hε

end OMA.R_Erdos455_erdos_455_R1_H1_R1
