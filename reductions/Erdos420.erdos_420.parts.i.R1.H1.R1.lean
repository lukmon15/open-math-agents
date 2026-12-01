import OMAReductions.R_Erdos420_erdos_420_parts_i_R1

namespace OMA.R_Erdos420_erdos_420_parts_i_R1_H1_R1

open Filter

/-- In a short integer interval, a divisor below the square root leaves a prime cofactor. -/
def H2 : Prop := ∃ A : ℕ, ∀ᶠ x : ℕ in atTop, ∃ j s : ℕ,
    0 < j ∧ j ≤ (Nat.log 3 x)^A ∧ 0 < s ∧ s ≤ (Nat.log 3 x)^A ∧
    s ∣ x+j ∧ s^2 < x+j ∧ ((x+j)/s).Prime

/-- Such cofactor certificates can be converted to products with real-log width bounds. -/
def H1 : Prop := (∃ A : ℕ, ∀ᶠ x : ℕ in atTop, ∃ j s : ℕ,
    0 < j ∧ j ≤ (Nat.log 3 x)^A ∧ 0 < s ∧ s ≤ (Nat.log 3 x)^A ∧
    s ∣ x+j ∧ s^2 < x+j ∧ ((x+j)/s).Prime) →
  ∃ A : ℕ, ∀ᶠ x : ℕ in atTop, ∃ p s : ℕ,
    p.Prime ∧ 0 < s ∧ s < p ∧ s ≤ ⌊Real.log x ^ A⌋₊ ∧
    x < s * p ∧ s * p ≤ x + ⌊Real.log x ^ A⌋₊

theorem main : H1 → H2 → OMA.R_Erdos420_erdos_420_parts_i_R1.H1 := fun h1 h2 => h1 h2

end OMA.R_Erdos420_erdos_420_parts_i_R1_H1_R1
