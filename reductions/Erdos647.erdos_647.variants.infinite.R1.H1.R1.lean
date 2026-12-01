import OMAReductions.R_Erdos647_erdos_647_variants_infinite_R1

namespace OMA.R_Erdos647_erdos_647_variants_infinite_R1_H1_R1

open scoped BigOperators

/-- Control the small prime exponents individually and the large prime exponents in aggregate. -/
def H2 : Prop := ∀ K : ℕ, ∃ t : ℕ, K < t ∧
    (∀ j ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ), ((2520 / j) * t - 1).Prime) ∧
    ∀ j : ℕ, 0 < j → j < K → j ∉ ({1, 2, 3, 4, 6, 12} : Finset ℕ) → let m := 2520*t-j
      ∃ B : ℕ, (∏ p ∈ m.primeFactors.filter (· ≤ B), (m.factorization p + 1)) *
        2^(∑ p ∈ m.primeFactors.filter (B < ·), m.factorization p) ≤ j+2

/-- Multiplying the two contributions bounds the divisor count in the interval. -/
def H1 : Prop := (∀ K : ℕ, ∃ t : ℕ, K < t ∧
    (∀ j ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ), ((2520 / j) * t - 1).Prime) ∧
    ∀ j : ℕ, 0 < j → j < K → j ∉ ({1, 2, 3, 4, 6, 12} : Finset ℕ) → let m := 2520*t-j
      ∃ B : ℕ, (∏ p ∈ m.primeFactors.filter (· ≤ B), (m.factorization p + 1)) *
        2^(∑ p ∈ m.primeFactors.filter (B < ·), m.factorization p) ≤ j+2) →
  ∀ K : ℕ, ∃ t : ℕ, K < t ∧
    (∀ j ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ), ((2520 / j) * t - 1).Prime) ∧
    ∀ j : ℕ, 0 < j → j < K → j ∉ ({1, 2, 3, 4, 6, 12} : Finset ℕ) → (2520*t-j).divisors.card ≤ j+2

theorem main : H1 → H2 → OMA.R_Erdos647_erdos_647_variants_infinite_R1.H1 := fun h1 h2 => h1 h2

end OMA.R_Erdos647_erdos_647_variants_infinite_R1_H1_R1
