import OMAReductions.R_Erdos951_erdos_951_R1

namespace OMA.R_Erdos951_erdos_951_R1_H2_R1

open Filter
open scoped Nat.Prime

/-- At integer thresholds, match eligible Beurling indices to distinct ordinary primes. -/
def H2 : Prop := ∀ a : ℕ → ℝ, IsBeurlingPrimes a →
    ∀ᶠ N : ℕ in atTop, ∃ f : ℕ → ℕ,
      (∀ i : ℕ, a i < (N : ℝ) + 1 → f i ∈ Nat.primesLE N) ∧
      Set.InjOn f {i : ℕ | a i < (N : ℝ) + 1}

/-- An integer prime matching bounds the counting function also at real cutoffs. -/
def H1 : Prop :=
  (∀ a : ℕ → ℝ, IsBeurlingPrimes a →
    ∀ᶠ N : ℕ in atTop, ∃ f : ℕ → ℕ,
      (∀ i : ℕ, a i < (N : ℝ) + 1 → f i ∈ Nat.primesLE N) ∧
      Set.InjOn f {i : ℕ | a i < (N : ℝ) + 1}) →
  ∀ a : ℕ → ℝ, IsBeurlingPrimes a →
    ∀ᶠ x : ℝ in atTop, {i : ℕ | a i ≤ x}.ncard ≤ π ⌊x⌋₊

theorem main : H1 → H2 → OMA.R_Erdos951_erdos_951_R1.H2 := fun h1 h2 => h1 h2

end OMA.R_Erdos951_erdos_951_R1_H2_R1
