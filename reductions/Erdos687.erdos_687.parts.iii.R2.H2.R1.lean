import OMAReductions.R_Erdos687_erdos_687_parts_iii_R2
import Mathlib

open scoped Classical

namespace OMA.R_Erdos687_erdos_687_parts_iii_R2_H2_R1

/-- For any real power margin, one positive integral power clears that margin uniformly in the base and scale. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 0 < k ∧ ∀ x B : ℕ,
    (x : ℝ) ^ (1 + ε) ≤ (B : ℝ) → x ^ (k + 1) ≤ B ^ k

/-- Dyadic covering-to-sieving estimate with only natural exponents and no real parameter. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ J : ℕ, ∀ j ≥ J, ∀ x : ℕ,
    x ^ (k + 1) ≤ (2 ^ (12 * j)) ^ k → ∀ a : ℕ → ℕ,
    (∀ m ∈ Finset.Icc 1 (2 ^ (12 * j)), ∃ p ≤ x, p.Prime ∧ m ≡ a p [MOD p]) →
    let K : ℕ := 2 ^ (6 * j)
    let z : ℕ := 2 ^ (4 * j)
    ∃ b : ℕ, b + K ≤ 2 ^ (12 * j) ∧
      ((Finset.Icc 1 K).filter fun m ↦
        ¬ ∃ p ≤ z, p.Prime ∧ (b + m) ≡ a p [MOD p]).card ≤
      ((Finset.Ioc z (2 * z)).filter Nat.Prime).card

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_parts_iii_R2.H2 := by
  intro hpow hcore ε hε
  obtain ⟨k, hk, h⟩ := hpow ε hε
  obtain ⟨J, hJ⟩ := hcore k hk
  refine ⟨J, fun j hj x hx => hJ j hj x (h x (2 ^ (12 * j)) ?_)⟩
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hx

end OMA.R_Erdos687_erdos_687_parts_iii_R2_H2_R1
