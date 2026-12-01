import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H1_R2_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R2_H1_R1_H1_R1

open Filter

/-- Quasipolynomial multicolor van der Waerden bound. -/
def H1 : Prop :=
  ∀ k : ℕ, k.Prime → 3 ≤ k → ∃ D : ℕ, ∀ᶠ s : ℕ in atTop,
    ∀ N : ℕ, 2 ^ (s ^ D) ≤ N → ∀ f : ℕ → Fin (2 ^ s),
      ∃ i, ¬ ({x : ℕ | x ∈ Finset.Icc 1 N ∧ f x = i} : Set ℕ).IsAPOfLengthFree k

/-- Cover the interval by translates of a dense free set and color each
point by a translate covering it. The extra factor in the color budget
absorbs the logarithmic loss of the covering argument. -/
def H2 : Prop :=
  ∀ k C : ℕ, 3 ≤ k → ∀ᶠ t : ℕ in atTop,
    let N := 2 ^ (t ^ C)
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → N < A.card * 2 ^ t →
      (A : Set ℕ).IsAPOfLengthFree k → ∃ f : ℕ → Fin (2 ^ (2 * t)),
        ∀ i, ({x : ℕ | x ∈ Finset.Icc 1 N ∧ f x = i} : Set ℕ).IsAPOfLengthFree k

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R2_H1_R1.H1 := by
  intro colors cover k hk hk3
  obtain ⟨D, hD⟩ := colors k hk hk3
  obtain ⟨S, hS⟩ := eventually_atTop.1 hD
  refine ⟨2 * D, ?_⟩
  filter_upwards [eventually_ge_atTop S, eventually_ge_atTop 2, cover k (2 * D) hk3]
    with t ht ht2 hc
  intro A hA hd hf
  obtain ⟨f, hfree⟩ := hc A hA hd hf
  have hfit : (2 * t) ^ D ≤ t ^ (2 * D) := by
    rw [pow_mul, pow_two]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_right t ht2) D
  obtain ⟨i, hi⟩ := hS (2 * t) (by omega) _ (Nat.pow_le_pow_right (by decide) hfit) f
  exact hi (hfree i)

end OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R2_H1_R1_H1_R1
