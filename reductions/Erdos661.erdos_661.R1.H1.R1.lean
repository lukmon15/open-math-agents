import OMAReductions.R_Erdos661_erdos_661_R1
import Mathlib

/-! A natural-number budget for the number of forbidden squared distances. -/

open Filter

namespace OMA.R_Erdos661_erdos_661_R1_H1_R1

/-- Dyadic logarithms and squaring give a discrete sufficient bound, uniformly at each precision. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 0 < k ∧ ∀ n d : ℕ, 2 ≤ n →
    (k * d) ^ 2 * (Nat.log 2 n + 1) ≤ n ^ 2 →
    (d : ℝ) ≤ ε * ((n : ℝ) / (Real.log n).sqrt)

/-- The Gram-matrix obstruction with a discrete, decidable cardinality budget. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∀ᶠ n : ℕ in atTop,
    let I := Fin (2 * n)
    ∃ (G : Matrix (I ⊕ I) (I ⊕ I) ℝ) (D : Finset ℝ),
      G.PosSemidef ∧ G.rank ≤ 2 ∧
      (k * D.card) ^ 2 * (Nat.log 2 n + 1) ≤ n ^ 2 ∧
      let q (i j : I ⊕ I) := G i i + G j j - 2 * G i j
      (∀ i j, i ≠ j → 0 < q i j) ∧
      ∀ M : Finset (I × I), Set.InjOn Prod.fst (M : Set (I × I)) →
        Set.InjOn Prod.snd (M : Set (I × I)) →
        (∀ e ∈ M, q (.inl e.1) (.inr e.2) ∉ D) → M.card ≤ n

theorem main : H1 → H2 → OMA.R_Erdos661_erdos_661_R1.H1 := by
  intro hd h ε hε
  obtain ⟨k, hk, hb⟩ := hd ε hε
  filter_upwards [h k hk, eventually_ge_atTop (2 : ℕ)] with n hn hn₂
  obtain ⟨G, D, hp, hr, hD, hM⟩ := hn
  exact ⟨G, D, hp, hr, hb n D.card hn₂ hD, hM⟩

end OMA.R_Erdos661_erdos_661_R1_H1_R1
