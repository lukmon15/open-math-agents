import OMAReductions.R_mse_997604_R1
import Mathlib

/-! The lower bound need only be verified immediately before primes. -/

open Finset

namespace OMA.R_mse_997604_R1_H1_R1

/-- The explicit comparison term is monotone above two. -/
def H1 : Prop := ∀ a b : ℝ, 2 ≤ a → a ≤ b →
  a / 4 - a / (160 * Real.log a) ≤ b / 4 - b / (160 * Real.log b)

/-- One check per prime gap, at the final integer before the next prime. -/
def H2 : Prop := ∀ q : ℕ, Nat.Prime q → 8000000000 ≤ q - 1 →
  ((q - 1 : ℕ) : ℝ)/4 - (q - 1 : ℕ)/(160*Real.log (q - 1 : ℕ)) ≤
    ∑ p ∈ (Icc 1 (q - 1)).filter (fun p : ℕ => p.Prime ∧ p%5=2), Real.log p

theorem main : H1 → H2 → OMA.R_mse_997604_R1.H1 := by
  intro hm h x hx
  have hex : ∃ q : ℕ, x + 1 ≤ q ∧ Nat.Prime q := Nat.exists_infinite_primes (x+1)
  let q := Nat.find hex
  have hq : x + 1 ≤ q ∧ Nat.Prime q := Nat.find_spec hex
  have hpred : x ≤ q - 1 := by omega
  have hf : (Icc 1 (q - 1)).filter (fun p : ℕ => p.Prime ∧ p%5=2) =
      (Icc 1 x).filter (fun p : ℕ => p.Prime ∧ p%5=2) := by
    ext p
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨h1,h2⟩, hp, h5⟩
      refine ⟨⟨h1, ?_⟩, hp, h5⟩
      by_contra! hxp
      have h : q ≤ p := Nat.find_min' hex ⟨by omega, hp⟩
      omega
    · exact fun ⟨⟨h1,h2⟩, hp,h5⟩ => ⟨⟨h1,h2.trans hpred⟩, hp,h5⟩
  have h2 : (2 : ℝ) ≤ x := by exact_mod_cast (show 2 ≤ x by omega)
  have hxy : (x : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by exact_mod_cast hpred
  specialize h q hq.2 (hx.trans hpred)
  rw [hf] at h
  exact (hm _ _ h2 hxy).trans h

end OMA.R_mse_997604_R1_H1_R1
