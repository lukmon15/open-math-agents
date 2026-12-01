import OMAReductions.R_Erdos52_erdos_52_R1

open Finset
open scoped Pointwise

namespace OMA.R_Erdos52_erdos_52_R1_H2_R1

/-- Integer moment inequalities for the regularized high-energy sets. -/
def H2 : Prop := ∀ m : ℕ, 1 ≤ m → ∃ A : ℕ, 0 < A ∧ ∀ (S : Finset ℤ) (M : ℕ),
  (S + S).card ≤ M → (S * S).card ≤ M →
  S.card ^ (2 * m + 1) < (min (addEnergy S S) (mulEnergy S S)) ^ m →
  (∀ x ∈ S, S.card ≤ 8 * (S.filter (fun y =>
    S.card ^ 2 ≤ 8 * M * ((S ×ˢ S).filter (fun p => p.1 + p.2 = x + y)).card ∧
    S.card ^ 2 ≤ 8 * M * ((S ×ˢ S).filter (fun p => p.1 * p.2 = x * y)).card)).card) →
  S.card ^ (2 * m - 1) ≤ (A * M) ^ m

/-- Sample reciprocal exponents in the energy and growth estimates simultaneously. -/
def H1 : Prop := ∀ (E : Finset ℤ → ℕ) (P : Finset ℤ → ℕ → Prop),
  (∀ m : ℕ, 1 ≤ m → ∃ A : ℕ, 0 < A ∧ ∀ (S : Finset ℤ) (M : ℕ),
    P S M → S.card ^ (2 * m + 1) < (E S) ^ m → S.card ^ (2 * m - 1) ≤ (A * M) ^ m) →
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset ℤ) (M : ℕ),
    P S M → (S.card : ℝ) ^ (2 + ε) < (E S : ℝ) → C * (S.card : ℝ) ^ (2 - ε) ≤ M

theorem main : H1 → H2 → OMA.R_Erdos52_erdos_52_R1.H2 := by
  intro h₁ h₂
  let E := fun S : Finset ℤ => min (addEnergy S S) (mulEnergy S S)
  let P := fun (S : Finset ℤ) (M : ℕ) => (S + S).card ≤ M ∧ (S * S).card ≤ M ∧
    (∀ x ∈ S, S.card ≤ 8 * (S.filter (fun y =>
      S.card ^ 2 ≤ 8 * M * ((S ×ˢ S).filter (fun p => p.1 + p.2 = x + y)).card ∧
      S.card ^ 2 ≤ 8 * M * ((S ×ˢ S).filter (fun p => p.1 * p.2 = x * y)).card)).card)
  have h := h₁ E P (fun m hm => by
    obtain ⟨A, hA, h⟩ := h₂ m hm
    exact ⟨A, hA, fun S M hp he => h S M hp.1 hp.2.1 he hp.2.2⟩)
  intro ε hε hε₁
  obtain ⟨C, hC, h⟩ := h ε hε hε₁
  exact ⟨C, hC, fun S M ha hm he hr => h S M ⟨ha, hm, hr⟩ (by exact_mod_cast he)⟩

end OMA.R_Erdos52_erdos_52_R1_H2_R1
