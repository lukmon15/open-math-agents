import OMAReductions.R_Erdos604_erdos_604_variants_sqrt_log_R1
import Mathlib.Analysis.Complex.ExponentialBounds

open Filter
open scoped EuclideanGeometry Finset
namespace OMA.R_Erdos604_erdos_604_variants_sqrt_log_R1_H2_R1

/- Count the pinned distance images directly, using an integer multiplicity cutoff. -/
open Classical in
def H2 : Prop := ∃ A : ℕ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ B : Finset ℝ², B.card = n →
  (∀ b ∈ B, ∀ i : Fin 2, IsIntegral ℤ (b i)) →
  (∀ x ∈ B, 2 * ((B.erase x).filter (fun y =>
    2 * ((B.erase x).filter (fun z => dist z x = dist y x)).card ^ 2 ≤ Nat.log 2 n)).card ≤ n) →
  n ^ 4 ≤ A * (Nat.log 2 n + 1) * (∑ x ∈ B, ((B.erase x).image (fun y => dist y x)).card)^2

/- All the non-combinatorial parts of the pinned-distance estimate. -/
open Classical in
def H1 : Prop := ∀ (P : ℕ → Finset ℝ² → Prop),
  (∃ A : ℕ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ B : Finset ℝ², P n B →
  (∀ x ∈ B, 2 * ((B.erase x).filter (fun y =>
    2 * ((B.erase x).filter (fun z => dist z x = dist y x)).card ^ 2 ≤ Nat.log 2 n)).card ≤ n) →
  n ^ 4 ≤ A * (Nat.log 2 n + 1) * (∑ x ∈ B, ((B.erase x).image (fun y => dist y x)).card)^2) →
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ B : Finset ℝ², P n B →
    (∀ x ∈ B, 2 * ((B.erase x).filter (fun y =>
      (((B.erase x).filter (fun z => dist z x = dist y x)).card : ℝ) ≤
        (n : ℝ).log.sqrt)).card ≤ n) →
    C * (n : ℝ) ^ 2 / (n : ℝ).log.sqrt ≤
      ∑ x ∈ B, ∑ y ∈ B.erase x,
        (((B.erase x).filter (fun z => dist z x = dist y x)).card : ℝ)⁻¹

theorem main : H1 → H2 → OMA.R_Erdos604_erdos_604_variants_sqrt_log_R1.H2 := by
  intro h₁ h₂
  let P := fun n (B : Finset ℝ²) => B.card = n ∧ (∀ b ∈ B, ∀ i : Fin 2, IsIntegral ℤ (b i))
  obtain ⟨A, hA, h⟩ := h₂
  have h' := h₁ P ⟨A, hA, h.mono (fun n hn B hP => hn B hP.1 hP.2)⟩
  obtain ⟨C, hC, h⟩ := h'
  exact ⟨C, hC, h.mono (fun n hn B hc hi => hn B ⟨hc, hi⟩)⟩

end OMA.R_Erdos604_erdos_604_variants_sqrt_log_R1_H2_R1
