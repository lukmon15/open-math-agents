import OMAReductions.R_Erdos1184_erdos_1184_R1

open Filter
namespace OMA.R_Erdos1184_erdos_1184_R1_H2_R1

/- Estimate the moving Dickman profile uniformly on each polynomial range. -/
def H2 : Prop :=
  ∀ ρ : ℝ → ℝ, Erdos1184.IsDickman ρ → ∀ M b : ℕ, 0 < b →
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k < n → n ≤ k ^ M →
    |(Erdos1184.f n k : ℝ) / k - (1 - ρ (Real.log (n : ℝ) / Real.log (k : ℝ)))| ≤ 1 / (b : ℝ)

/- Uniform comparison with a continuous moving profile gives the local fixed-center estimate. -/
def H1 : Prop := ∀ (F : ℕ → ℕ → ℝ) (G : ℝ → ℝ),
  (∀ α : ℝ, 1 < α → ContinuousAt G α) →
  (∀ M b : ℕ, 0 < b → ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k < n → n ≤ k ^ M →
    |F n k - G (Real.log (n : ℝ) / Real.log (k : ℝ))| ≤ 1 / (b : ℝ)) →
  ∀ α : ℝ, 1 < α → ∀ m : ℕ, 1 ≤ m →
    ∃ d K : ℕ, 1 ≤ d ∧ ∀ k : ℕ, K ≤ k → ∀ n : ℕ,
      |Real.log (n : ℝ) / Real.log (k : ℝ) - α| < 1 / (d : ℝ) →
      |F n k - G α| ≤ 1 / (m : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos1184_erdos_1184_R1.H2 := by
  intro h₁ h₂ ρ hρ
  exact h₁ (fun n k => (Erdos1184.f n k : ℝ) / k) (fun x => 1 - ρ x)
    (fun α hα => continuousAt_const.sub (hρ.1.continuousAt (Ici_mem_nhds (by linarith)))) (h₂ ρ hρ)

end OMA.R_Erdos1184_erdos_1184_R1_H2_R1
