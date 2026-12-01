import OMAReductions.R_opg_saturation_in_the_hypercube_R1
import Mathlib

/-! A bounded one-step defect in doubling is sufficient for convergence. -/

open Filter OMA.S_opg_saturation_in_the_hypercube
open scoped Topology

namespace OMA.R_opg_saturation_in_the_hypercube_R1_H2_R1

/-- Normalized counts converge when a uniform additive defect is allowed in each doubling. -/
def H1 : Prop := ∀ (s : ℕ → ℕ) (C : ℕ), (∀ n, s (n+1) ≤ 2 * s n + C) →
  ∃ L : ℝ, Tendsto (fun n : ℕ => (s n : ℝ) / 2 ^ n) atTop (𝓝 L)

/-- The combinatorial problem becomes an integer edge-count recurrence. -/
def H2 : Prop :=
  sat (hypercube 2) (hypercube 2) = 3 → sat (hypercube 3) (hypercube 2) = 8 →
  ∃ C : ℕ, ∀ d : ℕ, sat (hypercube (d+1)) (hypercube 2) ≤ 2 * sat (hypercube d) (hypercube 2) + C

theorem main : H1 → H2 → OMA.R_opg_saturation_in_the_hypercube_R1.H2 := by
  intro hlim hs h2 h3
  obtain ⟨C,hC⟩ := hs h2 h3
  exact hlim (fun d => sat (hypercube d) (hypercube 2)) C hC

end OMA.R_opg_saturation_in_the_hypercube_R1_H2_R1
