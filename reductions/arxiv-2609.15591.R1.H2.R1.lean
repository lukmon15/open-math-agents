import OMAReductions.R_arxiv_2609_15591_R1

namespace OMA.R_arxiv_2609_15591_R1_H2_R1

open OMA.S_arxiv_2609_15591

/-- A spectral upper bound for the signed two-step walk operator. -/
def H2 : Prop := ∀ (d : ℕ), 3 ≤ d → ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], IsRamanujan G d → ¬ G.Colorable 2 →
    ∃ σ : V → V → ℝ, IsSigning G σ ∧ ∀ ν : ℝ, Module.End.HasEigenvalue ((Matrix.toLin' (signedAdj G σ))^2) ν →
      ν ≤ 4 * ((d : ℝ) - 1)

/-- Squaring transports eigenvalues and gives a symmetric bound for the one-step spectrum. -/
def H1 : Prop := (∀ (d : ℕ), 3 ≤ d → ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], IsRamanujan G d → ¬ G.Colorable 2 →
    ∃ σ : V → V → ℝ, IsSigning G σ ∧ ∀ ν : ℝ, Module.End.HasEigenvalue ((Matrix.toLin' (signedAdj G σ))^2) ν →
      ν ≤ 4 * ((d : ℝ) - 1)) →
  ∀ (d : ℕ), 3 ≤ d → ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], IsRamanujan G d → ¬ G.Colorable 2 →
    ∃ σ : V → V → ℝ, IsSigning G σ ∧ ∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (signedAdj G σ)) μ →
      |μ| ≤ 2 * Real.sqrt ((d : ℝ) - 1)

theorem main : H1 → H2 → OMA.R_arxiv_2609_15591_R1.H2 := fun h1 h2 => h1 h2

end OMA.R_arxiv_2609_15591_R1_H2_R1
