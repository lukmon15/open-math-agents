import OMAReductions.R_Erdos159_erdos_159_R1

namespace OMA.R_Erdos159_erdos_159_R1_H1_R1

open SimpleGraph
open scoped Classical

/-- An integer-moment bound with one whole power of savings. -/
def H2 : Prop :=
  ∃ k A : ℕ, 1 ≤ k ∧ 1 ≤ A ∧
    ∀ (n m : ℕ) (G : SimpleGraph (Fin m)) (S : Finset (Fin m)), 1 ≤ n →
      ¬ (cycleGraph 4).IsContained G → ¬ (completeGraph (Fin n)).IsContained Gᶜ →
      (∀ x ∈ S, S.card ≤ 16*n*((S.filter (G.Adj x)).card+1) ∧
        (S.filter (G.Adj x)).card ≤ 2*(n-1)) →
      (∀ B ⊆ S, ¬ G.IsNClique 3 B) →
      S.card ^ k ≤ A ^ k * n ^ (2*k-1)

/-- Taking the k-th root of the moment bound gives a uniform real power saving. -/
def H1 : Prop :=
  (∃ k A : ℕ, 1 ≤ k ∧ 1 ≤ A ∧
    ∀ (n m : ℕ) (G : SimpleGraph (Fin m)) (S : Finset (Fin m)), 1 ≤ n →
      ¬ (cycleGraph 4).IsContained G → ¬ (completeGraph (Fin n)).IsContained Gᶜ →
      (∀ x ∈ S, S.card ≤ 16*n*((S.filter (G.Adj x)).card+1) ∧
        (S.filter (G.Adj x)).card ≤ 2*(n-1)) →
      (∀ B ⊆ S, ¬ G.IsNClique 3 B) →
      S.card ^ k ≤ A ^ k * n ^ (2*k-1)) →
  ∃ ε A : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 1 ≤ A ∧
    ∀ (n m : ℕ) (G : SimpleGraph (Fin m)) (S : Finset (Fin m)), 1 ≤ n →
      ¬ (cycleGraph 4).IsContained G → ¬ (completeGraph (Fin n)).IsContained Gᶜ →
      (∀ x ∈ S, S.card ≤ 16*n*((S.filter (G.Adj x)).card+1) ∧
        (S.filter (G.Adj x)).card ≤ 2*(n-1)) →
      (∀ B ⊆ S, ¬ G.IsNClique 3 B) →
      (S.card : ℝ) ≤ A*(n:ℝ)^(2-ε)

theorem main : H1 → H2 → OMA.R_Erdos159_erdos_159_R1.H1 := fun h1 h2 => h1 h2

end OMA.R_Erdos159_erdos_159_R1_H1_R1
