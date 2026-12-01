import OMAReductions.R_Erdos80_erdos_80_parts_ii_R1

namespace OMA.R_Erdos80_erdos_80_parts_ii_R1_H2_R1

open Erdos80 Filter SimpleGraph Asymptotics

/-- Bound graph order exponentially in book size for the feasible graph family. -/
def H2 : Prop := ∀ c : ℝ, 0 < c → c ≤ 1 / 4 → ∃ M : ℕ, 0 < M ∧ ∀ᶠ n : ℕ in atTop,
    (∃ G : SimpleGraph (Fin n), ∃ _ : DecidableRel G.Adj, Admissible c G) ∧
    (∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], Admissible c G →
      n < 2 ^ (M * bookNumber G))

/-- The minimum book size obeys a logarithmic lower bound. -/
def H1 : Prop := (∀ c : ℝ, 0 < c → c ≤ 1 / 4 → ∃ M : ℕ, 0 < M ∧ ∀ᶠ n : ℕ in atTop,
    (∃ G : SimpleGraph (Fin n), ∃ _ : DecidableRel G.Adj, Admissible c G) ∧
    (∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], Admissible c G →
      n < 2 ^ (M * bookNumber G))) →
  ∀ c : ℝ, 0 < c → c ≤ 1 / 4 →
    (fun n : ℕ ↦ Real.log n) =O[atTop] (fun n : ℕ ↦ (f c n : ℝ))

theorem main : H1 → H2 → OMA.R_Erdos80_erdos_80_parts_ii_R1.H2 := fun h1 h2 => h1 h2

end OMA.R_Erdos80_erdos_80_parts_ii_R1_H2_R1
