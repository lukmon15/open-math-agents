import OMAReductions.R_Erdos852_erdos_852_parts_ii_R1

namespace OMA.R_Erdos852_erdos_852_parts_ii_R1_H1_R1

open Erdos852 Filter

/-- The dyadic run bound, converted to the real-variable log-over-log-log bound. -/
def H1 : Prop :=
  (∃ C K : ℕ, 0 < C ∧ ∀ k : ℕ, K ≤ k → ∀ n : ℕ, n < 2 ^ k →
    ∀ H : ℕ, DistinctGapRun n H → H * Nat.log 2 k ≤ C * k) →
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, (n : ℝ) < x →
      ∀ H : ℕ, DistinctGapRun n H → (H : ℝ) ≤ C * Real.log x / Real.log (Real.log x))

/-- At each sufficiently large dyadic scale, control run lengths using its binary log. -/
def H2 : Prop :=
   ∃ C K : ℕ, 0 < C ∧ ∀ k : ℕ, K ≤ k → ∀ n : ℕ, n < 2 ^ k →
     ∀ H : ℕ, DistinctGapRun n H → H * Nat.log 2 k ≤ C * k

theorem main : H1 → H2 → OMA.R_Erdos852_erdos_852_parts_ii_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos852_erdos_852_parts_ii_R1_H1_R1
