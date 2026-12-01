import Mathlib

/-!
# Directed diameter of certain permutation groups

Source: https://mathoverflow.net/questions/320016
Credit: @ijohanne

Dmytro Taranovsky asks for an order n log n bound on the directed diameter
under five hypotheses on a family of permutations. The diameter constant may
depend on the uniform bounds in those hypotheses.
-/

namespace OMA.S_mo_320016

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

/-- Distinct neighbors reachable by one forward or backward generator move.
Loops are excluded and coincident neighbors are counted once. -/
def neighbors {n k : ℕ} (P : Fin k → Perm n) (u : Fin n) : Set (Fin n) :=
  {v | v ≠ u ∧ ∃ i, P i u = v ∨ P i v = u}

/-- The support lower bound for each of the four permutations. -/
def largeSupport {n : ℕ} (c : ℝ) (p : Perm n) : Prop :=
  c * (n : ℝ) / Real.log n ≤ (p.support.card : ℝ)

theorem main :
    ∀ (K B E : ℕ) (c : ℝ), 0 < c →
      ∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, ∀ (n k : ℕ), N ≤ n → k ≤ K →
        ∀ P : Fin k → Perm n,
          (∀ u v : Fin n, ∃ g ∈ Subgroup.closure (Set.range P), g u = v) →
          (∀ i, (P i).cycleFactorsFinset.card ≤ B) →
          {u : Fin n | (neighbors P u).ncard ≠ 2}.ncard ≤ E →
          (∃ i j, largeSupport c (P i) ∧ largeSupport c (P j) ∧
            largeSupport c (P i * P j) ∧ largeSupport c ((P i)⁻¹ * P j)) →
          ∀ g ∈ Subgroup.closure (Set.range P), ∃ word : List (Fin k),
            (word.map P).prod = g ∧ (word.length : ℝ) ≤ D * n * Real.log n := by
  sorry

end OMA.S_mo_320016
