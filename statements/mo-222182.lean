import Mathlib

/-!
# How big can a set of integers be if all pairs have bounded gcd?

Source: https://mathoverflow.net/questions/222182
Credit: @amp2600

The question asks for the maximum size when `M` exceeds `√N`, in particular
whether a linear-size family is possible in the sublinear `M` regimes it lists.
The first conjunct gives the exact maximum for every positive `M`. The second
gives vanishing relative size whenever `M(N)/N` tends to zero, covering the
power-logarithmic regimes and both examples in the question.

The candidate uses Fedja's largest-proper-divisor characterization in the
comments on https://mathoverflow.net/a/221487. For `n > 1` that divisor is
`n / n.minFac`. For `n = 1` the test includes `1` since `M` is positive.
The two citations distinguish the earlier extremizer discussion from the
large-`M` question and its density conclusion.
-/

namespace OMA.S_mo_222182

open Filter
open scoped Topology

def Admissible (M N : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 1 N ∧ (↑A : Set ℕ).Pairwise (fun a b => a.gcd b ≤ M)

def candidate (M N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => n / n.minFac ≤ M)

def extremal (M N : ℕ) : ℕ := (candidate M N).card

theorem main :
    (∀ M N : ℕ, 0 < M →
      IsGreatest {k : ℕ | ∃ A : Finset ℕ, Admissible M N A ∧ A.card = k} (extremal M N)) ∧
    (∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 0) →
      Tendsto (fun N : ℕ => (extremal (M N) N : ℝ) / N) atTop (𝓝 0)) := by
  sorry

end OMA.S_mo_222182
