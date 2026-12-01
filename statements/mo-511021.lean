import Mathlib

/-!
# The limit of the constants for iterated harmonic sums

Source: https://mathoverflow.net/questions/511021
Credit: @darylmartis

The question asks whether the constants obtained by subtracting the
corresponding iterated logarithm tend to one as the depth increases.
The existential quantifier below also expresses existence of the defining
limit at each positive depth. The value of `C 0` plays no role.

The fixed-depth iterated harmonic sums and their asymptotics appear in
J. Marshall Ash, Michael Ash, Rafael Ash, and Ángel Plaza, "Iterated
harmonic numbers", https://arxiv.org/abs/2303.02832, Theorems 1 and 2.
-/

namespace OMA.S_mo_511021

open Filter
open scoped Topology

/-- The triangular sequence in the question, indexed starting at zero. -/
noncomputable def M : ℕ → ℕ → ℝ
  | 0, n => (n : ℝ) + 1
  | r + 1, n => M r n * ∑ p ∈ Finset.range (n + 1), (M r p)⁻¹

noncomputable def partialSum (r N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, (M r n)⁻¹

noncomputable def iterLog : ℕ → ℝ → ℝ
  | 0, x => x
  | r + 1, x => Real.log (iterLog r x)

theorem main : ∃ C : ℕ → ℝ,
    (∀ r : ℕ, 0 < r → Tendsto (fun N : ℕ => partialSum r N - iterLog (r+1) N)
      atTop (𝓝 (C r))) ∧ Tendsto C atTop (𝓝 1) := by
  sorry

end OMA.S_mo_511021
