import Mathlib

/-!
# Coefficient growth for a radial Schrödinger recurrence

Source: Godzilla, MathOverflow 446017 (CC BY-SA 4.0).
https://mathoverflow.net/questions/446017
In the discussion with Dan Romik, the author clarifies the question about
strict decrease of the absolute ratios at every index from the recurrence alone.

Write K = 2|E|. The power series starts at index zero, with negative-index
coefficients understood to vanish. For every K ≥ 0 and initial magnitude t > 0,
the normalized alternating solution admits an all-index factorial bound and has
nth-root limit zero. Nevertheless its second ratio is (K + 2t)/(6t).
For K = 1, t = 1/4 the ratios begin 1/4, 1. For K = 1000, t = 1 they
begin 1, 167. The hypotheses here concern power-series coefficients; physical
boundary conditions on the wavefunction at spatial infinity are additional.

Lean statement and proof by @astrobiopunk with Codex.
-/

namespace OMA.S_mo_446017

open Filter
open scoped Topology

theorem main : ∀ K t : ℝ, 0 ≤ K → 0 < t → ∃ a : ℕ → ℝ,
    a 0 = 1 ∧ a 1 = -t ∧
    (∀ n : ℕ, ((n : ℝ) + 3) * (n + 2) * a (n + 2) + 2 * a (n + 1) = K * a n) ∧
    (∀ n : ℕ, 0 < (-1 : ℝ) ^ n * a n) ∧
    (∀ n : ℕ, |a n| ≤ (K + 2 * t + 2) ^ n / ((n + 1).factorial : ℝ)) ∧
    Tendsto (fun n : ℕ => |a n| ^ ((n : ℝ)⁻¹)) atTop (𝓝 0) ∧
    |a 2| / |a 1| = (K + 2 * t) / (6 * t) := by
  sorry

end OMA.S_mo_446017
