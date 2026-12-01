import Mathlib

/-!
# MO 446704: Areas of triangles induced by `n` points on `𝕊¹`

Source: https://mathoverflow.net/questions/446704
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

Given `n` distinct points `x_1, …, x_n` on the unit circle in `ℝ²`, any three of them span a
triangle, for a total of about `n³/6` triangles. Some of them can have the same area, but not all.
How few different areas can there be? Question: are there always `≳ n²` different areas?
(Equally spaced points and the first `n` points of an irrational rotation both give `∼ n²`
areas.) We state the affirmative answer.

Conventions:
* Points are pairs `(a, b) : ℝ × ℝ` with `a² + b² = 1`; the point set is a `Finset` `P` with
  `|P| = n ≥ 3` (for `n < 3` there are no triangles).
* The area of the triangle `x, y, z` is `|(y₁ - x₁)(z₂ - x₂) - (z₁ - x₁)(y₂ - x₂)| / 2`; the
  triangles are those spanned by three pairwise distinct points of `P`.
* `≳ n²` means: there is an absolute constant `c > 0` with at least `c n²` distinct areas.
-/

namespace OMA.S_mo_446704

/-- The area of the triangle with vertices `x, y, z` in the plane. -/
noncomputable def area (x y z : ℝ × ℝ) : ℝ :=
  |(y.1 - x.1) * (z.2 - x.2) - (z.1 - x.1) * (y.2 - x.2)| / 2

/-- The set of areas of triangles spanned by three distinct points of `P`. -/
def areas (P : Finset (ℝ × ℝ)) : Set ℝ :=
  {A | ∃ x ∈ P, ∃ y ∈ P, ∃ z ∈ P, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ A = area x y z}

/-- `n ≥ 3` distinct points on the unit circle span at least `c n²` distinct triangle areas. -/
theorem main : ∃ c : ℝ, 0 < c ∧ ∀ P : Finset (ℝ × ℝ), 3 ≤ P.card →
    (∀ p ∈ P, p.1 ^ 2 + p.2 ^ 2 = 1) → c * (P.card : ℝ) ^ 2 ≤ (areas P).ncard := by
  sorry

end OMA.S_mo_446704
