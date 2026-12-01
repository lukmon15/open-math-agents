import Mathlib

/-!
# Covering a sphere with balls centered on a product grid

Source: https://mathoverflow.net/questions/281981
Credit: @harryxo

Given finite sets of reals `A i`, the source calls their Cartesian product a tiling and
measures its size by the sum of their cardinalities. It asks for the smallest tiling size
whose radius-`ε` balls cover the sphere, or an estimate of that size.

`main` gives lower and upper bounds on this minimum. The lower bound is `n / ε` in
ambient dimensions at least two. The upper bound comes from a geometric grid with
`2 * (steps n ε + 1)` points per coordinate at most.

Formalization notes:
* The sphere is the unit Euclidean sphere in `ℝ^n`, as specified by the source formula.
* The balls are open and are centered at grid points, which can lie anywhere in `ℝ^n`.
* In dimension one the sphere consists of two points. The statement gives its exact
  minimum, including the boundary radius `ε = 1` for open balls.
* `steps` rounds up the logarithmic ratio that determines when the geometric grid
  reaches the end of the interval of possible sphere coordinates.
-/

namespace OMA.S_mo_281981

open scoped BigOperators

def Covers {n : ℕ} (A : Fin n → Finset ℝ) (ε : ℝ) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 →
    ∃ y : EuclideanSpace ℝ (Fin n), (∀ i, y i ∈ A i) ∧ dist x y < ε

def cost {n : ℕ} (A : Fin n → Finset ℝ) : ℕ := ∑ i, (A i).card

noncomputable def steps (n : ℕ) (ε : ℝ) : ℕ :=
  ⌈Real.log (1 + Real.sqrt n) / Real.log (1 + ε / 3)⌉₊

theorem main : ∀ (n : ℕ) (_hn : 0 < n) (ε : ℝ) (_hε : 0 < ε),
    ∃ A : Fin n → Finset ℝ, Covers A ε ∧
      (∀ B : Fin n → Finset ℝ, Covers B ε → cost A ≤ cost B) ∧
      cost A ≤ n * (2 * (steps n ε + 1)) ∧
      (2 ≤ n → (n : ℝ) / ε ≤ (cost A : ℝ)) ∧
      (n = 1 → cost A = if ε ≤ 1 then 2 else 1) := by
  sorry

end OMA.S_mo_281981
