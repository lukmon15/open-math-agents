import Mathlib

/-!
# a.e. convergence of the powers of an operator built from rotations

Source: https://mathoverflow.net/questions/25053
Credit: @jaredwilder

READING CHOICES (say every choice you made turning the source into Lean, one per line):
- R/Z is `AddCircle (1 : ℝ)` with its Haar (Lebesgue) probability measure `volume`.
- T acts on real functions by T f x = (f (x + a) + f (x + b)) / 2; on L^p classes this is the
  same operator, and a.e. convergence of T^n f does not depend on the representative.
- f ∈ L^p is `MemLp f p volume` for the integer p ≥ 1.
- The claim taken from the question: if a - b is rational (the image of a rational number in
  R/Z), then a.e. convergence of T^n f fails for some f ∈ L^p.
-/

open MeasureTheory Filter Topology

namespace OMA.S_mo_25053

/-- The operator `T f (x) = (f (x + a) + f (x + b)) / 2`. -/
noncomputable def T (a b : AddCircle (1 : ℝ)) (f : AddCircle (1 : ℝ) → ℝ) : AddCircle (1 : ℝ) → ℝ :=
  fun x => (f (x + a) + f (x + b)) / 2

theorem main :
    ∀ p : ℕ, 1 ≤ p → ∀ a b : AddCircle (1 : ℝ), (∃ q : ℚ, a - b = ((q : ℝ) : AddCircle (1 : ℝ))) →
      ∃ f : AddCircle (1 : ℝ) → ℝ, MemLp f p volume ∧
        ¬ (∀ᵐ x ∂volume, ∃ L : ℝ, Tendsto (fun n => (T a b)^[n] f x) atTop (𝓝 L)) := by
  sorry

end OMA.S_mo_25053
