import Mathlib

/-!
# Is the set of conjugates of Pisot numbers dense?

Source: https://mathoverflow.net/questions/377237 (morphy22, CC BY-SA 4.0).
Credit: @jeremyfo

The source: let `S` be the set of Pisot numbers. Is the set of conjugates of Pisot numbers
dense in the closed unit disk (unit disk and unit circle)? In the comments the author adds
that conjugates means the nontrivial conjugates, that is the conjugates of a Pisot number
other than the number itself.

`main` states the positive answer. A negative answer is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* A Pisot number has its standard meaning: a real algebraic integer greater than `1` all of
  whose other conjugates have absolute value less than `1`. The conjugates of `θ` are the
  complex roots of its minimal polynomial over `ℤ`.
* The nontrivial conjugates lie in the open unit disk, so dense in the closed unit disk means
  that the closure of their set contains the closed unit disk.
-/

namespace OMA.S_mo_377237

/-- `θ` is a Pisot number: a real algebraic integer greater than `1` such that every other
complex root of its minimal polynomial has absolute value less than `1`. -/
def IsPisot (θ : ℝ) : Prop :=
  IsIntegral ℤ θ ∧ 1 < θ ∧
    ∀ z : ℂ, Polynomial.aeval z (minpoly ℤ θ) = 0 → z ≠ (θ : ℂ) → ‖z‖ < 1

/-- The set of nontrivial conjugates of Pisot numbers: the complex roots of the minimal
polynomial of a Pisot number `θ`, other than `θ` itself. -/
def pisotConjugates : Set ℂ :=
  {z : ℂ | ∃ θ : ℝ, IsPisot θ ∧ Polynomial.aeval z (minpoly ℤ θ) = 0 ∧ z ≠ (θ : ℂ)}

theorem main : Metric.closedBall (0 : ℂ) 1 ⊆ closure pisotConjugates := by
  sorry

end OMA.S_mo_377237
