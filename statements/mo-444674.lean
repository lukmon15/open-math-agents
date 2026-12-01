import Mathlib

/-!
# The complex orbit of the two-dimensional linear ODE

Source: https://mathoverflow.net/questions/444674
Credit: @harryxo

The worked example in the question considers x′ = y and y′ = 2x + y.
For an initial condition off the two eigenlines, it asks whether the
complex-time orbit fills the affine cubic
(2x − y)²(x + y) = (2x₀ − y₀)²(x₀ + y₀).

`main` asserts equality of the orbit and the cubic for every such initial
condition. A disproof would give an initial condition and a failure of
this equality.

Formalization notes:
* A point of complex two-space is a vector indexed by `Fin 2`. The orbit is
  the range of the matrix exponential applied to the initial vector, with
  time varying over all complex numbers.
* The cubic is written in the factored form in the source. Its level is
  nonzero exactly when the initial point is off both eigenlines, since the
  eigenlines are given by 2x − y = 0 and x + y = 0.
* This is the explicit question about the orbit in the worked example.
  The curve is taken in affine complex two-space, the ambient space of the orbit.
-/

namespace OMA.S_mo_444674

open scoped Matrix

def systemMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 2, 1]

def cubic (z : Fin 2 → ℂ) : ℂ :=
  (2 * z 0 - z 1)^2 * (z 0 + z 1)

theorem main : ∀ z₀ : Fin 2 → ℂ, cubic z₀ ≠ 0 →
    Set.range (fun t : ℂ => NormedSpace.exp (t • systemMatrix) *ᵥ z₀) =
      {z | cubic z = cubic z₀} := by
  sorry

end OMA.S_mo_444674
