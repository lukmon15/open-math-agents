import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
# Counting square-zero homogeneous forms over finite fields

Source — https://mathoverflow.net/questions/218830

This is the stated uniform formula with a fixed finite list of coefficients
and exponent polynomials for each form degree. The coefficients and
integer-valued exponent polynomials can depend on that degree. The formula
quantifies over all odd primes and all numbers of exterior generators.
-/

namespace OMA.S_mo_218830

abbrev Vectors (p n : ℕ) := Fin n → ZMod p

noncomputable def squareZeroCount (p n m : ℕ) : ℕ :=
  ({a : ExteriorAlgebra (ZMod p) (Vectors p n) |
      a ∈ ExteriorAlgebra.exteriorPower (ZMod p) m (Vectors p n) ∧ a ^ 2 = 0}).ncard

theorem main :
    ∀ m : ℕ, ∃ (k : ℕ) (a : Fin k → ℚ) (e : Fin k → ℤ → ℤ),
      (∀ i : Fin k, ∃ f : Polynomial ℚ, ∀ z : ℤ, f.eval (z : ℚ) = (e i z : ℚ)) ∧
        ∀ p n : ℕ, p.Prime → Odd p →
          (squareZeroCount p n m : ℚ) = ∑ i : Fin k, a i * (p : ℚ) ^ (e i (n : ℤ)) := by
  sorry

end OMA.S_mo_218830
