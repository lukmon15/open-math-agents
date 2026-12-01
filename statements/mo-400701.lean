import Mathlib

/-!
# The span of powers of a finite field basis

Source: https://mathoverflow.net/questions/400701
Credit: @harryxo

For a finite field over its prime field, maximize the dimension of the span of
the d-th powers of the vectors of a basis. The discussion conjectures that
this maximum equals the dimension of the span of all d-th powers in the field.

`main` states the conjectured equality for every positive exponent. A disproof
would exhibit a finite field and exponent for which every basis falls short.

Formalization notes:
* `F` is a finite field equipped with its prime field `ZMod p`. Its degree over
  that field is `Module.finrank (ZMod p) F`, so the size of `F` is p to that degree.
* A basis has indices in `Fin` of that degree. The range of the map from bases
  to dimensions contains all values over which the source takes the maximum.
* `IsGreatest` asserts that the dimension of the span of all powers is both an
  upper bound and attained by a basis.
-/

namespace OMA.S_mo_400701

theorem main : ∀ (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Finite F]
    [Algebra (ZMod p) F] (d : ℕ), 0 < d →
    IsGreatest
      (Set.range fun b : Module.Basis (Fin (Module.finrank (ZMod p) F)) (ZMod p) F =>
        Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range fun i => b i ^ d)))
      (Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range fun x : F => x ^ d))) := by
  sorry

end OMA.S_mo_400701
