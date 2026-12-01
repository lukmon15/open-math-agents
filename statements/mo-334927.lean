import Mathlib

/-!
An affine algebraic set in complex affine space is bounded exactly when it
is finite. In particular, a system of n polynomials in n complex variables
with infinitely many common zeros has an unbounded solution set.

Source: https://mathoverflow.net/questions/334927
-/

namespace OMA.S_mo_334927

theorem main : ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℂ)),
    Bornology.IsBounded (MvPolynomial.zeroLocus ℂ I) ↔
      (MvPolynomial.zeroLocus ℂ I).Finite := by sorry

end OMA.S_mo_334927
