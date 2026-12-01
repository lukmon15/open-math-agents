import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The square of the apolar ideal of a ternary form

Source: Hans, https://mathoverflow.net/questions/346042
Credit: @ijohanne
-/

namespace OMA.S_mo_346042

abbrev Ternary (K : Type*) [Field K] := MvPolynomial (Fin 3) K

variable {K : Type*} [Field K]

/-- Substitute the three ordinary partial derivatives into the operator polynomial `G`. -/
noncomputable def applyOperator (G f : Ternary K) : Ternary K :=
  let D (i : Fin 3) : Ternary K → Ternary K := MvPolynomial.pderiv i
  ∑ a ∈ G.support, G.coeff a •
    (D 0)^[a 0] ((D 1)^[a 1] ((D 2)^[a 2] f))

/-- The ideal of constant-coefficient differential operators annihilating `f`. -/
noncomputable def apolarIdeal (f : Ternary K) : Ideal (Ternary K) :=
  Ideal.span {G | applyOperator G f = 0}

/-- The degree-`i` piece of the quotient is the image of the homogeneous forms of degree `i`. -/
noncomputable def quotientPiece (I : Ideal (Ternary K)) (i : ℕ) :
    Submodule K (Ternary K ⧸ I) :=
  (MvPolynomial.homogeneousSubmodule (Fin 3) K i).map (Ideal.Quotient.mkₐ K I).toLinearMap

/-- With the compressed Hilbert function, every degree-`2d+2` form belongs to the ideal square. -/
theorem main :
    ∀ (K : Type*) [Field K] (d : ℕ) (f : Ternary K),
      0 < d → f.IsHomogeneous (2 * d) →
      (∀ i ≤ 2 * d, Module.finrank K (quotientPiece (apolarIdeal f) i) =
        min (Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin 3) K i))
          (Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin 3) K (2 * d - i)))) →
      ∀ g : Ternary K, g.IsHomogeneous (2 * d + 2) → g ∈ apolarIdeal f ^ 2 := by
  sorry

end OMA.S_mo_346042
