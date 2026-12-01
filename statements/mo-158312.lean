import Mathlib

/-!
# When is the completion of an integral domain still integral? (MathOverflow 158312)

The question asks whether the `I`-adic completion of an affine toric coordinate ring `R = k[S]`
at its toric boundary ideal `I` remains an integral domain, and explicitly asks the concrete
example `R = k[x, y]` with `I = (x * y)`.

Formalized here is the explicit example `R = k[x, y]` and `I = (x * y)` over any integral domain
`k`: the `(x * y)`-adic completion of `MvPolynomial (Fin 2) k` is an integral domain.

Source: https://mathoverflow.net/questions/158312
-/

namespace OMA.S_mo_158312

theorem main :
    ∀ (k : Type*) [CommRing k] [IsDomain k],
      IsDomain (AdicCompletion
        (Ideal.span {(MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k)})
        (MvPolynomial (Fin 2) k)) := by
  sorry

end OMA.S_mo_158312
