import Mathlib.Algebra.DirectSum.Module
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Span

/-!
# Modules over principal ideal rings

Source: https://mathoverflow.net/questions/413077

Every finitely generated module over a commutative principal ideal ring is linearly isomorphic
to a finite direct sum of cyclic modules. Each cyclic summand is expressed as a quotient
`R ⧸ I` by an ideal `I`, since a cyclic module is the quotient of `R` by the
annihilator of a generator. The hypotheses allow zero divisors and non-Artinian rings.
-/

open scoped DirectSum

namespace OMA.S_mo_413077

universe u v

/-- A finitely generated module over a commutative principal ideal ring splits into cyclic modules. -/
theorem main :
    ∀ (R : Type u) [CommRing R] [IsPrincipalIdealRing R]
      (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M],
      ∃ (n : ℕ) (I : Fin n → Ideal R), Nonempty (M ≃ₗ[R] ⨁ i, R ⧸ I i) := by
  sorry

end OMA.S_mo_413077
