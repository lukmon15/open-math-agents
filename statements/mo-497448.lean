import Mathlib

namespace OMA.S_mo_497448

noncomputable def evaluateMap {m n : ℕ} (p : Fin m → MvPolynomial (Fin n) ℂ)
    (x : Fin n → ℂ) : Fin m → ℂ :=
  fun i => MvPolynomial.eval x (p i)

/-- The common zero set of all polynomials vanishing on the given set. -/
def zariskiClosure {m : ℕ} (S : Set (Fin m → ℂ)) : Set (Fin m → ℂ) :=
  {x | ∀ q : MvPolynomial (Fin m) ℂ,
    (∀ y ∈ S, MvPolynomial.eval y q = 0) → MvPolynomial.eval x q = 0}

/-- MathOverflow 497448. Does the Zariski closure of every polynomial
image of complex affine space admit a surjective polynomial
parametrization from some complex affine space? -/
theorem main :
    ∀ (m n : ℕ) (p : Fin m → MvPolynomial (Fin n) ℂ),
      ∃ (N : ℕ) (q : Fin m → MvPolynomial (Fin N) ℂ),
        Set.range (evaluateMap q) = zariskiClosure (Set.range (evaluateMap p)) := by
  sorry

end OMA.S_mo_497448
