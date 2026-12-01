import Mathlib

namespace OMA.S_mo_338884

/-- MathOverflow 338884. Does summing the Möbius function divided by a
positive polynomial of degree at least two always give a transcendental
number? The denominator at 1 is required to be nonzero so the first term
is defined. -/
theorem main :
    ∀ q : Polynomial ℤ, 2 ≤ q.natDegree →
      (∀ x : ℝ, 1 < x → 0 < (q.map (Int.castRingHom ℝ)).eval x) →
      q.eval 1 ≠ 0 →
      ∃ s : ℝ,
        HasSum (fun n : ℕ =>
          (ArithmeticFunction.moebius (n + 1) : ℝ) / (q.map (Int.castRingHom ℝ)).eval ((n : ℝ) + 1)) s ∧
        Transcendental ℚ s := by
  sorry

end OMA.S_mo_338884
