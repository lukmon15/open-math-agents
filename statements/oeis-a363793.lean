import Mathlib

/-!
# OEIS A363793: elliptic curves with good reduction away from one prime

Source: https://oeis.org/A363793
Credit: @retiredrats
-/

namespace OMA.S_oeis_a363793

/-- Test good reduction on a minimal local equation at each prime other than `p`. -/
def goodAway (p : ℕ) (E : WeierstrassCurve ℚ) : Prop :=
  ∀ (q : ℕ) [Fact q.Prime], q ≠ p →
    ((E.baseChange ℚ_[q]).minimal ℤ_[q]).HasGoodReduction ℤ_[q]

/-- Rational changes of Weierstrass variables identify the equations of each ℚ-isomorphism class. -/
def classesGoodAway (p : ℕ) :
    Set (MulAction.orbitRel.Quotient (WeierstrassCurve.VariableChange ℚ) (WeierstrassCurve ℚ)) :=
  Quotient.mk (MulAction.orbitRel (WeierstrassCurve.VariableChange ℚ) (WeierstrassCurve ℚ)) ''
    {E | E.IsElliptic ∧ goodAway p E}

/-- The A363793 conjecture of von Känel and Matschke, indexed by the prime itself. -/
theorem main : ∀ p : ℕ, p.Prime → (classesGoodAway p).encard ≤ 24 := by
  sorry

end OMA.S_oeis_a363793

