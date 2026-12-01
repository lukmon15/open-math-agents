import Mathlib

/-!
# OEIS A359480. Elliptic curves with good reduction away from 2 and the n-th prime

Source: https://oeis.org/A359480
Credit: @retiredrats
-/

namespace OMA.S_oeis_a359480

/-- Use a minimal local equation to test good reduction at every prime outside `{2, p}`. -/
def goodAway (p : ℕ) (E : WeierstrassCurve ℚ) : Prop :=
  ∀ (q : ℕ) [Fact q.Prime], q ≠ 2 → q ≠ p →
    ((E.baseChange ℚ_[q]).minimal ℤ_[q]).HasGoodReduction ℤ_[q]

/-- Rational changes of Weierstrass variables identify precisely the ℚ-isomorphic equations. -/
def classesGoodAway (p : ℕ) :
    Set (MulAction.orbitRel.Quotient (WeierstrassCurve.VariableChange ℚ) (WeierstrassCurve ℚ)) :=
  Quotient.mk (MulAction.orbitRel (WeierstrassCurve.VariableChange ℚ) (WeierstrassCurve ℚ)) ''
    {E | E.IsElliptic ∧ goodAway p E}

/-- OEIS uses one-based prime indices, so the second term counts classes good away from 2 and 3. -/
noncomputable def a (n : ℕ) : ℕ∞ :=
  (classesGoodAway (Nat.nth Nat.Prime (n - 1))).encard

/-- The conjecture of von Känel and Matschke, including the sharp value at the second prime. -/
theorem main : a 2 = 752 ∧ ∀ n : ℕ, 1 ≤ n → a n ≤ a 2 := by
  sorry

end OMA.S_oeis_a359480
