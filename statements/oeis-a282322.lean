import Mathlib

/-!
# A282322 and the primes omitted by two sequences

Source: https://oeis.org/A282322
Auxiliary sequences: https://oeis.org/A135508 and https://oeis.org/A356247
Credit: @retiredrats

Bill McEachen conjectures that the upper twin primes congruent to 13 modulo 30
are precisely the primes occurring in neither A135508 nor A356247.
-/

namespace OMA.S_oeis_a282322

/-- The auxiliary value `x(k+1)` in A135508, starting with `x(1) = 1`. -/
def x : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 * x k + Nat.lcm (x k) (k + 2)

/-- A135508 at index `k+1`. -/
def a135508 (k : ℕ) : ℕ := x (k + 1) / x k - 2

/-- A356247 at index `k+2`. Starting at the innermost denominator `-1`, fold
the maps `r ↦ i - (i+1)/r` from `i = k+1` down to 2. The OEIS term is the
reduced denominator of the reciprocal. -/
def a356247 (k : ℕ) : ℕ :=
  let tail := (List.range k).foldr (fun j r => (j : ℚ) + 2 - ((j : ℚ) + 3) / r) (-1 : ℚ)
  (tail⁻¹).den

theorem main :
    ∀ p : ℕ, (p.Prime ∧ (p - 2).Prime ∧ p % 30 = 13) ↔
      (p.Prime ∧ p ∉ Set.range a135508 ∧ p ∉ Set.range a356247) := by
  sorry

end OMA.S_oeis_a282322
