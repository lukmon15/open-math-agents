import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Cancellation in this exponential sum?

Source: https://mathoverflow.net/questions/304378

The author asks whether the absolute value of the exponential sum divided by
its number of summands tends to zero as the real parameter $X$ tends to infinity.
The finset `Nat.primesLE ⌊X⌋₊` contains exactly the primes $p \le X$, including
$p = X$ when $X$ is prime. Each summand is $\exp(2\pi i X/p)$.
-/

namespace OMA.S_mo_304378

noncomputable def primeExponentialSum (X : ℝ) : ℂ :=
  ∑ p ∈ Nat.primesLE ⌊X⌋₊, Complex.exp ((↑(2 * Real.pi * X / (p : ℝ)) : ℂ) * Complex.I)

theorem main : Filter.Tendsto
    (fun X : ℝ => ‖primeExponentialSum X‖ / ((Nat.primesLE ⌊X⌋₊).card : ℝ))
    Filter.atTop (nhds 0) := by sorry

end OMA.S_mo_304378
