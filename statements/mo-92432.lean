import Mathlib

/-!
# Zeros of higher derivatives of the reciprocal of a polynomial

Source: https://mathoverflow.net/questions/92432
Credit: Sudharsan Rajendiran

Let f(z) = 1/p(z) for a polynomial p ∈ ℂ[z]. The asker (MathOverflow question 92432)
observes and asks to prove: if for some k ∈ ℕ with k > 1, writing f^(k)(z) = g(z)/h(z)
(in lowest terms), g has a zero, then g has at least two distinct zeros. The asker proves the
cases k = 2 and deg p = 2; the only answer gives partial reductions without settling it.

Formalization: the zeros of g in lowest terms are exactly the points z with p(z) ≠ 0 where
the k-th derivative of f vanishes (f^(k) has a pole at every root of p). The derivative is
iteratedDeriv k of the function z ↦ 1 / p.eval z, which agrees with the true k-th derivative
on the open set where p does not vanish.
-/

namespace OMA.S_mo_92432

open Polynomial

/-- The zeros in ℂ of the k-th derivative of 1/p (away from the poles). -/
def zeroSet (p : ℂ[X]) (k : ℕ) : Set ℂ :=
  {z | p.eval z ≠ 0 ∧ iteratedDeriv k (fun w : ℂ => 1 / p.eval w) z = 0}

theorem main :
    ∀ (p : ℂ[X]) (k : ℕ), 2 ≤ k → (zeroSet p k).Nonempty →
      ∃ z ∈ zeroSet p k, ∃ w ∈ zeroSet p k, z ≠ w := by
  sorry

end OMA.S_mo_92432
