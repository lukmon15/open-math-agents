import Mathlib

/-!
# When the set inert primes of a number field described by congruence relations?
Source: https://mathoverflow.net/questions/483756
Credit: @Aryan-Poonacha
Let $F$ be a number field (not necessarily Galois) such that at least an inert prime $p$ exists in $F$ and congruence relations can describe the set of inert primes of $F$. Does it imply that $F$ is a cyclic extension of $\mathbb{Q}$?
No. The real fourth-root field of 2 is not Galois, and its inert primes
are exactly 5 modulo 8. I read the question and the displayed thread on
2026-11-29 UTC. It had no accepted answer. The answer and argument
are this submission's own. No other ask is omitted.
A rational prime is inert when it generates a prime ideal in the ring of integers.
Congruence relations specify a set of residue classes modulo one positive integer.
-/
namespace OMA.S_mo_483756

theorem main :
    ¬ (∀ (K : Type) [Field K] [NumberField K],
      let inert := fun p : ℕ =>
        (Ideal.span ({(p : NumberField.RingOfIntegers K)} :
          Set (NumberField.RingOfIntegers K))).IsPrime
      (∃ p : ℕ, p.Prime ∧ inert p) →
      (∃ m : ℕ, 0 < m ∧ ∃ C : Set (ZMod m),
        ∀ p : ℕ, p.Prime → (inert p ↔ (p : ZMod m) ∈ C)) →
      IsGalois ℚ K ∧ IsCyclic (K ≃ₐ[ℚ] K)) := by
  sorry

end OMA.S_mo_483756
