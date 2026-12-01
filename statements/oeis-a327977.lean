import Mathlib

/-!
# Infinite paths above 7 for the arithmetic derivative

Antti Karttunen asks whether the arithmetic-derivative subtree rooted at 7 has an
infinite path and asks for the number of such paths. The type below describes
the paths themselves, so its cardinality also specifies the quantity to determine.
The entry proposes no particular cardinal. Conjecture 8 of Ufnarovski and
Åhlander starts at 1 and illustrates a branch through 7.

Source: https://oeis.org/A327977
Paper: https://cs.uwaterloo.ca/journals/JIS/VOL6/Ufnarovski/ufnarovski.pdf, p. 8
Credit: @betaww
-/

namespace OMA.S_oeis_a327977

/-- The arithmetic derivative A003415, computed from the prime factorization of n. -/
def arithmeticDerivative (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, n.factorization p * (n / p)

/-- An infinite path records the root followed by successively chosen children. -/
def InfinitePath : Type :=
  {f : ℕ → ℕ // f 0 = 7 ∧ Function.Injective f ∧
    ∀ i : ℕ, arithmeticDerivative (f (i + 1)) = f i}

/-- The cardinality asked for in the second question of A327977. -/
noncomputable def pathCount : Cardinal := Cardinal.mk InfinitePath

/-- The existence question for the root-7 subtree, stated as positivity of its path count. -/
theorem main : 0 < pathCount := by
  sorry

end OMA.S_oeis_a327977
