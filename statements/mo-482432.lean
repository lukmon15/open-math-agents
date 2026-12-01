import Mathlib

/-!
# Sums and differences of nonorthogonal vector pairs

Source: https://mathoverflow.net/questions/482432
Credit: @ijohanne

EvgeniyZh asks for a cardinality bound over the integers modulo an odd
integer greater than two. The additional coordinate sums in the author's
application are unnecessary for stating the general conjecture.
-/

namespace OMA.S_mo_482432

abbrev Vec (m n : ℕ) := Fin n → ZMod m

/-- Pairing with entries +1 above the diagonal and -1 below it. Reversing
both signs, as in the source's sign formula, gives the same nonzero pairs. -/
def pairing {m n : ℕ} (p q : Vec m n) : ZMod m :=
  ∑ i, ∑ j, p i * (if i < j then 1 else if j < i then -1 else 0) * q j

/-- Both the sum and the difference contributed by each qualifying pair. -/
def values {m n : ℕ} (P Q : Finset (Vec m n)) : Set (Vec m n) :=
  {v | ∃ p ∈ P, ∃ q ∈ Q, pairing p q ≠ 0 ∧ (v = p + q ∨ v = p - q)}

theorem main :
    ∀ (m n : ℕ), 2 < m → Odd m → ∀ P Q : Finset (Vec m n),
      (∀ p ∈ P, ∃ q ∈ Q, pairing p q ≠ 0) →
      P.card ≤ (values P Q).ncard := by
  sorry

end OMA.S_mo_482432
