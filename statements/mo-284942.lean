import Mathlib

/-!
# The Jacobson property from all prime localizations

Source: https://mathoverflow.net/questions/284942
Credit: @harryxo

This is the Jacobson case of Question 2. If every localization of a commutative
ring at a prime ideal is a Jacobson ring, must the ring be Jacobson?

Formalization notes:
* The quantifier ranges over all commutative rings and all of their prime ideals.
  `Localization.AtPrime p` inverts the complement of `p`.
* `IsJacobsonRing` is Mathlib's Jacobson property, equivalent to requiring every
  prime ideal to be the intersection of the maximal ideals containing it.
* The implication is the direction asked in Question 2.

`main` states the affirmative answer.
-/

namespace OMA.S_mo_284942

universe u

theorem main : ∀ (A : Type u) [CommRing A],
    (∀ (p : Ideal A) [p.IsPrime], IsJacobsonRing (Localization.AtPrime p)) →
    IsJacobsonRing A := by
  sorry

end OMA.S_mo_284942
