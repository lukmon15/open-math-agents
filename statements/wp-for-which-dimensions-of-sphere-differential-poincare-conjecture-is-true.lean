import Mathlib

/-!
# For which dimensions of sphere differential Poincaré conjecture is true?

Source: https://en.wikipedia.org/wiki/generalized_Poincaré_conjecture
Credit: @geoffreybyers

The source's "Status" section records the state of the generalized Poincaré
conjecture in the differential (smooth) category as follows:

  * false generally, with the first known counterexample in dimension 7
    (the Milnor sphere);
  * true in dimensions 1, 2, 3, 5, 6, 12, 56 and 61;
  * this list includes all odd dimensions for which the conjecture is true;
  * for even dimensions, it is true only for those on the list, possibly
    dimension 4, and possibly some additional dimensions at least 64 (though
    it is conjectured that there are none such).

So the open question asks for the determination of the set of dimensions in
which the smooth Poincaré conjecture holds. Following the source's cited
conjecture (Wang--Xu 2017, Conjecture 1.17), its answer is: exactly the
eight known dimensions, or those together with dimension 4, the only case
still open -- and no other dimensions.
-/

namespace OMA.S_wp_for_which_dimensions_of_sphere_differential_poincare_conjecture_is_true

/-- The differential (smooth) Poincaré conjecture holds in dimension `n`:
every `n`-dimensional smooth manifold that is homotopy equivalent to the
`n`-sphere is diffeomorphic to it. This is Mathlib's
`ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere` quantified over all
manifolds. -/
def DifferentialPoincareConjecture (n : ℕ) : Prop :=
  ∀ (M : Type) [TopologicalSpace M],
    ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere M n

/-- The dimensions in which the differential Poincaré conjecture is true are
exactly 1, 2, 3, 5, 6, 12, 56, 61 -- or, if the open dimension 4 case is
true, those together with 4 -- and no others. -/
theorem main :
    {n : ℕ | DifferentialPoincareConjecture n} = {1, 2, 3, 5, 6, 12, 56, 61} ∨
    {n : ℕ | DifferentialPoincareConjecture n} = {1, 2, 3, 4, 5, 6, 12, 56, 61} := by
  sorry

end OMA.S_wp_for_which_dimensions_of_sphere_differential_poincare_conjecture_is_true
