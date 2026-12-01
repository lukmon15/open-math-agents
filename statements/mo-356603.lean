import Mathlib

/-!
# Monomorphisms in homotopy categories
Source: https://mathoverflow.net/questions/356603
Credit: @Aryan-Poonacha
Are all of the monomorphisms in hTop in the form? (i.e. the insertion into a coproduct or equivalently the class of a homotopy monomorphism from Top or equivalently the class of a monomorphism in the $\infty$-category of spaces)
No. I read the question and the displayed comments on 2026-11-29 UTC.
There was no accepted answer. Tom Goodwillie (comment, 2020-04-05)
pointed out that every map from the one-point space is monic. Only
the Lean formalization of this counterexample argument is this
submission's own. Questions 2 and 3 about general model categories
and infinity-categories are omitted.
Morphisms in hTop are continuous maps modulo homotopy, as in the opening cancellation criterion.
A coproduct insertion is understood up to isomorphism in hTop.
-/

namespace OMA.S_mo_356603

universe u

theorem main :
    ¬ (∀ (X Y : TopCat.{u}) (i : ContinuousMap X Y),
      (∀ (Z : TopCat.{u}) (f g : ContinuousMap Z X),
        ContinuousMap.Homotopic (i.comp f) (i.comp g) →
          ContinuousMap.Homotopic f g) →
      ∃ (W : TopCat.{u}) (e : ContinuousMap Y (X ⊕ W))
          (r : ContinuousMap (X ⊕ W) Y),
        ContinuousMap.Homotopic (r.comp e) (ContinuousMap.id Y) ∧
        ContinuousMap.Homotopic (e.comp r) (ContinuousMap.id (X ⊕ W)) ∧
        ContinuousMap.Homotopic (e.comp i)
          (⟨Sum.inl, continuous_inl⟩ : ContinuousMap X (X ⊕ W))) := by
  sorry

end OMA.S_mo_356603
