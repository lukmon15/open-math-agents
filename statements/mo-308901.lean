import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Noetherian.Defs

/-!
# The cyclic modules and self injective ring

Source: https://mathoverflow.net/questions/308901

The question asks whether a right Noetherian ring is right self-injective if every
cyclic right module embeds in a projective right module. The author's clarification
specifies right Noetherianity. Right modules are left modules over `Rᵐᵒᵖ`, and the
right regular module is represented by `Rᵐᵒᵖ` acting on itself. A cyclic module
has a generator whose scalar multiples exhaust the module. Every cyclic module
is a quotient of the regular module, so it can be represented in the ring's
universe. An embedding of a cyclic module in a projective module also gives an
embedding into a finite free module by taking the support of its generator in
a free module containing that projective module.
-/

namespace OMA.S_mo_308901

universe u

theorem main :
    ∀ (R : Type u) [Ring R], IsNoetherianRing Rᵐᵒᵖ →
      (∀ (M : Type u) [AddCommGroup M] [Module Rᵐᵒᵖ M],
        (∃ m : M, ∀ x : M, ∃ a : Rᵐᵒᵖ, a • m = x) →
        ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module Rᵐᵒᵖ P),
          Module.Projective Rᵐᵒᵖ P ∧ ∃ f : M →ₗ[Rᵐᵒᵖ] P, Function.Injective f) →
      Module.Injective Rᵐᵒᵖ Rᵐᵒᵖ := by sorry

end OMA.S_mo_308901
