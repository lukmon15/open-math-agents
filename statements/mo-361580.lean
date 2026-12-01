import Mathlib

namespace OMA.S_mo_361580

/-- The action by inverse translation on the argument of an (H)-valued function. -/
def onFunctions (G X H : Type*) [Group G] [MulAction G X] [Group H] :
    G →* MulAut (X → H) where
  toFun g :=
    { toFun := fun f x => f (g⁻¹ • x)
      invFun := fun f x => f (g • x)
      left_inv := by intro f; funext x; simp
      right_inv := by intro f; funext x; simp
      map_mul' := by intros; rfl }
  map_one' := by ext f x; simp
  map_mul' := by intro g k; ext f x; simp [mul_smul]

/-- The functions in the question are the nonabelian action cocycles, or equivalently
sections of the projection from the semidirect product of the function group by (G). -/
theorem main :
    ∀ (G X H : Type*) [Group G] [MulAction G X] [Group H] (φ : G → X → H),
      (∀ g k x, φ (g * k) x = φ g (k • x) * φ k x) ↔
      ∃ s : G →* (X → H) ⋊[onFunctions G X H] G,
        (∀ g, (s g).right = g) ∧ ∀ g x, (s g).left (g • x) = φ g x := by
  sorry

end OMA.S_mo_361580
