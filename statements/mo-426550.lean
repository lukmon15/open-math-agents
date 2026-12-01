import Mathlib

/-!
# Is a circle of circles necessarily a 2-manifold?

Source: https://mathoverflow.net/questions/426550
Credit: @Aryan-Poonacha

D.S. Lipham's first question is “Is X a 2-torus?” I use the additive
circle ℝ/ℤ. After identifying the decomposition space with this circle,
its pieces are precisely the fibers of the continuous open surjection.
The later questions about dimension, manifolds, and arcs of circles are
left out. The source had no accepted answer on 2026-11-29. Ryan Budney
gave the Klein bottle counterexample in a comment on 2022-07-13.
Only the Lean formalization is this submission's own.
-/

namespace OMA.S_mo_426550

theorem main : ∀ (X : Type) [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
    (q : X → UnitAddCircle),
    Continuous q → Function.Surjective q → IsOpenMap q → IsClosedMap q →
    (∀ z, Nonempty (↥(q ⁻¹' {z}) ≃ₜ UnitAddCircle)) →
    (∀ z, interior (closure (q ⁻¹' {z})) = ∅) →
    Nonempty (X ≃ₜ (UnitAddCircle × UnitAddCircle)) := by
  sorry

end OMA.S_mo_426550
