import Mathlib

open scoped unitInterval

namespace OMA.S_mo_424474

/-- Strict increasing interval reparametrizations are precisely its order
automorphisms, which are homeomorphisms in the order topology. -/
def reparametrization {X : Type} [TopologicalSpace X]
    (U : Set (ContinuousMap unitInterval X)) : Setoid U where
  r p q := ∃ e : unitInterval ≃o unitInterval, ∀ t, p.val t = q.val (e t)
  iseqv := ⟨fun p => ⟨OrderIso.refl _, fun _ => rfl⟩,
    fun h => by
      obtain ⟨e, he⟩ := h
      refine ⟨e.symm, fun t => ?_⟩
      simpa using (he (e.symm t)).symm,
    fun h₁ h₂ => by
      obtain ⟨e, he⟩ := h₁
      obtain ⟨d, hd⟩ := h₂
      exact ⟨e.trans d, fun t => (he t).trans (hd (e t))⟩⟩

def quotientProjection {X : Type} [TopologicalSpace X]
    (U : Set (ContinuousMap unitInterval X)) :
    ContinuousMap U (Quotient (reparametrization U)) := by
  letI := reparametrization U
  exact ⟨Quotient.mk', continuous_quotient_mk'⟩

def postcomposeLoop {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : ContinuousMap X Y) {N : Type} {x : X}
    (p : GenLoop N X x) : GenLoop N Y (f x) :=
  ⟨f.comp p.val, fun t ht => congrArg f (GenLoop.boundary p t ht)⟩

/-- The map induces a bijection on path components and on every positive
homotopy group at every base point. Cube loops model the latter. -/
def IsWeakHomotopyEquivalence {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : ContinuousMap X Y) : Prop :=
  (∀ y : Y, ∃ x : X, Joined (f x) y) ∧
  (∀ x x' : X, Joined (f x) (f x') → Joined x x') ∧
  ∀ (x : X) (n : ℕ),
    (∀ p q : GenLoop (Fin (n + 1)) X x,
      GenLoop.Homotopic (postcomposeLoop f p) (postcomposeLoop f q) → GenLoop.Homotopic p q) ∧
    (∀ q : GenLoop (Fin (n + 1)) Y (f x),
      ∃ p : GenLoop (Fin (n + 1)) X x, GenLoop.Homotopic (postcomposeLoop f p) q)

/-- MathOverflow 424474. Is the projection from a reparametrization-invariant
space of injective paths to its quotient by strict increasing
reparametrization a weak homotopy equivalence? -/
theorem main :
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] (x y : X), x ≠ y →
      ∀ U : Set (ContinuousMap unitInterval X),
        (∀ p ∈ U, p 0 = x ∧ p 1 = y ∧ Function.Injective p) →
        (∀ p ∈ U, ∀ e : unitInterval ≃o unitInterval,
          p.comp ⟨e.toHomeomorph, e.toHomeomorph.continuous⟩ ∈ U) →
        IsWeakHomotopyEquivalence (quotientProjection U) := by
  sorry

end OMA.S_mo_424474
