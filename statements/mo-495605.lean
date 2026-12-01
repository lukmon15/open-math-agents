import Mathlib

namespace OMA.S_mo_495605

/-- A chainable compact metric space has open covers of arbitrarily small
mesh whose members intersect exactly when their indices are adjacent
or equal. -/
def Chainable (P : Type) [MetricSpace P] : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (n : ℕ) (U : Fin n → Set P),
      (⋃ i, U i) = Set.univ ∧
      (∀ i, IsOpen (U i) ∧ ∀ x ∈ U i, ∀ y ∈ U i, dist x y < ε) ∧
      ∀ i j, (U i ∩ U j).Nonempty ↔ (i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1)

/-- Two intersecting subcontinua of a hereditarily indecomposable continuum
are comparable by inclusion. -/
def HereditarilyIndecomposable (P : Type) [MetricSpace P] : Prop :=
  ∀ A B : Set P, IsCompact A → IsCompact B → IsConnected A → IsConnected B →
    (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A

/-- Inherits the compact-open topology from the space of continuous maps. -/
abbrev PlanarEmbeddings (P : Type) [MetricSpace P] :=
  {f : ContinuousMap P (ℝ × ℝ) // Topology.IsEmbedding f}

/-- MathOverflow 495605. Does the orbit of a planar embedding of the
pseudoarc under ambient homeomorphisms ever form a comeager set of
planar embeddings? The pseudoarc is the nondegenerate chainable,
hereditarily indecomposable compact metric continuum. -/
theorem main :
    ∀ (P : Type) [MetricSpace P] [CompactSpace P] [ConnectedSpace P] [Nontrivial P],
      Chainable P → HereditarilyIndecomposable P →
      ∃ f : PlanarEmbeddings P,
        IsMeagre ({g : PlanarEmbeddings P | ∃ h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ),
          ∀ x : P, g.val x = h (f.val x)}ᶜ) := by
  sorry

end OMA.S_mo_495605
