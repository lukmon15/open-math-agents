import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Graphs where every maximal clique has the same size

Source: https://mathoverflow.net/questions/459413

A simple graph has equally sized inclusion-maximal cliques exactly when its
complement is well-covered, meaning each maximal independent set has maximum
cardinality among independent sets. Cardinal numbers allow arbitrary vertex sets.

For triangle-free graphs, all maximal cliques have the same size exactly when
the graph is edgeless or every vertex has a neighbor. The triangular prism
shows that regularity and vertex transitivity alone do not suffice. The named
properties and the counterexample answer the general questions in the post.
-/

namespace OMA.S_mo_459413

universe u

/-- All inclusion-maximal cliques have the same cardinality. -/
def UniformMaximalCliques {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ s t : Set V, Maximal G.IsClique s → Maximal G.IsClique t → Cardinal.mk s = Cardinal.mk t

/-- Every inclusion-maximal independent set has maximum cardinality. -/
def WellCovered {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ s : Set V, Maximal G.IsIndepSet s →
    ∀ t : Set V, G.IsIndepSet t → Cardinal.mk t ≤ Cardinal.mk s

/-- The graph automorphisms act transitively on the vertices. -/
def VertexTransitive {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ v w : V, ∃ e : G ≃g G, e v = w

theorem main :
    (∀ (V : Type u) (G : SimpleGraph V),
      (UniformMaximalCliques G ↔ WellCovered Gᶜ) ∧
      (G.CliqueFree 3 →
        (UniformMaximalCliques G ↔ G = ⊥ ∨ ∀ v : V, ¬ G.IsIsolated v))) ∧
    (∃ G : SimpleGraph (Fin 3 × Fin 2),
      (∀ v, Nat.card (G.neighborSet v) = 3) ∧
      VertexTransitive G ∧ ¬ UniformMaximalCliques G) := by
  sorry

end OMA.S_mo_459413
