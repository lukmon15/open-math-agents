import Mathlib

/-!
# Cliques of hyperedges

Source: https://mathoverflow.net/questions/41123
Credit: @zarnab222-dev

For a graph with multiple edges allowed, an edge-clique is a set C of edges every two of which
share an endpoint. The source notes: any edge-clique falls into one of two categories, a star
(there is a vertex such that every edge of C contains it) or a triangle (there are three vertices
such that every edge of C goes between two of them). This states that fact in full.
Multiple edges are modelled by a family E : ι → Finset α of two-element vertex sets (repeated
values allowed, any index type, possibly infinite). The clique is taken nonempty: with no edges
and no vertices at all neither category can be witnessed, a degenerate case.
-/

namespace OMA.S_mo_41123

theorem main : ∀ (α ι : Type) [DecidableEq α] (E : ι → Finset α), Nonempty ι →
    (∀ i, (E i).card = 2) → (∀ i j, (E i ∩ E j).Nonempty) →
    (∃ v : α, ∀ i, v ∈ E i) ∨ (∃ a b c : α, ∀ i, E i ⊆ {a, b, c}) := by
  sorry

end OMA.S_mo_41123
