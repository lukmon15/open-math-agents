import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Find multiple non-adjacent paths in a graph

Source: https://mathoverflow.net/questions/172770

A packing of size `ι` is an injective family of simple paths from `s` to `t` such
that no edge joins the specified vertex sets of two distinct members. We compare
feasible sizes for every index type `ι`, so the statements preserve the maximum
size on finite graphs and also apply to infinite graphs.

With all path vertices counted, the problem is reachability with at most one
path in the packing. The discussion on MathOverflow compares adjacency only
between internal vertices. For that reading, distinct non-adjacent paths also
have disjoint interiors, and the feasible sizes are precisely the independent
set sizes in the graph of path conflicts. Conversely, adjoining two non-adjacent
terminals, each joined to every original vertex, gives the same feasible internal
path packing sizes as independent set sizes in the original graph.
-/

namespace OMA.S_mo_172770

universe u v

variable {V : Type u} {G : SimpleGraph V} {s t : V}

def pathVertices (p : G.Path s t) : Set V :=
  {a | a ∈ p.val.support}

def internalVertices (p : G.Path s t) : Set V :=
  {a | a ∈ p.val.support ∧ a ≠ s ∧ a ≠ t}

def NonAdjacent (vertices : G.Path s t → Set V) (p q : G.Path s t) : Prop :=
  ∀ ⦃a b⦄, a ∈ vertices p → b ∈ vertices q → ¬ G.Adj a b

def HasPacking (vertices : G.Path s t → Set V) (ι : Type v) : Prop :=
  ∃ f : ι ↪ G.Path s t, Pairwise fun i j => NonAdjacent vertices (f i) (f j)

def conflictGraph (vertices : G.Path s t → Set V) : SimpleGraph (G.Path s t) :=
  SimpleGraph.fromRel fun p q => ¬ NonAdjacent vertices p q

def HasIndependentSet (H : SimpleGraph V) (ι : Type v) : Prop :=
  ∃ f : ι ↪ V, H.IsIndepSet (Set.range f)

def terminalExtension (H : SimpleGraph V) : SimpleGraph (V ⊕ Bool) :=
  SimpleGraph.fromRel fun a b =>
    match a, b with
    | .inl x, .inl y => H.Adj x y
    | .inr _, .inl _ => True
    | _, _ => False

theorem main :
    (∀ (V : Type u) (G : SimpleGraph V) (s t : V) (ι : Type v),
      HasPacking (G := G) (s := s) (t := t) pathVertices ι ↔
        Subsingleton ι ∧ (Nonempty ι → G.Reachable s t)) ∧
    (∀ (V : Type u) (G : SimpleGraph V) (s t : V),
      (∀ (p q : G.Path s t), p ≠ q → NonAdjacent internalVertices p q →
        Disjoint (internalVertices p) (internalVertices q)) ∧
      (∀ ι : Type v, HasPacking (G := G) (s := s) (t := t) internalVertices ι ↔
        HasIndependentSet (conflictGraph (G := G) (s := s) (t := t) internalVertices) ι)) ∧
    (∀ (V : Type u) (G : SimpleGraph V) (ι : Type v),
      HasIndependentSet G ι ↔
        HasPacking (G := terminalExtension G) (s := Sum.inr false) (t := Sum.inr true)
          internalVertices ι) := by sorry

end OMA.S_mo_172770
