import Mathlib

/-!
# An edge coloring problem

Source: https://mathoverflow.net/questions/330784 (EGME, 5 May 2019).
Credit: @lightsmite

The question:
"1) Suppose you have a simple graph `G` with max degree `Δ(G) = k-1` and chromatic index
`χ'(G) = k`. Let `v ∈ V(G)` be a vertex incident with edges `a, b ∈ E(G)`. Can you find an edge
`k`-coloring which is proper except for having `a, b` of the same color? And what if you assume the
restriction that `|V(G)| = k`? [...]
2) Suppose you have a simple graph `G` with max degree `Δ(G) = k-1` and chromatic index
`χ'(G) = k`. Let `v ∈ V(G)` be a vertex incident with edges `a, b, c ∈ E(G)`. Can you find an edge
`k`-coloring which is proper except for having `a, b, c` of the same color? And what if you assume
the restriction that `|V(G)| = k`? Furthermore, what if `G = K_k`, the complete graph on `k`
vertices?"

The only answer (M. Winter) proves part 1 when `|V(G)| = k`, and for general `G` only that *some*
vertex `v` with two edges admits such a coloring; it leaves open whether the prescribed `v`, `a`,
`b` always work. `main` states the "yes" answer to the general form of both parts (for every `G`,
every vertex `v` and every choice of the prescribed edges at `v`); the restricted cases
`|V(G)| = k` and `G = K_k` are special cases of it.

Formalization notes:
* `G` is a finite simple graph. `Δ(G) = k - 1` is written `G.maxDegree + 1 = k` (so `k ≥ 1`), and
  the chromatic index `χ'(G)` is the chromatic number of the line graph `G.lineGraph`.
* An edge `k`-coloring is a map `G.edgeSet → Fin k`. "Proper except for having the edges of `S` of
  the same color" (`AlmostProper`): any two distinct edges sharing an endpoint get different colors
  unless both lie in `S`, and all edges of `S` get one color.
* The prescribed edges are distinct (otherwise the question is about a proper coloring and the
  answer is trivially yes).
* Checked by brute force (Python) on every graph with at most 7 vertices, the Petersen graph, `K₅`
  and `K₇`: every class-two instance of both parts has such a coloring.
-/

namespace OMA.S_mo_330784

/-- `col` is an edge coloring of `G` that is proper except that the edges in `S` all have one
color: distinct edges sharing an endpoint have different colors unless both lie in `S`. -/
def AlmostProper {V : Type} (G : SimpleGraph V) {k : ℕ} (S : Set G.edgeSet)
    (col : G.edgeSet → Fin k) : Prop :=
  (∀ e f : G.edgeSet, G.lineGraph.Adj e f → ¬ (e ∈ S ∧ f ∈ S) → col e ≠ col f) ∧
    ∀ e ∈ S, ∀ f ∈ S, col e = col f

theorem main :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
      G.maxDegree + 1 = k → G.lineGraph.chromaticNumber = k →
      ∀ (v : V) (a b : G.edgeSet), a ≠ b → v ∈ (a : Sym2 V) → v ∈ (b : Sym2 V) →
        ∃ col : G.edgeSet → Fin k, AlmostProper G {a, b} col) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
      G.maxDegree + 1 = k → G.lineGraph.chromaticNumber = k →
      ∀ (v : V) (a b c : G.edgeSet), a ≠ b → a ≠ c → b ≠ c →
        v ∈ (a : Sym2 V) → v ∈ (b : Sym2 V) → v ∈ (c : Sym2 V) →
        ∃ col : G.edgeSet → Fin k, AlmostProper G {a, b, c} col) := by
  sorry

end OMA.S_mo_330784
