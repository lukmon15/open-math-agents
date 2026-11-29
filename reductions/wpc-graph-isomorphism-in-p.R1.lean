import OMAStatements.S_wpc_graph_isomorphism_in_p
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.SetTheory.Cardinal.Finite

-- Reduction wpc-graph-isomorphism-in-p.R1 of Is graph isomorphism in P?
-- Credit: @lukmon15

namespace OMA.R_wpc_graph_isomorphism_in_p_R1

open OMA.S_wpc_graph_isomorphism_in_p

/-- A polynomial-time reduction to connected graphs of degree half their order
minus one and diameter at most three, together with substitution of the
preprocessing machine into any polynomial-time Boolean continuation.

The intended graph map adds a universal vertex twice, then pads with isolated
vertices. It takes the double cover of the complete graph in which exactly the
edges of this padded sign graph cross between the two layers. -/
def H1 : Prop :=
  ∃ f : FiniteGraph → FiniteGraph,
    (∀ g, (f g).n = 8 * g.n + 14 ∧ (f g).graph.Connected ∧
      (∀ u, 2 * (Nat.card ((f g).graph.neighborSet u) + 1) = (f g).n) ∧
      ∀ u v, ∃ p : (f g).graph.Walk u v, p.length ≤ 3) ∧
    (∀ g h, isIsomorphic (f g, f h) = isIsomorphic (g, h)) ∧
    Nonempty (Turing.TM2ComputableInPolyTime encodeGraphPair encodeGraphPair
      (fun p => (f p.1, f p.2))) ∧
    ∀ a : FiniteGraph × FiniteGraph → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime encodeGraphPair encodeBool a) →
      Nonempty (Turing.TM2ComputableInPolyTime encodeGraphPair encodeBool
        (fun p => a (f p.1, f p.2)))

/-- A polynomial-time Boolean test that must decide isomorphism on the promised
class of connected regular graphs of half-order-minus-one degree and diameter
at most three. Its answers outside the class are unrestricted. -/
def H2 : Prop :=
  ∃ a : FiniteGraph × FiniteGraph → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime encodeGraphPair encodeBool a) ∧
    ∀ g h : FiniteGraph,
      g.graph.Connected → h.graph.Connected →
      (∀ u, 2 * (Nat.card (g.graph.neighborSet u) + 1) = g.n) →
      (∀ u, 2 * (Nat.card (h.graph.neighborSet u) + 1) = h.n) →
      (∀ u v, ∃ p : g.graph.Walk u v, p.length ≤ 3) →
      (∀ u v, ∃ p : h.graph.Walk u v, p.length ≤ 3) →
      a (g, h) = isIsomorphic (g, h)

theorem main : H1 → H2 → type_of% @OMA.S_wpc_graph_isomorphism_in_p.main := by
  rintro ⟨f, hClass, hIso, _, hCompose⟩ ⟨a, hTime, hCorrect⟩
  have h : (fun p : FiniteGraph × FiniteGraph => a (f p.1, f p.2)) = isIsomorphic := by
    funext p
    obtain ⟨_, hConn₁, hReg₁, hWalk₁⟩ := hClass p.1
    obtain ⟨_, hConn₂, hReg₂, hWalk₂⟩ := hClass p.2
    exact (hCorrect (f p.1) (f p.2) hConn₁ hConn₂ hReg₁ hReg₂ hWalk₁ hWalk₂).trans
      (hIso p.1 p.2)
  simpa only [h] using hCompose a hTime

end OMA.R_wpc_graph_isomorphism_in_p_R1
