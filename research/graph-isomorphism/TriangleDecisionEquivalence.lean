import LiftDecisionEquivalence
import LiftTriangle

/-! Restrict the graph-isomorphism oracle to triangular regular promise graphs. -/

namespace GraphIsoResearch.TriangleDecisionEquivalence

open OMA.S_wpc_graph_isomorphism_in_p OMA.R_wpc_graph_isomorphism_in_p_R1

/-- The inputs need not have equal orders. In particular, the oracle must
reject eligible pairs of different orders. -/
def RestrictedH2 (eligible : FiniteGraph → Prop) : Prop :=
  ∃ a : FiniteGraph × FiniteGraph → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime encodeGraphPair encodeBool a) ∧
    ∀ g h : FiniteGraph,
      g.graph.Connected → h.graph.Connected →
      (∀ u, 2 * (Nat.card (g.graph.neighborSet u) + 1) = g.n) →
      (∀ v, 2 * (Nat.card (h.graph.neighborSet v) + 1) = h.n) →
      (∀ u v, ∃ p : g.graph.Walk u v, p.length ≤ 3) →
      (∀ u v, ∃ p : h.graph.Walk u v, p.length ≤ 3) →
      10 < g.n → 10 < h.n → eligible g → eligible h →
      a (g, h) = isIsomorphic (g, h)

theorem iff_of_query {eligible : FiniteGraph → Prop}
    (query_eligible : ∀ g, eligible (CompleteLift.query g)) :
    H2 ↔ RestrictedH2 eligible := by
  constructor
  · rintro ⟨a, ha, correct⟩
    exact ⟨a, ha, fun g h cg ch dg dh sg sh _ _ _ _ => correct g h cg ch dg dh sg sh⟩
  · rintro ⟨a, ha, correct⟩
    apply LiftDecisionEquivalence.iff_unrestricted.mpr
    let prep := MachinePairDriver.computeGraphPairs LiftPreprocessingProof.single
    obtain ⟨machine⟩ := CompleteLift.query_continuation ⟨prep⟩ a ha
    have equal : (fun p : FiniteGraph × FiniteGraph =>
        a (CompleteLift.query p.1, CompleteLift.query p.2)) = isIsomorphic := by
      funext p
      obtain ⟨ng, cg, dg, sg⟩ := CompleteLift.query_promise p.1
      obtain ⟨nh, ch, dh, sh⟩ := CompleteLift.query_promise p.2
      rw [correct _ _ cg ch dg dh sg sh (by omega) (by omega)
        (query_eligible p.1) (query_eligible p.2)]
      exact CompleteLift.query_correct p.1 p.2
    exact equal ▸ ⟨machine⟩

def ContainsTriangle (g : FiniteGraph) : Prop :=
  ∃ x y z, g.graph.Adj x y ∧ g.graph.Adj x z ∧ g.graph.Adj y z

/-- Requiring a triangle in each input, and order greater than ten, preserves
the exact polynomial-time complexity of the official H2 promise. -/
theorem iff_triangle : H2 ↔ RestrictedH2 ContainsTriangle :=
  iff_of_query LiftTriangle.query_triangle

def HasLargeClique (g : FiniteGraph) : Prop :=
  Nonempty ((⊤ : SimpleGraph (Fin (3 * g.n / 8))) ↪g g.graph)

theorem triangle_of_largeClique (g : FiniteGraph) (size : 10 < g.n)
    (h : HasLargeClique g) : ContainsTriangle g := by
  obtain ⟨e⟩ := h
  let i : Fin (3 * g.n / 8) := ⟨0, by omega⟩
  let j : Fin (3 * g.n / 8) := ⟨1, by omega⟩
  let k : Fin (3 * g.n / 8) := ⟨2, by omega⟩
  have hij : i ≠ j := by intro eq; have h := congrArg Fin.val eq; simp [i, j] at h
  have hik : i ≠ k := by intro eq; have h := congrArg Fin.val eq; simp [i, k] at h
  have hjk : j ≠ k := by intro eq; have h := congrArg Fin.val eq; simp [j, k] at h
  exact ⟨e i, e j, e k, e.map_rel_iff.mpr hij, e.map_rel_iff.mpr hik, e.map_rel_iff.mpr hjk⟩

/-- The promise may be restricted further to graphs with a clique of size
at least the floor of three eighths of their order. -/
theorem iff_large_clique : H2 ↔ RestrictedH2 HasLargeClique := by
  apply iff_of_query
  intro g
  obtain ⟨size, _, _, _⟩ := CompleteLift.query_promise g
  have count : 3 * (CompleteLift.query g).n / 8 = 3 * g.n + 5 := by
    rw [size]
    omega
  rw [HasLargeClique, count]
  exact ⟨LiftTriangle.query_clique g⟩

end GraphIsoResearch.TriangleDecisionEquivalence
