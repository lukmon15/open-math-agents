import BipartiteCrown
import ShortBipartite
import PromiseDiameter

/-! Executable decision on the bipartite branch of the exact H2 promise. -/

namespace GraphIsoResearch.BipartitePromiseDecision

open OMA.S_wpc_graph_isomorphism_in_p
open GraphIsomorphismResearch.ShortBipartite

def isBipartiteCheck (g : FiniteGraph) [DecidableRel g.graph.Adj] : Bool :=
  if h : 0 < g.n then check g.graph ⟨0, h⟩ else true

/-- Decline precisely the pairs for which both bipartiteness checks fail. -/
def decidePair (p : FiniteGraph × FiniteGraph)
    [DecidableRel p.1.graph.Adj] [DecidableRel p.2.graph.Adj] : Option Bool :=
  match isBipartiteCheck p.1, isBipartiteCheck p.2 with
  | true, true => some (decide (p.1.n = p.2.n))
  | true, false | false, true => some false
  | false, false => none

theorem isBipartiteCheck_correct (g : FiniteGraph) [DecidableRel g.graph.Adj]
    (short : ∀ u v, ∃ p : g.graph.Walk u v, p.length ≤ 3) :
    isBipartiteCheck g = true ↔ g.graph.IsBipartite := by
  unfold isBipartiteCheck
  split
  · rename_i h
    exact check_eq_true_iff g.graph ⟨0, h⟩ (short ⟨0, h⟩)
  · rename_i h
    have : IsEmpty (Fin g.n) := ⟨fun v => h (Nat.zero_lt_of_lt v.isLt)⟩
    exact ⟨fun _ => ⟨SimpleGraph.Coloring.ofIsEmpty⟩, fun _ => rfl⟩

theorem decidePair_covered (g h : FiniteGraph)
    [DecidableRel g.graph.Adj] [DecidableRel h.graph.Adj]
    (sg : ∀ u v, ∃ p : g.graph.Walk u v, p.length ≤ 3)
    (sh : ∀ u v, ∃ p : h.graph.Walk u v, p.length ≤ 3) :
    (decidePair (g, h)).isSome = true ↔ g.graph.IsBipartite ∨ h.graph.IsBipartite := by
  have bg := isBipartiteCheck_correct g sg
  have bh := isBipartiteCheck_correct h sh
  cases eg : isBipartiteCheck g <;> cases eh : isBipartiteCheck h <;>
    simp_all [decidePair]

open scoped Classical in
private theorem classicalDegree (g : FiniteGraph)
    (h : ∀ u, 2 * (Nat.card (g.graph.neighborSet u) + 1) = g.n) (u : Fin g.n) :
    2 * (g.graph.degree u + 1) = Fintype.card (Fin g.n) := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  simpa using h u

open scoped Classical in
theorem decidePair_spec (g h : FiniteGraph)
    [DecidableRel g.graph.Adj] [DecidableRel h.graph.Adj]
    (cg : g.graph.Connected) (ch : h.graph.Connected)
    (dg : ∀ u, 2 * (Nat.card (g.graph.neighborSet u) + 1) = g.n)
    (dh : ∀ v, 2 * (Nat.card (h.graph.neighborSet v) + 1) = h.n) :
    decidePair (g, h) =
      if g.graph.IsBipartite ∨ h.graph.IsBipartite then some (isIsomorphic (g, h))
      else none := by
  classical
  have sg := PromiseDiameter.walk_le_three g.graph cg (by simpa using dg)
  have sh := PromiseDiameter.walk_le_three h.graph ch (by simpa using dh)
  have bg := isBipartiteCheck_correct g sg
  have bh := isBipartiteCheck_correct h sh
  have alike (iso : Nonempty (g.graph ≃g h.graph)) :
      g.graph.IsBipartite ↔ h.graph.IsBipartite := by
    obtain ⟨e⟩ := iso
    exact SimpleGraph.colorable_congr e
  cases eg : isBipartiteCheck g <;> cases eh : isBipartiteCheck h
  · simp [eg] at bg
    simp [eh] at bh
    simp [decidePair, eg, eh, bg, bh]
  · simp [eg] at bg
    have hyes := bh.mp eh
    have noIso : ¬ Nonempty (g.graph ≃g h.graph) :=
      fun iso => bg ((alike iso).mpr hyes)
    simp [decidePair, eg, eh, hyes, isIsomorphic, noIso]
  · have gyes := bg.mp eg
    simp [eh] at bh
    have noIso : ¬ Nonempty (g.graph ≃g h.graph) :=
      fun iso => bh ((alike iso).mp gyes)
    simp [decidePair, eg, eh, gyes, isIsomorphic, noIso]
  · have gyes := bg.mp eg
    have hyes := bh.mp eh
    have iso := BipartiteCrown.iso_iff_order g.graph h.graph cg ch
      (classicalDegree g dg) (classicalDegree h dh)
      gyes hyes
    simp [decidePair, eg, eh, gyes, isIsomorphic, iso]

theorem decidePair_empty (g h : FiniteGraph)
    [DecidableRel g.graph.Adj] [DecidableRel h.graph.Adj]
    (hg : g.n = 0) (hh : h.n = 0) :
    decidePair (g, h) = some true := by
  simp [decidePair, isBipartiteCheck, hg, hh]

end GraphIsoResearch.BipartitePromiseDecision
