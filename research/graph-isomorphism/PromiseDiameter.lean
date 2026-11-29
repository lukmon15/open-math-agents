import OMAReductions.R_wpc_graph_isomorphism_in_p_R1
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic

/-! The diameter condition in the half-order regular promise is redundant. -/
namespace GraphIsoResearch.PromiseDiameter

open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private def closed (u : V) : Finset V := insert u (G.neighborFinset u)

private lemma closed_card (u : V) : (closed G u).card = G.degree u + 1 := by
  have h : u ∉ G.neighborFinset u := by simp
  rw [closed, Finset.card_insert_of_notMem h, G.card_neighborFinset_eq_degree]

private lemma closed_mem (u v : V) : v ∈ closed G u ↔ v = u ∨ G.Adj u v := by
  simp [closed]

theorem walk_le_three (hconn : G.Connected)
    (hreg : ∀ u, 2 * (Nat.card (G.neighborSet u) + 1) = Fintype.card V)
    (u v : V) : ∃ p : G.Walk u v, p.length ≤ 3 := by
  by_cases huv : u = v
  · subst v
    exact ⟨.nil, by simp⟩
  by_cases ha : G.Adj u v
  · exact ⟨.cons ha .nil, by simp⟩
  by_cases hm : ∃ w, G.Adj u w ∧ G.Adj w v
  · obtain ⟨w, h₁,h₂⟩ := hm
    exact ⟨.cons h₁ (.cons h₂ .nil), by simp⟩
  have hc (x : V) : 2 * (G.degree x + 1) = Fintype.card V := by
    simpa [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree] using hreg x
  have hdis : Disjoint (closed G u) (closed G v) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rw [closed_mem] at hx hy
    rcases hx with rfl | hx <;> rcases hy with he | hy
    · exact huv he
    · exact ha hy.symm
    · subst x; exact ha hx
    · exact hm ⟨x, hx, hy.symm⟩
  have hunion : closed G u ∪ closed G v = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hdis, closed_card, closed_card]
    have hu := hc u
    have hv := hc v
    omega
  have hvnot : v ∉ closed G u := by
    intro hv
    have := Finset.disjoint_left.mp hdis hv
    exact this (by simp [closed])
  by_cases hcross : ∃ x ∈ closed G u, ∃ y ∈ closed G v, G.Adj x y
  · obtain ⟨x,hx,y,hy,hxy⟩ := hcross
    rw [closed_mem] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact ⟨.cons hxy .nil, by simp⟩
    · exact ⟨.cons hxy (.cons hy.symm .nil), by simp⟩
    · exact ⟨.cons hx (.cons hxy .nil), by simp⟩
    · exact ⟨.cons hx (.cons hxy (.cons hy.symm .nil)), by simp⟩
  · have hstay : ∀ {x y}, G.Adj x y → x ∈ closed G u → y ∈ closed G u := by
      intro x y hxy hx
      by_contra hy
      have hyv : y ∈ closed G v := by
        have : y ∈ closed G u ∪ closed G v := by rw [hunion]; simp
        exact (Finset.mem_union.mp this).resolve_left hy
      exact hcross ⟨x,hx,y,hyv,hxy⟩
    have hwalk : ∀ {x y}, G.Walk x y → x ∈ closed G u → y ∈ closed G u := by
      intro x y p
      induction p with
      | nil => exact id
      | cons hxy p ih => exact fun hx => ih (hstay hxy hx)
    obtain ⟨p⟩ := hconn u v
    exact (hvnot (hwalk p (by simp [closed]))).elim

open OMA.S_wpc_graph_isomorphism_in_p

/-- The exact H2 premise with the implied walk hypotheses removed. -/
def SimplifiedH2 : Prop :=
  ∃ a : FiniteGraph × FiniteGraph → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime encodeGraphPair encodeBool a) ∧
    ∀ g h : FiniteGraph,
      g.graph.Connected → h.graph.Connected →
      (∀ u, 2 * (Nat.card (g.graph.neighborSet u) + 1) = g.n) →
      (∀ u, 2 * (Nat.card (h.graph.neighborSet u) + 1) = h.n) →
      a (g,h) = isIsomorphic (g,h)

theorem h2_iff_simplified : OMA.R_wpc_graph_isomorphism_in_p_R1.H2 ↔ SimplifiedH2 := by
  classical
  constructor
  · rintro ⟨a, ht, hc⟩
    refine ⟨a, ht, ?_⟩
    intro g h hg hh hgr hhr
    apply hc g h hg hh hgr hhr
    · intro u v
      apply walk_le_three g.graph hg _ u v
      simpa using hgr
    · intro u v
      apply walk_le_three h.graph hh _ u v
      simpa using hhr
  · rintro ⟨a, ht, hc⟩
    refine ⟨a, ht, ?_⟩
    intro g h hg hh hgr hhr _ _
    exact hc g h hg hh hgr hhr

end GraphIsoResearch.PromiseDiameter
