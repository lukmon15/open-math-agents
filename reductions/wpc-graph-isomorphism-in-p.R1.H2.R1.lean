import OMAReductions.R_wpc_graph_isomorphism_in_p_R1
import Mathlib.Combinatorics.SimpleGraph.Clique

-- Reduction of the half-regular graph-isomorphism promise by triangle status.

namespace OMA.R_wpc_graph_isomorphism_in_p_R1_H2_R1

open OMA.S_wpc_graph_isomorphism_in_p

/-- Decide isomorphism on pairs satisfying the connected half-regular promise
when both graphs are triangle-free. -/
def H1 : Prop :=
  ∃ a : FiniteGraph × FiniteGraph → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime encodeGraphPair encodeBool a) ∧
    ∀ g h : FiniteGraph, g.graph.Connected → h.graph.Connected →
      (∀ u, 2 * (Nat.card (g.graph.neighborSet u) + 1) = g.n) →
      (∀ v, 2 * (Nat.card (h.graph.neighborSet v) + 1) = h.n) →
      g.graph.CliqueFree 3 → h.graph.CliqueFree 3 → a (g,h) = isIsomorphic (g,h)

/-- Decide isomorphism on promised pairs when both graphs contain triangles. -/
def H2 : Prop :=
  ∃ a : FiniteGraph × FiniteGraph → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime encodeGraphPair encodeBool a) ∧
    ∀ g h : FiniteGraph, g.graph.Connected → h.graph.Connected →
      (∀ u, 2 * (Nat.card (g.graph.neighborSet u) + 1) = g.n) →
      (∀ v, 2 * (Nat.card (h.graph.neighborSet v) + 1) = h.n) →
      (∀ u v, ∃ p : g.graph.Walk u v, p.length ≤ 3) →
      (∀ u v, ∃ p : h.graph.Walk u v, p.length ≤ 3) →
      ¬ g.graph.CliqueFree 3 → ¬ h.graph.CliqueFree 3 → a (g,h) = isIsomorphic (g,h)

/-- A polynomial-time triangle classifier and a polynomial-time dispatcher
for any two polynomial-time branch tests. Mixed triangle status is rejected. -/
def H3 : Prop :=
  ∃ q : FiniteGraph → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime encodeGraph encodeBool q) ∧
    (∀ g, q g = true ↔ g.graph.CliqueFree 3) ∧
    ∀ a b : FiniteGraph × FiniteGraph → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime encodeGraphPair encodeBool a) →
      Nonempty (Turing.TM2ComputableInPolyTime encodeGraphPair encodeBool b) →
      Nonempty (Turing.TM2ComputableInPolyTime encodeGraphPair encodeBool
        (fun p => if q p.1 then (if q p.2 then a p else false)
                  else (if q p.2 then false else b p)))

theorem main : H1 → H2 → H3 → OMA.R_wpc_graph_isomorphism_in_p_R1.H2 := by
  classical
  rintro ⟨a, atime, acorrect⟩ ⟨b, btime, bcorrect⟩ ⟨q, _, qcorrect, dispatch⟩
  refine ⟨(fun p => if q p.1 then (if q p.2 then a p else false)
                    else (if q p.2 then false else b p)), dispatch a b atime btime, ?_⟩
  intro g h gc hc gr hr gw hw
  have invariant (e : g.graph ≃g h.graph) : g.graph.CliqueFree 3 ↔ h.graph.CliqueFree 3 :=
    ⟨fun hg => hg.comap e.isContained', fun hh => hh.comap e.isContained⟩
  cases qg : q g <;> cases qh : q h
  · have ng : ¬ g.graph.CliqueFree 3 := by
      intro hg
      have := (qcorrect g).mpr hg
      simp [qg] at this
    have nh : ¬ h.graph.CliqueFree 3 := by
      intro hh
      have := (qcorrect h).mpr hh
      simp [qh] at this
    simpa [qg, qh] using bcorrect g h gc hc gr hr gw hw ng nh
  · have ng : ¬ g.graph.CliqueFree 3 := by
      intro hg
      have := (qcorrect g).mpr hg
      simp [qg] at this
    have hh : h.graph.CliqueFree 3 := (qcorrect h).mp qh
    have noiso : ¬ Nonempty (g.graph ≃g h.graph) := by
      rintro ⟨e⟩
      exact ng ((invariant e).mpr hh)
    simp [qg, qh, isIsomorphic, noiso]
  · have hg : g.graph.CliqueFree 3 := (qcorrect g).mp qg
    have nh : ¬ h.graph.CliqueFree 3 := by
      intro hh
      have := (qcorrect h).mpr hh
      simp [qh] at this
    have noiso : ¬ Nonempty (g.graph ≃g h.graph) := by
      rintro ⟨e⟩
      exact nh ((invariant e).mp hg)
    simp [qg, qh, isIsomorphic, noiso]
  · have hg : g.graph.CliqueFree 3 := (qcorrect g).mp qg
    have hh : h.graph.CliqueFree 3 := (qcorrect h).mp qh
    simpa [qg, qh] using acorrect g h gc hc gr hr hg hh

end OMA.R_wpc_graph_isomorphism_in_p_R1_H2_R1
