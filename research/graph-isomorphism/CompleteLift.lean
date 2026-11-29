import Encoding
import LiftAlignment
import LiftCancellation
import LiftGeometry
import LiftParityIso

/-! Arbitrary nonempty graphs embed into uncolored connected regular two-sheet
lifts of complete graphs. The number of lift vertices is linear in the input order. -/

namespace GraphIsoResearch.CompleteLift

open LiftCancellation LiftOverlap LiftGeometry
open scoped Classical

def encode {n : ℕ} (G : SimpleGraph (Fin (n+1))) := lift (signGraph G)

theorem encode_order (n : ℕ) :
    Fintype.card (Fin (4*(n+1)+3) × Bool) = 8*(n+1)+6 := by
  simp
  omega

private theorem signBound {n : ℕ} (G : SimpleGraph (Fin (n+1))) [DecidableRel (signGraph G).Adj]
    (u : Fin (4*(n+1)+3)) : (signGraph G).degree u ≤ n+1 := by
  convert! sign_degree_le G u using 1
  congr 1
  apply Subsingleton.elim

theorem encode_iso_iff {n m : ℕ} (G : SimpleGraph (Fin (n+1))) (H : SimpleGraph (Fin (m+1))) :
    Nonempty (encode G ≃g encode H) ↔ Nonempty (G ≃g H) := by
  by_cases h : n = m
  · subst m
    classical
    exact (lift_iso_iff (signBound G) (signBound H) (by omega)).trans
      (sign_iso_iff G H)
  · constructor
    · rintro ⟨f⟩
      have hc := Fintype.card_congr f.toEquiv
      rw [encode_order, encode_order] at hc
      omega
    · rintro ⟨f⟩
      have hc := Fintype.card_congr f.toEquiv
      simp at hc
      contradiction

theorem encode_connected {n : ℕ} (G : SimpleGraph (Fin (n+1))) : (encode G).Connected := by
  classical
  obtain ⟨x, y, edge⟩ := sign_has_edge G
  exact lift_connected _ (signBound G) (by omega) edge

theorem encode_degree {n : ℕ} (G : SimpleGraph (Fin (n+1))) (u : Fin (4*(n+1)+3) × Bool) :
    (encode G).degree u = 4*(n+1)+2 := by
  classical
  unfold encode
  convert! lift_degree (signGraph G) u using 1
  congr 1
  apply Subsingleton.elim

theorem encode_walk_length {n : ℕ} (G : SimpleGraph (Fin (n+1))) (u v : Fin (4*(n+1)+3) × Bool) :
    ∃ p : (encode G).Walk u v, p.length ≤ 3 := by
  classical
  obtain ⟨x, y, edge⟩ := sign_has_edge G
  exact lift_walk_length_le_three _ (signBound G) (by omega) edge u v

/-- A polynomial number of parity checks verifies each proposed permutation.
Finding a permutation that passes is equivalent to the original graph question. -/
theorem iso_iff_passing_alignment {n : ℕ} (G H : SimpleGraph (Fin (n+1)))
    [DecidableRel G.Adj] [DecidableRel H.Adj] (root : Fin (4*(n+1)+3)) :
    Nonempty (G ≃g H) ↔ ∃ p, LiftParity.check
      (fun i j => decide ((signGraph G).Adj i j))
      (fun i j => decide ((signGraph H).Adj i j)) p root = true := by
  constructor
  · intro h
    obtain ⟨e⟩ := (sign_iso_iff G H).2 h
    refine ⟨e.toEquiv, (LiftParity.check_eq_true_iff_lift_iso _ _ _ _).2 ?_⟩
    exact ⟨liftIso e, fun _ => rfl⟩
  · rintro ⟨p, hp⟩
    obtain ⟨f, _⟩ := (LiftParity.check_eq_true_iff_lift_iso _ _ _ _).1 hp
    exact (encode_iso_iff G H).1 ⟨f⟩

/-- One extra cone gives a uniform embedding including order zero. -/
def inputCone {n : ℕ} (G : SimpleGraph (Fin n)) : SimpleGraph (Fin (n+1)) :=
  (GraphCone.cone G).comap (finSuccEquiv n)

def embed {n : ℕ} (G : SimpleGraph (Fin n)) := encode (inputCone G)

theorem embed_iso_iff {n m : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)) :
    Nonempty (embed G ≃g embed H) ↔ Nonempty (G ≃g H) := by
  let g : inputCone G ≃g GraphCone.cone G := SimpleGraph.Iso.comap _ _
  let h : inputCone H ≃g GraphCone.cone H := SimpleGraph.Iso.comap _ _
  rw [embed, embed, encode_iso_iff, ← GraphCone.cone_iso_iff G H]
  exact ⟨fun ⟨f⟩ => ⟨g.symm.trans (f.trans h)⟩, fun ⟨f⟩ => ⟨g.trans (f.trans h.symm)⟩⟩

open OMA.S_wpc_graph_isomorphism_in_p

/-- Flatten the two sheets into the exact vertex type expected by the decision problem. -/
def enumerate (n : ℕ) : Fin (4*(n+1)+3) × Bool ≃ Fin ((4*(n+1)+3)*2) :=
  ((Equiv.refl _).prodCongr finTwoEquiv.symm).trans finProdFinEquiv

def query (G : FiniteGraph) : FiniteGraph :=
  ⟨(4*(G.n+1)+3)*2, (embed G.graph).comap (enumerate G.n).symm⟩

theorem query_correct (G H : FiniteGraph) :
    isIsomorphic (query G, query H) = isIsomorphic (G, H) := by
  let g : (query G).graph ≃g embed G.graph := SimpleGraph.Iso.comap _ _
  let h : (query H).graph ≃g embed H.graph := SimpleGraph.Iso.comap _ _
  have eqv : Nonempty ((query G).graph ≃g (query H).graph) ↔ Nonempty (G.graph ≃g H.graph) :=
    (show Nonempty ((query G).graph ≃g (query H).graph) ↔ Nonempty (embed G.graph ≃g embed H.graph)
      from ⟨fun ⟨f⟩ => ⟨g.symm.trans (f.trans h)⟩, fun ⟨f⟩ => ⟨g.trans (f.trans h.symm)⟩⟩).trans
      (embed_iso_iff _ _)
  simpa only [isIsomorphic] using decide_eq_decide.mpr eqv

end GraphIsoResearch.CompleteLift
