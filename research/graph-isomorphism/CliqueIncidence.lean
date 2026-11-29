import LiftTriangle
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.EquivFin

namespace GraphIsoResearch.CliqueIncidence

variable {C D R S : Type*}

/-- Record a clique vertex's neighborhood in the outside graph. -/
def signature (G : SimpleGraph (C ⊕ R)) (c : C) : Set R :=
  {r | G.Adj (.inl c) (.inr r)}

/-- Pull back the target signature along the proposed outside bijection. -/
def transported (H : SimpleGraph (D ⊕ S)) (e : R ≃ S) (d : D) : Set R :=
  {r | H.Adj (.inl d) (.inr (e r))}

/-- The prescribed map on the outside has an extension respecting the mark. -/
def Extends (G : SimpleGraph (C ⊕ R)) (H : SimpleGraph (D ⊕ S)) (e : R ≃ S) : Prop :=
  ∃ f : C ≃ D, ∃ iso : G ≃g H, iso.toEquiv = f.sumCongr e

private theorem exists_matching_equiv [Finite C] [Finite D] {L : Type*}
    (σ : C → L) (τ : D → L) :
    (∃ f : C ≃ D, ∀ c, τ (f c) = σ c) ↔
      ∀ t, Nat.card {c // σ c = t} = Nat.card {d // τ d = t} := by
  constructor
  · rintro ⟨f, hf⟩ t
    exact Nat.card_congr (f.subtypeEquiv (fun c => by rw [hf c]))
  · intro h
    classical
    let equiv (t : L) : {c // σ c = t} ≃ {d // τ d = t} := by
      letI := Fintype.ofFinite {c // σ c = t}
      letI := Fintype.ofFinite {d // τ d = t}
      exact Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using h t)
    exact ⟨Equiv.ofFiberEquiv equiv, Equiv.ofFiberEquiv_map equiv⟩

variable (G : SimpleGraph (C ⊕ R)) (H : SimpleGraph (D ⊕ S))

/-- A fixed outside map extends precisely when it preserves the induced outside
graphs and each cross-neighborhood signature has equal multiplicity. -/
theorem extends_iff [Finite C] [Finite D] (e : R ≃ S)
    (gClique : ∀ c c' : C, G.Adj (.inl c) (.inl c') ↔ c ≠ c')
    (hClique : ∀ d d' : D, H.Adj (.inl d) (.inl d') ↔ d ≠ d') :
    Extends G H e ↔
      (∀ r r' : R, H.Adj (.inr (e r)) (.inr (e r')) ↔ G.Adj (.inr r) (.inr r')) ∧
      ∀ t : Set R, Nat.card {c // signature G c = t} =
        Nat.card {d // transported H e d = t} := by
  constructor
  · rintro ⟨f, iso, he⟩
    have preserves (x y : C ⊕ R) :
        H.Adj (f.sumCongr e x) (f.sumCongr e y) ↔ G.Adj x y := by
      rw [← he]
      exact iso.map_rel_iff
    refine ⟨fun r r' => preserves (.inr r) (.inr r'), ?_⟩
    apply (exists_matching_equiv (signature G) (transported H e)).mp
    refine ⟨f, fun c => Set.ext (fun r => ?_)⟩
    exact preserves (.inl c) (.inr r)
  · rintro ⟨outside, counts⟩
    obtain ⟨f, matchSig⟩ :=
      (exists_matching_equiv (signature G) (transported H e)).mpr counts
    have cross (c : C) (r : R) :
        H.Adj (.inl (f c)) (.inr (e r)) ↔ G.Adj (.inl c) (.inr r) := by
      change r ∈ transported H e (f c) ↔ r ∈ signature G c
      rw [matchSig]
    refine ⟨f, ⟨f.sumCongr e, ?_⟩, rfl⟩
    rintro (c | r) (c' | r')
    · change H.Adj (.inl (f c)) (.inl (f c')) ↔ G.Adj (.inl c) (.inl c')
      rw [hClique, gClique, f.injective.ne_iff]
    · exact cross c r'
    · change H.Adj (.inr (e r)) (.inl (f c')) ↔ G.Adj (.inr r) (.inl c')
      rw [H.adj_comm, G.adj_comm]
      exact cross c' r
    · exact outside r r'

/-- Within one marked clique, signature equality is exactly true-twin
equivalence, expressed as equality of closed neighborhoods. -/
theorem signature_eq_iff_true_twins
    (gClique : ∀ c c' : C, G.Adj (.inl c) (.inl c') ↔ c ≠ c') (c c' : C) :
    signature G c = signature G c' ↔
      ∀ x : C ⊕ R, (Sum.inl c = x ∨ G.Adj (.inl c) x) ↔
        (Sum.inl c' = x ∨ G.Adj (.inl c') x) := by
  classical
  constructor
  · intro h x
    cases x with
    | inl d =>
      simp only [Sum.inl.injEq, gClique]
      exact iff_of_true (em _) (em _)
    | inr r =>
      have he := Set.ext_iff.mp h r
      simpa [signature] using he
  · intro h
    apply Set.ext
    intro r
    simpa [signature] using h (.inr r)

section MarkedLift

open CompleteLift LiftCancellation LiftOverlap LiftTriangle
open OMA.S_wpc_graph_isomorphism_in_p

/-- The lifting reduction sends source isomorphisms to isomorphisms fixing
each distinguished padding-clique vertex at its indexed position. -/
theorem marked_query_iff {n : ℕ} (G H : SimpleGraph (Fin n)) :
    Nonempty (G ≃g H) ↔ ∃ f : (query ⟨n,G⟩).graph ≃g (query ⟨n,H⟩).graph,
      ∀ i, f (query_clique ⟨n,G⟩ i) = query_clique ⟨n,H⟩ i := by
  let qG : (query ⟨n,G⟩).graph ≃g embed G := SimpleGraph.Iso.comap _ _
  let qH : (query ⟨n,H⟩).graph ≃g embed H := SimpleGraph.Iso.comap _ _
  constructor
  · rintro ⟨f⟩
    let cG : inputCone G ≃g GraphCone.cone G := SimpleGraph.Iso.comap _ _
    let cH : inputCone H ≃g GraphCone.cone H := SimpleGraph.Iso.comap _ _
    let coneIso := cG.trans ((GraphCone.coneIso f).trans cH.symm)
    let padIso : paddedCone (inputCone G) (3*(n+1)+2) ≃g
        paddedCone (inputCone H) (3*(n+1)+2) :=
      SimpleGraph.Iso.sumCongr (GraphCone.coneIso coneIso) SimpleGraph.Iso.refl
    let sign := (signIso (inputCone G)).trans (padIso.trans (signIso (inputCone H)).symm)
    refine ⟨qG.trans ((liftIso sign).trans qH.symm), fun i => ?_⟩
    let j : Fin (3*(n+1)+2) := finCongr (show 3*n+5 = 3*(n+1)+2 by omega) i
    change qH.symm (liftIso sign (qG (qG.symm (indexEquiv n (.inr j), false)))) =
      qH.symm (indexEquiv n (.inr j), false)
    rw [qG.apply_symm_apply]
    congr 1
    change (indexEquiv n (padIso ((indexEquiv n).symm (indexEquiv n (.inr j)))), false) = _
    rw [Equiv.symm_apply_apply]
    rfl
  · rintro ⟨f, _⟩
    exact (embed_iso_iff G H).mp ⟨qG.symm.trans (f.trans qH)⟩

end MarkedLift

end GraphIsoResearch.CliqueIncidence
