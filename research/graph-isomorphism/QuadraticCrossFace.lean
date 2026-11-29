import CompleteLift
import CrossAlignment
import PendantPaths
import QuadraticMask

/-! Restricting a self-comparison to a specified support face embeds the
original isomorphism decision. The matrix certificate may have nonzero error. -/

namespace GraphIsoResearch.QuadraticCrossFace

open QuadraticDecision QuadraticResidual CrossAlignment PendantPaths
open scoped Classical

def opposite {V : Type*} (u v : V ⊕ V) : Prop :=
  match u, v with
  | .inl _, .inr _ | .inr _, .inl _ => True
  | _, _ => False

private theorem opposite_iff {V : Type*} (F H : SimpleGraph V)
    (f : model F H ≃g model F H) :
    (∀ u, opposite u (f u)) ↔ SwapsSides f := by
  constructor
  · intro h
    constructor
    · intro u
      have hu := h (.inl u)
      cases he : f (.inl u) with
      | inl v => rw [he] at hu; exact (show False from hu).elim
      | inr v => exact ⟨v, rfl⟩
    · intro u
      have hu := h (.inr u)
      cases he : f (.inr u) with
      | inl v => exact ⟨v, rfl⟩
      | inr v => rw [he] at hu; exact (show False from hu).elim
  · rintro ⟨hl, hr⟩ (u | u)
    · obtain ⟨v, hv⟩ := hl u
      rw [hv]
      trivial
    · obtain ⟨v, hv⟩ := hr u
      rw [hv]
      trivial

def commutesWith {k : ℕ} (A : BinaryMatrix k) (Q : MatrixQ k) : Prop :=
  ∀ i j, (∑ u, (if A i u then (1 : ℚ) else 0) * Q u j) =
    ∑ u, Q i u * (if A u j then (1 : ℚ) else 0)

theorem couplingOf_commutes {k : ℕ} (A : BinaryMatrix k) (p : Equiv.Perm (Fin k))
    (hp : ∀ i j, A i j = A (p i) (p j)) : commutesWith A (couplingOf p) := by
  intro i j
  rw [Finset.sum_eq_single (p.symm j)]
  · rw [Finset.sum_eq_single (p i)]
    · simp [couplingOf, hp i (p.symm j)]
    · intro u _ h
      simp [couplingOf, Ne.symm h]
    · simp
  · intro u _ h
    have hu : p u ≠ j := fun e => h (p.eq_symm_apply.mpr e)
    simp [couplingOf, hu]
  · simp

private theorem add_commutation {k : ℕ} (A : BinaryMatrix k) (good : Fin k → Fin k → Prop) :
    (∃ Q, certifies A A Q ∧ commutesWith A Q ∧ ∀ i j, Q i j ≠ 0 → good i j) ↔
      ∃ Q, certifies A A Q ∧ ∀ i j, Q i j ≠ 0 → good i j := by
  constructor
  · rintro ⟨Q, hc, _, hs⟩
    exact ⟨Q, hc, hs⟩
  · intro h
    obtain ⟨p, hs, hp⟩ := (supported_certificate_iff A A good).1 h
    refine ⟨couplingOf p, couplingOf_certifies A A p hp, couplingOf_commutes A p hp, ?_⟩
    intro i j hn
    by_cases e : p i = j
    · simpa only [← e] using hs i
    · simp [couplingOf, e] at hn

def crossCertificate {V : Type*} {k : ℕ} (F H : SimpleGraph V) (e : V ⊕ V ≃ Fin k) : Prop :=
  let A := indexedBits (model F H) e
  ∃ Q, certifies A A Q ∧ commutesWith A Q ∧ ∀ i j, Q i j ≠ 0 → opposite (e.symm i) (e.symm j)

theorem crossCertificate_iff {V : Type*} [Finite V] {k : ℕ} (F H : SimpleGraph V)
    (e : V ⊕ V ≃ Fin k) : crossCertificate F H e ↔ Nonempty (F ≃g H) := by
  unfold crossCertificate
  rw [add_commutation, supported_self_iff, ← swapsSides_iff F H]
  exact exists_congr fun f => opposite_iff F H f

def pathIndices (m : ℕ) : Vertex (Fin m) ≃ Fin (m+(m+m)) :=
  ((Equiv.refl _).sumCongr finSumFinEquiv).trans finSumFinEquiv

def indices (m : ℕ) :
    Vertex (Fin m) ⊕ Vertex (Fin m) ≃ Fin (6*m) :=
  (((pathIndices m).sumCongr (pathIndices m)).trans finSumFinEquiv).trans
    (Equiv.cast (congrArg Fin (by omega)))

def factor {n : ℕ} (G : SimpleGraph (Fin n)) :
    SimpleGraph (Vertex (Fin ((4*(n+1)+3)*2))) :=
  decorate (CompleteLift.query ⟨n,G⟩).graph

theorem factor_order (n : ℕ) : 6*((4*(n+1)+3)*2) = 48*n+84 := by omega

open OMA.S_wpc_graph_isomorphism_in_p

/-- A near-zero coupling supported between the decorated factors decides the
original equal-order input, despite comparing a single graph to itself. -/
theorem restricted_official_iff {n : ℕ} (G H : SimpleGraph (Fin n)) :
    isIsomorphic (⟨n,G⟩, ⟨n,H⟩) = true ↔
      crossCertificate (factor G) (factor H) (indices ((4*(n+1)+3)*2)) := by
  let g : FiniteGraph := ⟨n,G⟩
  let h : FiniteGraph := ⟨n,H⟩
  have eqv : isIsomorphic (g,h) = true ↔
      Nonempty ((CompleteLift.query g).graph ≃g (CompleteLift.query h).graph) := by
    rw [← CompleteLift.query_correct g h]
    exact decide_eq_true_iff
  exact eqv.trans ((decorate_iso_iff (CompleteLift.query g).graph
    (CompleteLift.query h).graph).symm.trans
    (crossCertificate_iff (factor G) (factor H) (indices _)).symm)

end GraphIsoResearch.QuadraticCrossFace
