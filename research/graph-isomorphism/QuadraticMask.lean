import QuadraticDecision

/-! Rounding preserves any prescribed set of allowed vertex matches. -/

namespace GraphIsoResearch.QuadraticDecision

open QuadraticMatching QuadraticResidual

variable {n : ℕ}

theorem supported_certificate_iff (A B : BinaryMatrix n) (allowed : Fin n → Fin n → Prop) :
    (∃ Q, certifies A B Q ∧ ∀ i k, Q i k ≠ 0 → allowed i k) ↔
      ∃ p : Equiv.Perm (Fin n), (∀ i, allowed i (p i)) ∧ ∀ i j, A i j = B (p i) (p j) := by
  constructor
  · rintro ⟨Q, ⟨hQ, hr, hc, he⟩, hs⟩
    obtain ⟨p, hp⟩ := exists_perm_ge_inv_sq Q hQ hr hc
    refine ⟨p, ?_, exact_of_residual_lt A B Q p _ (by positivity) hQ hp he⟩
    intro i
    have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
    have hfloor : 0 < ((n : ℚ)^2)⁻¹ := by positivity
    exact hs i _ (ne_of_gt (hfloor.trans_le (hp i)))
  · rintro ⟨p, hs, hp⟩
    refine ⟨couplingOf p, couplingOf_certifies A B p hp, ?_⟩
    intro i k h
    by_cases e : p i = k
    · simpa only [← e] using hs i
    · simp [couplingOf, e] at h

def indexedBits {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin n) :
    BinaryMatrix n := fun i j => decide (G.Adj (e.symm i) (e.symm j))

/-- Matrix feasibility describes graph automorphisms with arbitrary vertex-image
restrictions. The numbering can be chosen once for the whole graph. -/
theorem supported_self_iff {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : V ≃ Fin n) (allowed : V → V → Prop) :
    (∃ Q, certifies (indexedBits G e) (indexedBits G e) Q ∧
      ∀ i k, Q i k ≠ 0 → allowed (e.symm i) (e.symm k)) ↔
      ∃ f : G ≃g G, ∀ u, allowed u (f u) := by
  rw [supported_certificate_iff]
  constructor
  · rintro ⟨p, hs, hp⟩
    let f : G ≃g G := {
      toEquiv := e.trans (p.trans e.symm)
      map_rel_iff' := by
        intro u v
        have h := decide_eq_decide.mp (hp (e u) (e v))
        simpa [indexedBits] using h.symm }
    exact ⟨f, fun u => by simpa [f] using hs (e u)⟩
  · rintro ⟨f, hf⟩
    let p := e.symm.trans (f.toEquiv.trans e)
    refine ⟨p, ?_, ?_⟩
    · intro i
      simpa [p] using hf (e.symm i)
    · intro i j
      simp [p, indexedBits, f.map_rel_iff]

end GraphIsoResearch.QuadraticDecision
