import QuadraticResidual
import QuadraticMatching
import Encoding

/-! A doubly stochastic matrix with sufficiently small quadratic mismatch
certifies isomorphism, and an isomorphism provides a certificate with zero error. -/

namespace GraphIsoResearch.QuadraticDecision

open QuadraticResidual QuadraticMatching

variable {n : ℕ}

def couplingOf (p : Equiv.Perm (Fin n)) : MatrixQ n :=
  fun i k => if p i = k then 1 else 0

theorem residual_couplingOf (A B : BinaryMatrix n) (p : Equiv.Perm (Fin n)) (i j : Fin n) :
    residual A B (couplingOf p) i j = (if A i j = B (p i) (p j) then 0 else 1) := by
  unfold QuadraticResidual.residual
  rw [Finset.sum_eq_single (p i)]
  · rw [Finset.sum_eq_single (p j)]
    · simp [couplingOf]
    · intro k _ hk
      simp [couplingOf, Ne.symm hk]
    · simp
  · intro k _ hk
    simp [couplingOf, Ne.symm hk]
  · simp

def certifies (A B : BinaryMatrix n) (Q : MatrixQ n) : Prop :=
  (∀ i k, 0 ≤ Q i k) ∧ (∀ i, ∑ k, Q i k = 1) ∧ (∀ k, ∑ i, Q i k = 1) ∧
    ∀ i j, residual A B Q i j < ((n : ℚ)^2)⁻¹ * ((n : ℚ)^2)⁻¹

theorem couplingOf_certifies (A B : BinaryMatrix n) (p : Equiv.Perm (Fin n))
    (hp : ∀ i j, A i j = B (p i) (p j)) : certifies A B (couplingOf p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    simp only [couplingOf]
    split <;> norm_num
  · intro i
    simp [couplingOf]
  · intro j
    simp [couplingOf, ← p.eq_symm_apply]
  · intro i j
    have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
    rw [residual_couplingOf, if_pos (hp i j)]
    positivity

theorem certificate_iff (A B : BinaryMatrix n) :
    (∃ Q, certifies A B Q) ↔ ∃ p : Equiv.Perm (Fin n), ∀ i j, A i j = B (p i) (p j) := by
  constructor
  · rintro ⟨Q, hQ, hr, hc, he⟩
    obtain ⟨p, hp⟩ := exists_perm_ge_inv_sq Q hQ hr hc
    exact ⟨p, exact_of_residual_lt A B Q p _ (by positivity) hQ hp he⟩
  · rintro ⟨p, hp⟩
    exact ⟨couplingOf p, couplingOf_certifies A B p hp⟩

open OMA.S_wpc_graph_isomorphism_in_p

/-- On inputs of a common order, the official Boolean predicate is exactly
strict inverse-polynomial feasibility of the rational quadratic constraints. -/
theorem official_iff (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    isIsomorphic (⟨n, G⟩, ⟨n, H⟩) = true ↔
      ∃ Q, certifies (fun i j => decide (G.Adj i j)) (fun k l => decide (H.Adj k l)) Q := by
  classical
  rw [certificate_iff, isIsomorphic, decide_eq_true_eq]
  constructor
  · rintro ⟨f⟩
    exact ⟨f.toEquiv, fun i j => decide_eq_decide.mpr f.map_rel_iff.symm⟩
  · rintro ⟨p, hp⟩
    exact ⟨{ toEquiv := p, map_rel_iff' := fun {i j} => (decide_eq_decide.mp (hp i j)).symm }⟩

end GraphIsoResearch.QuadraticDecision
