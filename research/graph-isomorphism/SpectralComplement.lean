import SpectralGadget

/-! Zero-sum modes furnish two independently large eigenspaces after a complement and join. -/

namespace GraphIsomorphismResearch.SpectralComplement

open GraphIsoResearch.SpectralJoin (join)
open SpectralGadget (Vertex gadget mode sum_mode adjAction adjMatrix_mulVecLin_apply
  joinMode_mem_ker joinMode_linearIndependent)
open scoped BigOperators

variable {V : Type}

/-- A zero-sum vector in the adjacency kernel has eigenvalue minus one for the complement. -/
theorem complement_action [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℚ}
    (hSum : (∑ v, x v) = 0) (hKer : (G.adjMatrix ℚ).mulVecLin x = 0) (u : V) :
    adjAction Gᶜ x u = -x u := by
  have hMat : 1 + G.adjMatrix ℚ + Gᶜ.adjMatrix ℚ = Matrix.of 1 := by
    rw [← SimpleGraph.compl_adjMatrix_eq_adjMatrix_compl]
    exact G.one_add_adjMatrix_add_compl_adjMatrix_eq_of_one ℚ
  have h := congrArg (fun M : Matrix V V ℚ => M.mulVecLin x u) hMat
  simp only [Matrix.mulVecLin_add, LinearMap.add_apply, Pi.add_apply, Matrix.mulVecLin_one,
    LinearMap.id_apply, hKer, add_zero, adjMatrix_mulVecLin_apply] at h
  have hOne : (Matrix.of (1 : V → V → ℚ)).mulVecLin x u = 0 := by
    simpa [Matrix.mulVec, dotProduct] using hSum
  rw [hOne] at h
  exact eq_neg_of_add_eq_zero_right h

/-- A join preserves the action on the left factor for a left-supported vector of sum zero. -/
theorem adjAction_join_left [Fintype V] {W : Type} [Fintype W] (G : SimpleGraph V)
    (K : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel K.Adj] {x : V → ℚ}
    (hSum : (∑ v, x v) = 0) (u : V ⊕ W) :
    adjAction (join G K) (Sum.elim x (fun _ => 0)) u =
      Sum.elim (adjAction G x) (fun _ => 0) u := by
  unfold adjAction
  rw [Fintype.sum_sum_type]
  have rightSum :
      (∑ b : W, if (join G K).Adj u (.inr b)
        then (Sum.elim x (fun _ => 0)) (.inr b) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro b _
    split <;> rfl
  rw [rightSum, add_zero]
  cases u with
  | inl a => rfl
  | inr a =>
      calc
        _ = ∑ b, x b := by
          apply Finset.sum_congr rfl
          intro b _
          rw [if_pos (show (join G K).Adj (.inr a) (.inl b) from True.intro)]
          rfl
        _ = 0 := hSum

/-- The double join has separate mode families at eigenvalues minus one and zero. -/
def doubleJoin (G : SimpleGraph V) (s t : ℕ) : SimpleGraph ((V ⊕ Vertex s) ⊕ Vertex t) :=
  join (join G (gadget s))ᶜ (gadget t)

instance [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (s t : ℕ) :
    DecidableRel (doubleJoin G s t).Adj :=
  GraphIsoResearch.SpectralJoin.instDecidableRelSumAdjJoin (join G (gadget s))ᶜ (gadget t)

/-- Extend the inner mode by zero through both joins. -/
def negativeMode {s t : ℕ} (k : Fin s) : (V ⊕ Vertex s) ⊕ Vertex t → ℚ :=
  Sum.elim (Sum.elim (fun _ => 0) (mode k)) (fun _ => 0)

theorem negativeMode_mem_ker [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {s t : ℕ} (k : Fin s) :
    negativeMode (V := V) (t := t) k ∈
      LinearMap.ker (((doubleJoin G s t).adjMatrix ℚ).mulVecLin + LinearMap.id) := by
  let x : V ⊕ Vertex s → ℚ := Sum.elim (fun _ => 0) (mode k)
  have hSum : (∑ v, x v) = 0 := by
    rw [Fintype.sum_sum_type]
    change (∑ _ : V, (0 : ℚ)) + (∑ v, mode k v) = 0
    simp only [Finset.sum_const_zero, zero_add, sum_mode]
  have hKer : ((join G (gadget s)).adjMatrix ℚ).mulVecLin x = 0 :=
    LinearMap.mem_ker.mp (joinMode_mem_ker G k)
  rw [LinearMap.mem_ker]
  funext u
  simp only [LinearMap.add_apply, Pi.add_apply, LinearMap.id_apply, Pi.zero_apply,
    adjMatrix_mulVecLin_apply]
  change adjAction (doubleJoin G s t) (Sum.elim x (fun _ => 0)) u +
    (Sum.elim x (fun _ => 0)) u = 0
  unfold doubleJoin
  rw [adjAction_join_left _ _ hSum]
  cases u with
  | inl a =>
      change adjAction (join G (gadget s))ᶜ x a + x a = 0
      rw [complement_action hSum hKer]
      exact neg_add_cancel _
  | inr a => exact zero_add (0 : ℚ)

theorem negativeMode_linearIndependent {s t : ℕ} :
    LinearIndependent ℚ (fun k : Fin s => negativeMode (V := V) (t := t) k) := by
  rw [Fintype.linearIndependent_iff]
  intro c h k
  apply (Fintype.linearIndependent_iff.mp (joinMode_linearIndependent V)) c _ k
  funext u
  have hu := congrFun h (Sum.inl u)
  simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, negativeMode, Sum.elim_inl] using hu

theorem zeroMode_mem_ker [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {s t : ℕ} (k : Fin t) :
    Sum.elim (fun _ => 0) (mode k) ∈
      LinearMap.ker (((doubleJoin G s t).adjMatrix ℚ).mulVecLin) :=
  joinMode_mem_ker (join G (gadget s))ᶜ k

end GraphIsomorphismResearch.SpectralComplement
