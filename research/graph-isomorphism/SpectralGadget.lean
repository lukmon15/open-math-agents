import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import SpectralJoin
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic

namespace GraphIsomorphismResearch.SpectralGadget

open scoped BigOperators

/-- Each spine position has seven vertices. The final two vertices mark its first end. -/
abbrev Vertex (t : ℕ) := (Fin t × Fin 7) ⊕ Fin 2

private def localEdges : List (Fin 7 × Fin 7) :=
  [(0, 1), (0, 2), (2, 3), (3, 4), (4, 5), (5, 6)]

private def localAdj (a b : Fin 7) : Prop :=
  (min a b, max a b) ∈ localEdges

private instance : DecidableRel localAdj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∈ localEdges))

private def spineAdj {t : ℕ} (a b : Fin t) : Prop :=
  a.val + 1 = b.val ∨ b.val + 1 = a.val

private def markerAdj {t : ℕ} (a : Fin t × Fin 7) (b : Fin 2) : Prop :=
  a.1.val = 0 ∧ a.2 = 0 ∧ b.val = 0

/-- The spine path with pendant paths of lengths one and five at each spine vertex,
and a pendant path of length two at the first spine vertex. -/
def gadgetAdj {t : ℕ} : Vertex t → Vertex t → Prop
  | .inl a, .inl b =>
      if a.1 = b.1 then localAdj a.2 b.2
      else a.2 = 0 ∧ b.2 = 0 ∧ spineAdj a.1 b.1
  | .inl a, .inr b => markerAdj a b
  | .inr a, .inl b => markerAdj b a
  | .inr a, .inr b => a ≠ b

instance {t : ℕ} : DecidableRel (@gadgetAdj t) := by
  intro a b
  cases a <;> cases b <;> unfold gadgetAdj spineAdj markerAdj <;> infer_instance

def gadget (t : ℕ) : SimpleGraph (Vertex t) where
  Adj := gadgetAdj
  symm := ⟨by
    intro a b
    cases a <;> cases b
    · simp [gadgetAdj, eq_comm, localAdj, min_comm, max_comm, spineAdj, or_comm, and_comm,
        and_left_comm, and_assoc]
    · exact id
    · exact id
    · exact Ne.symm⟩
  loopless := ⟨by
    intro a
    cases a with
    | inl a =>
        have h : ∀ b : Fin 7, ¬ localAdj b b := by decide
        simpa [gadgetAdj] using h a.2
    | inr a => simp [gadgetAdj]⟩

/-- The adjacency matrix action, expressed as a sum over a row. -/
def adjAction {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → ℚ) (u : V) : ℚ :=
  ∑ v, if G.Adj u v then x v else 0

instance {t : ℕ} : DecidableRel (gadget t).Adj :=
  inferInstanceAs (DecidableRel (@gadgetAdj t))

private def localMode : Fin 7 → ℚ := ![0, -1, 1, 0, -1, 0, 1]

/-- One vector supported at the four alternating vertices in a spine module. -/
def mode {t : ℕ} (k : Fin t) : Vertex t → ℚ
  | .inl a => if a.1 = k then localMode a.2 else 0
  | .inr _ => 0

private theorem localAction_zero (i : Fin 7) :
    (∑ j, if localAdj i j then localMode j else 0) = 0 := by
  have h : ∀ i : Fin 7, (∑ j, if localAdj i j then localMode j else 0) = 0 := by decide +kernel
  exact h i

theorem sum_mode {t : ℕ} (k : Fin t) : (∑ a, mode k a) = 0 := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h : ∀ i : Fin t, (∑ j : Fin 7, mode k (.inl (i, j))) =
      if i = k then ∑ j, localMode j else 0 := by
    intro i
    by_cases hi : i = k <;> simp [mode, hi]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hsum : (∑ j, localMode j) = 0 := by decide +kernel
  simp [mode, hsum]

theorem adjAction_mode {t : ℕ} (k : Fin t) (u : Vertex t) :
    adjAction (gadget t) (mode k) u = 0 := by
  unfold adjAction
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hm (i : Fin t) :
      (∑ j : Fin 7, if (gadget t).Adj u (.inl (i, j)) then mode k (.inl (i, j)) else 0) =
        if i = k then ∑ j : Fin 7, if gadgetAdj u (.inl (k, j)) then localMode j else 0 else 0 := by
    by_cases hi : i = k
    · subst i
      simp [gadget, mode]
    · simp [mode, hi]
  simp_rw [hm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, mode, ite_self,
    Finset.sum_const_zero, add_zero]
  cases u with
  | inr u =>
      change (∑ j : Fin 7, if gadgetAdj (.inr u) (.inl (k, j)) then localMode j else 0) = 0
      apply Finset.sum_eq_zero
      intro j _
      split
      · rename_i h
        change k.val = 0 ∧ j = 0 ∧ u.val = 0 at h
        rw [h.2.1]
        rfl
      · rfl
  | inl u =>
      by_cases hk : u.1 = k
      · simpa [gadgetAdj, hk] using localAction_zero u.2
      · apply Finset.sum_eq_zero
        intro j _
        by_cases h : u.2 = 0 ∧ j = 0 ∧ spineAdj u.1 k
        · have hadj : gadgetAdj (.inl u) (.inl (k, j)) := by simpa [gadgetAdj, hk] using h
          rw [if_pos hadj, h.2.1]
          rfl
        · have hadj : ¬ gadgetAdj (.inl u) (.inl (k, j)) := by simpa [gadgetAdj, hk] using h
          rw [if_neg hadj]

open GraphIsoResearch.SpectralJoin (join)

theorem adjAction_join_mode {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ} (k : Fin t) (u : V ⊕ Vertex t) :
    adjAction (join G (gadget t)) (Sum.elim (fun _ => 0) (mode k)) u = 0 := by
  unfold adjAction
  rw [Fintype.sum_sum_type]
  have leftSum :
      (∑ a : V, if (join G (gadget t)).Adj u (.inl a)
        then (Sum.elim (fun _ => 0) (mode k)) (.inl a) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    split <;> rfl
  rw [leftSum, zero_add]
  cases u with
  | inl a =>
      calc
        _ = ∑ b, mode k b := by
          apply Finset.sum_congr rfl
          intro b _
          rw [if_pos (show (join G (gadget t)).Adj (.inl a) (.inr b) from True.intro)]
          rfl
        _ = 0 := sum_mode k
  | inr a => exact adjAction_mode k a

theorem adjMatrix_mulVecLin_apply {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → ℚ) (u : V) :
    (G.adjMatrix ℚ).mulVecLin x u = adjAction G x u := by
  simp [Matrix.mulVec, dotProduct, adjAction, ite_mul]

theorem joinMode_mem_ker {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ} (k : Fin t) :
    (Sum.elim (fun _ => 0) (mode k)) ∈
      LinearMap.ker (((join G (gadget t)).adjMatrix ℚ).mulVecLin) := by
  rw [LinearMap.mem_ker]
  funext u
  rw [adjMatrix_mulVecLin_apply]
  exact adjAction_join_mode G k u

theorem joinMode_linearIndependent (V : Type) {t : ℕ} :
    LinearIndependent ℚ (fun k : Fin t => (Sum.elim (fun _ : V => 0) (mode k))) := by
  rw [Fintype.linearIndependent_iff]
  intro c h k
  have hx := congrFun h (Sum.inr (Sum.inl (k, 2)))
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Sum.elim_inr, mode, smul_eq_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at hx
  have hlocal : localMode 2 = 1 := rfl
  simpa [hlocal] using hx

end GraphIsomorphismResearch.SpectralGadget
