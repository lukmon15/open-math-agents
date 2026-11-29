import ExteriorInflation
import SparseExteriorPadding

namespace GraphIsoResearch.ExteriorInflationSize

open ExteriorInflation SparseExteriorPadding

variable {V : Type*} [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The triple cone with (t=|E(G)|+2|V(G)|+1) added matching edges,
followed by clique inflation, has quadratic output order. -/
theorem order_bound {t : ℕ} [DecidableRel (padded G t).Adj]
    (ht : t = G.edgeFinset.card + 2 * Fintype.card V + 1)
    (positive : ∀ v, 0 < (padded G t).degree v)
    (treeCount : (padded G t).edgeFinset.card + 1 =
      Fintype.card (Option (Option (Option V)) ⊕ (Fin t × Bool))) :
    Fintype.card (Copies (padded G t) ⊕ (Option (Option (Option V)) ⊕ (Fin t × Bool))) ≤
      2 * (Fintype.card V + 2)^2 := by
  rw [order _ positive treeCount]
  let n := Fintype.card V
  let e := G.edgeFinset.card
  change t = e + 2*n + 1 at ht
  have hR : Fintype.card (Option (Option (Option V)) ⊕ (Fin t × Bool)) = 5*n + 2*e + 5 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option,
      Fintype.card_fin, Fintype.card_bool]
    change (n+1+1+1) + t*2 = _
    omega
  rw [hR]
  have edges : e ≤ n*(n-1)/2 := by
    simpa only [Nat.choose_two_right] using G.card_edgeFinset_le_card_choose_two
  have hm : n*(n-1) + n = n*n := by
    cases h : n with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_sub_one]
      ring
  have polynomial : 2*(n+2)^2 = 2*(n*n) + 8*n + 8 := by ring
  rw [polynomial]
  omega

/-- With four cones total, the output order has this exact formula. -/
theorem four_cone_order {t : ℕ} [DecidableRel (padded (GraphCone.cone G) t).Adj]
    (ht : t = G.edgeFinset.card + 3 * Fintype.card V + 3)
    (positive : ∀ v, 0 < (padded (GraphCone.cone G) t).degree v)
    (treeCount : (padded (GraphCone.cone G) t).edgeFinset.card + 1 =
      Fintype.card (Option (Option (Option (Option V))) ⊕ (Fin t × Bool))) :
    Fintype.card (Copies (padded (GraphCone.cone G) t) ⊕
      (Option (Option (Option (Option V))) ⊕ (Fin t × Bool))) =
      4 * G.edgeFinset.card + 14 * Fintype.card V + 18 := by
  rw [order _ positive treeCount]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option,
    Fintype.card_fin, Fintype.card_bool]
  omega

/-- Four cones guarantee padding even on empty input and preserve a quadratic
output order bound. -/
theorem four_cone_order_bound {t : ℕ} [DecidableRel (padded (GraphCone.cone G) t).Adj]
    (ht : t = G.edgeFinset.card + 3 * Fintype.card V + 3)
    (positive : ∀ v, 0 < (padded (GraphCone.cone G) t).degree v)
    (treeCount : (padded (GraphCone.cone G) t).edgeFinset.card + 1 =
      Fintype.card (Option (Option (Option (Option V))) ⊕ (Fin t × Bool))) :
    Fintype.card (Copies (padded (GraphCone.cone G) t) ⊕
      (Option (Option (Option (Option V))) ⊕ (Fin t × Bool))) ≤
      2 * (Fintype.card V + 3)^2 := by
  rw [four_cone_order G ht positive treeCount]
  let n := Fintype.card V
  let e := G.edgeFinset.card
  change 4*e + 14*n + 18 ≤ 2*(n+3)^2
  have edges : e ≤ n*(n-1)/2 := by
    simpa only [Nat.choose_two_right] using G.card_edgeFinset_le_card_choose_two
  have hm : n*(n-1) + n = n*n := by
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_sub_one]
      ring
  have polynomial : 2*(n+3)^2 = 2*(n*n) + 12*n + 18 := by ring
  rw [polynomial]
  omega

end GraphIsoResearch.ExteriorInflationSize
