import BoundedSignPromise
import RobustTwinBlocks
import TwinFreeLift
import TwinCompressedQuery

namespace GraphIsoResearch.RobustTwinFreeFamily

open BoundedSignPromise RobustTwinBlocks LiftAntipodes TwinFreeLift

abbrev family (t : ℕ) := query (sign t)

theorem order (t : ℕ) : (family t).n = 32*t := by change 16*t*2 = _; omega

private def endpoint (t : ℕ) (s : Bool) : Fin t ↪ Fin (16*t) where
  toFun i := matching t (i,s)
  inj' := fun _ _ eq => congrArg Prod.fst ((matching t).injective eq)

theorem promise {t : ℕ} (positive : 0 < t) : Robust (family t) := by
  apply robust (sign t) positive (d := 6) (by omega) (sign_degree_le t) (by omega)
    (endpoint t false) (endpoint t true) (matching_edge t)
  have eq : 3*(16*t*2)/8 = 12*t := by omega
  rw [eq]
  exact liftClique t

open scoped Classical in
theorem distinct {t : ℕ} (positive : 0 < t) :
    Function.Injective (closedNeighbors (family t).graph) := by
  apply closed_injective_iso (liftIso (sign t))
  exact closed_injective (sign t) (sign_degree_le t) (by omega) (sign_openDistinct t)

open scoped Classical in
/-- Rank compression saves no vertices on this unbounded promised family. -/
theorem compressed_order {t : ℕ} (positive : 0 < t) :
    TwinCompressedQuery.numberedOrder (family t).graph = 32*t := by
  apply Nat.le_antisymm
  · exact (TwinCompressedQuery.order_le _).trans_eq (order t)
  · rw [TwinCompressedQuery.numberedOrder_eq_card, TwinRankCompression.order]
    have count := rowClass_card _ (distinct positive)
    simp only [Fintype.card_fin, order] at count
    rw [← count]
    simpa using (Finset.sum_le_sum (s := Finset.univ) (f := fun _ => 1)
      (g := TwinRankCompression.copies (family t).graph)
      (fun c _ => TwinWeightRanks.rank_pos _ c))

end GraphIsoResearch.RobustTwinFreeFamily
