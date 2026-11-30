import PartialHalfQuery

namespace GraphIsoResearch.PartialHalfQuery.System

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] (P : System G)

private def singles (r : V) :
    {u : P.Kept r // ¬ P.marked u.val = true} ≃ {u : V // P.marked u = false} where
  toFun u := ⟨u.val.val,by simpa using u.property⟩
  invFun u := ⟨⟨u.val, Or.inl u.property⟩,by simp [u.property]⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem slice_order (r : V) :
    2 * Fintype.card (P.Kept r) = Fintype.card V + Fintype.card {u : V // P.marked u = false} := by
  have code := Fintype.card_congr (P.coordinates r)
  change Fintype.card (P.Kept r ⊕ P.Second r) = Fintype.card V at code
  rw [Fintype.card_sum] at code
  have cut := Fintype.card_congr (Equiv.sumCompl (fun u : P.Kept r => P.marked u.val = true))
  rw [Fintype.card_sum,Fintype.card_congr (P.singles r)] at cut
  change Fintype.card (P.Second r) + _ = Fintype.card (P.Kept r) at cut
  omega

end GraphIsoResearch.PartialHalfQuery.System
