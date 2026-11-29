import SparseExteriorPadding
import ExteriorInflation

namespace GraphIsoResearch.PaddedCliqueConditions

open SparseExteriorPadding ExteriorInflation

variable {V : Type*} (G : SimpleGraph V) (t : ℕ)
abbrev Vert (V : Type*) (t : ℕ) := Option (Option (Option V)) ⊕ (Fin t × Bool)

def pairs (three : 3 ≤ t) : Fin 3 × Bool ↪ Vert V t :=
  ⟨fun p => .inr (p.1.castLE three,p.2), by
    intro x y eq
    have h := Sum.inr.inj eq
    exact Prod.ext (Fin.ext (congrArg (fun p : Fin t × Bool => p.1.val) h)) (congrArg (fun p : Fin t × Bool => p.2) h)⟩

theorem paired (three : 3 ≤ t) (i : Fin 3) :
    (padded G t).Adj (pairs t three (i,false)) (pairs t three (i,true)) :=
  ⟨rfl,Bool.false_ne_true⟩

theorem complement_connected (positive : 0 < t) : (padded G t)ᶜ.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  let x : Option (Option (Option V)) := none
  let y : Fin t × Bool := (⟨0,positive⟩,false)
  have across (a : Option (Option (Option V))) (b : Fin t × Bool) :
      (padded G t)ᶜ.Adj (.inl a) (.inr b) := ⟨Sum.inl_ne_inr,fun h => by cases h⟩
  refine ⟨.inl x,?_⟩
  rintro (z|z)
  · exact (across x y).reachable.trans (across z y).symm.reachable
  · exact (across x z).reachable

variable [Fintype V]

theorem degree_lt [DecidableRel (padded G t).Adj] (three : 3 ≤ t) (v : Vert V t) :
    (padded G t).degree v < Fintype.card (Vert V t) - 2 := by
  classical
  have hc : Fintype.card (Vert V t) =
      Fintype.card (Option (Option (Option V))) + t * 2 := by simp [Vert]
  rw [hc, ← SimpleGraph.card_neighborFinset_eq_degree]
  cases v with
  | inl u =>
    have sub : (padded G t).neighborFinset (.inl u) ⊆
        Finset.univ.map (Function.Embedding.inl : Option (Option (Option V)) ↪ Vert V t) := by
      intro z hz
      cases z with
      | inl a => exact Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩
      | inr b => have h := ((padded G t).mem_neighborFinset _ _).mp hz; cases h
    have h := Finset.card_le_card sub
    simp only [Finset.card_map,Finset.card_univ] at h
    omega
  | inr u =>
    have sub : (padded G t).neighborFinset (.inr u) ⊆ {Sum.inr (u.1,!u.2)} := by
      intro z hz
      have adj := ((padded G t).mem_neighborFinset _ _).mp hz
      cases z with
      | inl a => cases adj
      | inr b =>
        replace adj : (matching t).Adj u b := SimpleGraph.sum_adj_inr.mp adj
        change u.1 = b.1 ∧ u.2 ≠ b.2 at adj
        simp only [Finset.mem_singleton, Sum.inr.injEq]
        refine Prod.ext ?_ ?_
        · exact adj.1.symm
        · cases hu : u.2 <;> cases hb : b.2 <;> simp_all
    have h := Finset.card_le_card sub
    simp only [Finset.card_singleton] at h
    omega

end GraphIsoResearch.PaddedCliqueConditions
