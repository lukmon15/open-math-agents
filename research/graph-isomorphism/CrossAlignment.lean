import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Fintype.EquivFin

/-! A cross-supported permutation of the complement encodes an isomorphism
between the two graphs of the disjoint sum. -/

namespace GraphIsoResearch.CrossAlignment

variable {V W : Type*}

/-- The complement of the disjoint sum, with its original sides retained as types. -/
def model (F : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V ⊕ W) :=
  (F ⊕g H)ᶜ

private def complIso {F : SimpleGraph V} {H : SimpleGraph W} (e : F ≃g H) :
    Fᶜ ≃g Hᶜ where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    change Hᶜ.Adj (e u) (e v) ↔ Fᶜ.Adj u v
    rw [SimpleGraph.compl_adj, SimpleGraph.compl_adj, e.injective.ne_iff, e.map_rel_iff]

/-- Every left vertex has a right image. -/
def SendsLeft {F : SimpleGraph V} {H : SimpleGraph W} (e : model F H ≃g model F H) : Prop :=
  ∀ u, ∃ v, e (.inl u) = .inr v

/-- The automorphism sends each side into the opposite side. -/
def SwapsSides {F : SimpleGraph V} {H : SimpleGraph W} (e : model F H ≃g model F H) : Prop :=
  SendsLeft e ∧ ∀ v, ∃ u, e (.inr v) = .inl u

/-- An isomorphism and its inverse give the two directions of a side swap. -/
def swap {F : SimpleGraph V} {H : SimpleGraph W} (f : F ≃g H) :
    model F H ≃g model F H :=
  complIso ((f.sumCongr f.symm).trans SimpleGraph.Iso.sumComm)

theorem swap_swapsSides {F : SimpleGraph V} {H : SimpleGraph W} (f : F ≃g H) :
    SwapsSides (swap f) :=
  ⟨fun u => ⟨f u, rfl⟩, fun v => ⟨f.symm v, rfl⟩⟩

/-- An injective restriction to the other side is already bijective when both
sides have the same finite vertex type. -/
noncomputable def restrict [Finite V] {F H : SimpleGraph V}
    (e : model F H ≃g model F H) (h : SendsLeft e) : F ≃g H := by
  classical
  let f u := Classical.choose (h u)
  have hf u : e (.inl u) = .inr (f u) := Classical.choose_spec (h u)
  have hinj : Function.Injective f := by
    intro u v huv
    apply Sum.inl.inj
    apply e.injective
    rw [hf, hf, huv]
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), ?_⟩
  intro u v
  change H.Adj (f u) (f v) ↔ F.Adj u v
  have he := (complIso e).map_rel_iff (a := Sum.inl u) (b := Sum.inl v)
  change (((F ⊕g H)ᶜ)ᶜ).Adj (e (.inl u)) (e (.inl v)) ↔
    (((F ⊕g H)ᶜ)ᶜ).Adj (.inl u) (.inl v) at he
  rw [hf, hf] at he
  simpa only [compl_compl, SimpleGraph.sum_adj_inl, SimpleGraph.sum_adj_inr] using he

theorem sendsLeft_iff [Finite V] (F H : SimpleGraph V) :
    (∃ e : model F H ≃g model F H, SendsLeft e) ↔ Nonempty (F ≃g H) :=
  ⟨fun ⟨e, h⟩ => ⟨restrict e h⟩, fun ⟨f⟩ => ⟨swap f, (swap_swapsSides f).1⟩⟩

theorem swapsSides_iff [Finite V] (F H : SimpleGraph V) :
    (∃ e : model F H ≃g model F H, SwapsSides e) ↔ Nonempty (F ≃g H) :=
  ⟨fun ⟨e, h⟩ => ⟨restrict e h.1⟩, fun ⟨f⟩ => ⟨swap f, swap_swapsSides f⟩⟩

end GraphIsoResearch.CrossAlignment
