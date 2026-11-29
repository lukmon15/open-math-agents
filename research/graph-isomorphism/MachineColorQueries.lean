import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Sum

/-! Give each original vertex a distinguishable number of private leaves. -/

namespace GraphIsoResearch.MachineColorQueries

open scoped BigOperators

variable {n m : ℕ}

/-- A private leaf index for each permitted leaf of each vertex. -/
abbrev Leaves (color : Fin n → Fin (n + 1)) :=
  Σ v : Fin n, Fin (2 + (color v).val)

abbrev Vertex (color : Fin n → Fin (n + 1)) := Fin n ⊕ Leaves color

/-- Encode colors by attaching exactly two plus the color value many leaves. -/
def gadget (G : SimpleGraph (Fin n)) (color : Fin n → Fin (n + 1)) :
    SimpleGraph (Vertex color) where
  Adj u v := match u, v with
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr leaf => u = leaf.1
    | .inr leaf, .inl v => v = leaf.1
    | .inr _, .inr _ => False
  symm.symm := by
    rintro (u | u) (v | v) h
    · exact h.symm
    · exact h
    · exact h
    · exact h
  loopless.irrefl := by
    rintro (v | v)
    · exact G.loopless.irrefl v
    · exact id

instance (G : SimpleGraph (Fin n)) (color : Fin n → Fin (n + 1)) [DecidableRel G.Adj] :
    DecidableRel (gadget G color).Adj
  | .inl u, .inl v => inferInstanceAs (Decidable (G.Adj u v))
  | .inl u, .inr l => inferInstanceAs (Decidable (u = l.1))
  | .inr l, .inl v => inferInstanceAs (Decidable (v = l.1))
  | .inr _, .inr _ => isFalse id

/-- Every gadget vertex has a neighbor. In this graph, having at most one
neighbor thus recognizes exactly the private leaves. -/
private def Leaf {V : Type*} (G : SimpleGraph V) (v : V) : Prop :=
  Subsingleton (G.neighborSet v)

private theorem leaf_inr (G : SimpleGraph (Fin n)) (c : Fin n → Fin (n + 1)) (l : Leaves c) :
    Leaf (gadget G c) (.inr l) := by
  constructor
  rintro ⟨u | u, hu⟩ ⟨v | v, hv⟩
  · change u = l.1 at hu
    change v = l.1 at hv
    subst u; subst v; rfl
  · exact False.elim hv
  · exact False.elim hu
  · exact False.elim hu

private theorem not_leaf_inl (G : SimpleGraph (Fin n)) (c : Fin n → Fin (n + 1)) (v : Fin n) :
    ¬ Leaf (gadget G c) (.inl v) := by
  intro h
  let l₀ : Fin (2 + (c v).val) := ⟨0, by omega⟩
  let l₁ : Fin (2 + (c v).val) := ⟨1, by omega⟩
  have eq := h.elim ⟨Sum.inr ⟨v, l₀⟩, rfl⟩ ⟨Sum.inr ⟨v, l₁⟩, rfl⟩
  have hleaf := Sum.inr.inj (congrArg Subtype.val eq)
  have hlabel : l₀ = l₁ := by
    simpa using hleaf
  exact Nat.zero_ne_one (congrArg Fin.val hlabel)

private def originalVertices (G : SimpleGraph (Fin n)) (c : Fin n → Fin (n + 1)) :
    Fin n ≃ {v // ¬ Leaf (gadget G c) v} where
  toFun v := ⟨.inl v, not_leaf_inl G c v⟩
  invFun
    | ⟨.inl v, _⟩ => v
    | ⟨.inr l, h⟩ => (h (leaf_inr G c l)).elim
  left_inv _ := rfl
  right_inv := by
    rintro ⟨v | l, h⟩
    · rfl
    · exact (h (leaf_inr G c l)).elim

private def leafNeighbors {V : Type*} (G : SimpleGraph V) (v : V) :=
  {w // G.Adj v w ∧ Leaf G w}

private noncomputable def leafFiber (G : SimpleGraph (Fin n)) (c : Fin n → Fin (n + 1))
    (v : Fin n) : Fin (2 + (c v).val) ≃ leafNeighbors (gadget G c) (.inl v) := by
  let f (i : Fin (2 + (c v).val)) : leafNeighbors (gadget G c) (.inl v) :=
    ⟨.inr ⟨v, i⟩, rfl, leaf_inr G c _⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j h
    have hh := Sum.inr.inj (congrArg Subtype.val h)
    simpa using hh
  · rintro ⟨u | ⟨u, i⟩, h, leaf⟩
    · exact (not_leaf_inl G c u leaf).elim
    · change v = u at h
      subst u
      exact ⟨i, rfl⟩

private theorem leaf_iso_iff {A B : Type*} {G : SimpleGraph A} {H : SimpleGraph B}
    (f : G ≃g H) (v : A) : Leaf G v ↔ Leaf H (f v) :=
  (f.mapNeighborSet v).subsingleton_congr

private def restrictVertices {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    {c : Fin n → Fin (n + 1)} {d : Fin m → Fin (m + 1)} (f : gadget G c ≃g gadget H d) :
    Fin n ≃ Fin m :=
  (originalVertices G c).trans <|
    (f.toEquiv.subtypeEquiv (fun v => not_congr (leaf_iso_iff f v))).trans
      (originalVertices H d).symm

private theorem restrictVertices_apply {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    {c : Fin n → Fin (n + 1)} {d : Fin m → Fin (m + 1)} (f : gadget G c ≃g gadget H d)
    (v : Fin n) : f (.inl v) = .inl (restrictVertices f v) := by
  have h := (originalVertices H d).apply_symm_apply
    (f.toEquiv.subtypeEquiv (fun w => not_congr (leaf_iso_iff f w)) (originalVertices G c v))
  exact (congrArg Subtype.val h).symm

/-- The uncolored isomorphism restricts to a color-preserving isomorphism of
the input graphs, even if their vertex types were specified with different orders. -/
theorem gadget_reflects {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    {c : Fin n → Fin (n + 1)} {d : Fin m → Fin (m + 1)} (f : gadget G c ≃g gadget H d) :
    ∃ e : G ≃g H, ∀ v, (c v).val = (d (e v)).val := by
  let e : G ≃g H :=
    { toEquiv := restrictVertices f
      map_rel_iff' := by
        intro u v
        have h := f.map_rel_iff (a := Sum.inl u) (b := Sum.inl v)
        rw [restrictVertices_apply f u, restrictVertices_apply f v] at h
        exact h }
  refine ⟨e, fun v => ?_⟩
  let ef := f.toEquiv.subtypeEquiv (p := fun w => (gadget G c).Adj (.inl v) w ∧ Leaf (gadget G c) w)
    (q := fun w => (gadget H d).Adj (.inl (e v)) w ∧ Leaf (gadget H d) w) (fun w => by
      have h := f.map_rel_iff (a := Sum.inl v) (b := w)
      rw [restrictVertices_apply f v] at h
      exact and_congr h.symm (leaf_iso_iff f w))
  have he := Fintype.card_congr ((leafFiber G c v).trans (ef.trans (leafFiber H d (e v)).symm))
  simp only [Fintype.card_fin] at he
  exact Nat.add_left_cancel he

/-- A color-preserving isomorphism lifts by taking the same index in each
corresponding private leaf fiber. -/
def gadget_lift {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    {c : Fin n → Fin (n + 1)} {d : Fin m → Fin (m + 1)}
    (e : G ≃g H) (colors : ∀ v, (c v).val = (d (e v)).val) : gadget G c ≃g gadget H d where
  toEquiv := e.toEquiv.sumCongr (e.toEquiv.sigmaCongr fun v =>
    finCongr (congrArg (2 + ·) (colors v)))
  map_rel_iff' := by
    rintro (u | u) (v | v)
    · exact e.map_rel_iff
    · exact e.injective.eq_iff
    · exact e.injective.eq_iff
    · rfl

theorem gadget_iso_iff (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    (c : Fin n → Fin (n + 1)) (d : Fin m → Fin (m + 1)) :
    Nonempty (gadget G c ≃g gadget H d) ↔ ∃ e : G ≃g H, ∀ v, (c v).val = (d (e v)).val :=
  ⟨fun ⟨f⟩ => gadget_reflects f, fun ⟨e, he⟩ => ⟨gadget_lift e he⟩⟩

theorem gadget_iso_iff_same_order (G H : SimpleGraph (Fin n))
    (c d : Fin n → Fin (n + 1)) :
    Nonempty (gadget G c ≃g gadget H d) ↔ ∃ e : G ≃g H, ∀ v, c v = d (e v) := by
  simpa only [Fin.val_inj] using gadget_iso_iff G H c d

theorem gadget_vertex_count_le (c : Fin n → Fin (n + 1)) :
    Fintype.card (Vertex c) ≤ n * (n + 3) := by
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  calc
    n + ∑ v : Fin n, (2 + (c v).val) ≤ n + ∑ _ : Fin n, (2 + n) := by
      apply Nat.add_le_add_left
      exact Finset.sum_le_sum (fun v _ => by have h := (c v).isLt; omega)
    _ = n * (n + 3) := by
      simp [Nat.mul_add]
      omega

end GraphIsoResearch.MachineColorQueries
