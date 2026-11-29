import Mathlib.Combinatorics.SimpleGraph.Maps

/-! A bipartite graph with a unique missing cross-neighbor at each vertex is a crown. -/

namespace GraphIsomorphismResearch.BipartiteMatching

variable {L R : Type*}

def crown (L : Type*) : SimpleGraph (L ⊕ L) where
  Adj u v := match u, v with
    | .inl x, .inr y => x ≠ y
    | .inr x, .inl y => y ≠ x
    | _, _ => False
  symm := by constructor; intro u v; cases u <;> cases v <;> exact id
  loopless := by constructor; intro u; cases u <;> exact id

variable (G : SimpleGraph (L ⊕ R))
variable (left : ∀ l : L, ∃! r : R, ¬ G.Adj (.inl l) (.inr r))
variable (right : ∀ r : R, ∃! l : L, ¬ G.Adj (.inl l) (.inr r))

noncomputable def matching : L ≃ R where
  toFun l := (left l).choose
  invFun r := (right r).choose
  left_inv l := ((right ((left l).choose)).choose_spec.2 l (left l).choose_spec.1).symm
  right_inv r := ((left ((right r).choose)).choose_spec.2 r (right r).choose_spec.1).symm

theorem matching_eq_iff (l : L) (r : R) :
    matching G left right l = r ↔ ¬ G.Adj (.inl l) (.inr r) := by
  constructor
  · rintro rfl
    exact (left l).choose_spec.1
  · intro h
    exact ((left l).choose_spec.2 r h).symm

noncomputable def crownIso
    (noLeft : ∀ x y : L, ¬ G.Adj (.inl x) (.inl y))
    (noRight : ∀ x y : R, ¬ G.Adj (.inr x) (.inr y)) :
    crown L ≃g G where
  toEquiv := Equiv.sumCongr (Equiv.refl L) (matching G left right)
  map_rel_iff' := by
    intro u v
    cases u with
    | inl x =>
      cases v with
      | inl y => exact iff_false_intro (noLeft x y)
      | inr y =>
        change G.Adj (.inl x) (.inr (matching G left right y)) ↔ x ≠ y
        classical
        rw [← not_iff_not, ← matching_eq_iff G left right]
        simp
    | inr x =>
      cases v with
      | inl y =>
        change G.Adj (.inr (matching G left right x)) (.inl y) ↔ y ≠ x
        rw [G.adj_comm]
        classical
        rw [← not_iff_not, ← matching_eq_iff G left right]
        simp
      | inr y => exact iff_false_intro (noRight _ _)

end GraphIsomorphismResearch.BipartiteMatching
