import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic

namespace GraphIsoResearch.ExteriorUniqueness

/-- Three disjoint nonedges force every clique to omit at least three vertices. -/
theorem three_missing {R : Type*} [Fintype R] [DecidableEq R] (G : SimpleGraph R)
    (pairs : Fin 3 × Bool ↪ R) (miss : ∀ i, ¬ G.Adj (pairs (i,false)) (pairs (i,true)))
    (T : Finset R) (clique : G.IsClique T) : T.card + 3 ≤ Fintype.card R := by
  classical
  have pick (i : Fin 3) : ∃ b : Bool, pairs (i,b) ∉ T := by
    by_contra! all
    exact miss i (clique (all false) (all true) (fun eq => by simpa using pairs.injective eq))
  let f (i : Fin 3) : (Tᶜ : Finset R) := ⟨pairs (i,(pick i).choose),
    Finset.mem_compl.mpr (pick i).choose_spec⟩
  have inj : Function.Injective f := fun _ _ eq =>
    congrArg Prod.fst (pairs.injective (congrArg Subtype.val eq))
  have bound := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_fin, Fintype.card_coe, Finset.card_compl] at bound
  omega

/-- A clique meeting a distinguished clique can include at most one outside
vertex if every distinguished vertex has at most one external neighbor. -/
theorem only_large {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (C : Finset V) (one : ∀ c ∈ C, ∀ x ∉ C, ∀ y ∉ C, G.Adj c x → G.Adj c y → x=y)
    (small : ∀ T : Finset V, T ⊆ Cᶜ → G.IsClique T → T.card < C.card)
    [DecidableRel G.Adj]
    (few : ∀ x ∉ C, (G.neighborFinset x ∩ C).card + 1 < C.card)
    (T : Finset V) (clique : G.IsClique T) (big : C.card ≤ T.card) : T = C := by
  classical
  by_cases sub : T ⊆ C
  · exact Finset.eq_of_subset_of_card_le sub big
  obtain ⟨x, hx, nx⟩ := Finset.not_subset.mp sub
  by_cases noneInside : T ⊆ Cᶜ
  · exact (Nat.not_lt_of_ge big (small T noneInside clique)).elim
  obtain ⟨c,hc,inside⟩ := Finset.not_subset.mp noneInside
  have cc : c ∈ C := by simpa using inside
  have cover : T ⊆ insert x (G.neighborFinset x ∩ C) := by
    intro y hy
    by_cases yc : y ∈ C
    · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset x y).mpr (clique hx hy (fun eq => nx (eq ▸ yc))),yc⟩)
    · have same := one c cc x nx y yc (clique hc hx (fun eq => nx (eq ▸ cc)))
        (clique hc hy (fun eq => yc (eq ▸ cc)))
      exact Finset.mem_insert.mpr (Or.inl same.symm)
  have h := Finset.card_le_card cover
  have h' := Finset.card_insert_le x (G.neighborFinset x ∩ C)
  have lt := few x nx
  omega

end GraphIsoResearch.ExteriorUniqueness
