import OMAStatements.S_opg_cyclic_spanning_subdigraph_with_small_cyclomatic_number

/-!
The four-vertex counterexample and first merged refutation are due to @PetrouilFan (#26859).
This proof counts one incoming arc at each vertex of an arbitrary spanning subdigraph
with nontrivial strong components. The two Boolean layers can only be crossed upwards.
The refutation concerns the formal statement's component-count version of the cyclomatic number.
-/

open OMA.S_opg_cyclic_spanning_subdigraph_with_small_cyclomatic_number

namespace CyclomaticBound

/-- Each vertex has a predecessor, and different heads give different arcs. -/
private theorem card_le_arcs {V : Type} [Fintype V] (H : Digraph V)
    (hn : AllStrongComponentsNontrivial H) : Fintype.card V ≤ numArcs H := by
  classical
  have pred (v : V) : ∃ u, H.Adj u v := by
    obtain ⟨b, hb, _, p⟩ := hn v
    rcases p.cases_tail with he | ⟨u, _, hu⟩
    · exact (hb he.symm).elim
    · exact ⟨u, hu⟩
  choose f hf using pred
  exact Finset.card_le_card_of_injOn (fun v => (f v, v))
    (fun v _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf v⟩)
    (fun _ _ _ _ h => congrArg Prod.snd h)

/-- Two bidirected pairs, with all cross-arcs going from the lower to the upper pair. -/
private abbrev V := Bool × Bool

private def D : Digraph V := ⟨fun u v => u ≠ v ∧ u.1 ≤ v.1⟩

private theorem nontrivial_components : AllStrongComponentsNontrivial D := by
  rintro ⟨a,b⟩
  have h : (a, !b) ≠ (a, b) := by cases b <;> decide +revert
  exact ⟨_, h, .single ⟨h.symm, le_rfl⟩, .single ⟨h, le_rfl⟩⟩

private theorem stability_le : stabilityNumber D ≤ 1 := by
  apply csSup_le'
  rintro _ ⟨S, rfl, hS⟩
  apply Finset.card_le_one.mpr
  intro u hu v hv
  by_contra h
  rcases le_total u.1 v.1 with h' | h'
  · exact hS u hu v hv h ⟨h,h'⟩
  · exact hS v hv u hu (Ne.symm h) ⟨Ne.symm h,h'⟩

private theorem two_components {W : Type} [Fintype W] (H : Digraph W) (lo hi : W)
    (sep : ¬ SameStrongComponent H lo hi) : 2 ≤ numStrongComponents H := by
  classical
  let C (v : W) := Finset.univ.filter (SameStrongComponent H v)
  have ne : C lo ≠ C hi := by
    intro heq
    have hh : hi ∈ C hi := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl, .refl⟩
    rw [← heq] at hh
    exact sep (Finset.mem_filter.mp hh).2
  change 1 < (Finset.univ.image C).card
  exact Finset.one_lt_card.mpr ⟨C lo, Finset.mem_image_of_mem C (Finset.mem_univ _),
    C hi, Finset.mem_image_of_mem C (Finset.mem_univ _), ne⟩

private theorem components_ge (H : Digraph V) (sub : ∀ u v, H.Adj u v → D.Adj u v) :
    2 ≤ numStrongComponents H := by
  classical
  have mono {u v : V} (p : Relation.ReflTransGen H.Adj u v) : u.1 ≤ v.1 := by
    induction p with
    | refl => exact le_rfl
    | tail _ h ih => exact ih.trans (sub _ _ h).2
  apply two_components H (false, false) (true, false)
  intro h
  exact (by decide : ¬ true ≤ false) (mono h.2)

end CyclomaticBound

open CyclomaticBound in
theorem OMA.disproof :
    ¬ (type_of% @OMA.S_opg_cyclic_spanning_subdigraph_with_small_cyclomatic_number.main) := by
  intro h
  obtain ⟨H, sub, _, hn, bound⟩ := h V D (fun _ h => h.1 rfl) nontrivial_components
  have arcs := card_le_arcs H hn
  have components := components_ge H sub
  have stable := stability_le
  unfold cyclomaticNumber at bound
  omega

