import OMAReductions.R_opg_stable_set_meeting_all_longest_directed_paths_R2

-- Step opg-stable-set-meeting-all-longest-directed-paths.R2.H1: hypothesis H1 of reduction opg-stable-set-meeting-all-longest-directed-paths.R2
-- Credit: @cee4rd
-- H1 := ∀ (N : ℕ) (D : Digraph (Fin N)), (∀ v, ¬ Relation.TransGen D.Adj v v) →     ∃ S : Set (Fin N), S.Pairwise (fun u v => ¬ D.Adj u v) ∧       ∀ (n : ℕ) (p : Fin (n + 1) → Fin N), IsDirectedPath D p →         (∀ (m : ℕ) (q : Fin (m + 1) → Fin N), IsDirectedPath D q → m ≤ n) →         ∃ i, p i ∈ S

-- The stable set is the set of sources (vertices with no incoming arc). A longest path must start
-- at a source: an arc into its first vertex either extends the path or closes a directed cycle.

open OMA.S_opg_stable_set_meeting_all_longest_directed_paths in
theorem OMA.solution : OMA.R_opg_stable_set_meeting_all_longest_directed_paths_R2.H1 := by
  intro N D hacyc
  refine ⟨{v | ∀ u, ¬ D.Adj u v}, ?_, ?_⟩
  · intro u _ v hv _
    exact hv u
  · intro n p hp hmax
    refine ⟨0, ?_⟩
    intro u hu
    have hreach : ∀ j : Fin (n + 1), Relation.ReflTransGen D.Adj (p 0) (p j) := by
      intro j
      induction j using Fin.induction with
      | zero => exact Relation.ReflTransGen.refl
      | succ i ih => exact ih.tail (hp.2 i)
    by_cases hmem : u ∈ Set.range p
    · obtain ⟨j, rfl⟩ := hmem
      exact hacyc (p 0) (Relation.TransGen.tail' (hreach j) hu)
    · have hq : IsDirectedPath D (Fin.cons u p : Fin (n + 1 + 1) → Fin N) := by
        refine ⟨Fin.cons_injective_iff.mpr ⟨hmem, hp.1⟩, ?_⟩
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using hu
        · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
          exact hp.2 j
      have := hmax (n + 1) _ hq
      omega
