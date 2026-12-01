import OMAStatements.S_opg_the_borodin_kostochka_conjecture

/-!
# The Borodin–Kostochka Conjecture: greedy-bound, bipartite, Brooks, and ω ≤ Δ - 1 split

Proves `OMA.S_opg_the_borodin_kostochka_conjecture.main` unconditionally when:
1. `G.maxDegree + 1 ≤ G.cliqueNum` (via greedy `(G.maxDegree + 1)`-coloring),
2. `G.Colorable 2` (all bipartite graphs, since `2 ≤ 8 ≤ G.maxDegree - 1`),

and reduces the remaining `9 ≤ G.maxDegree`, `G.cliqueNum ≤ G.maxDegree`, `¬ G.Colorable 2`
cases to `H1` (Brooks regime `G.cliqueNum = G.maxDegree`) and `H2` (the core
`G.cliqueNum ≤ G.maxDegree - 1` conjecture `G.chromaticNumber ≤ G.maxDegree - 1`).
-/

namespace OMA.R_opg_the_borodin_kostochka_conjecture_R1

open Classical SimpleGraph

private lemma cliqueNum_le_maxDegree_add_one {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.cliqueNum ≤ G.maxDegree + 1 := by
  obtain ⟨s, hs_clique, hs_card⟩ := G.exists_isNClique_cliqueNum
  rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · simp at hs_card
    omega
  · have hsub : s.erase v ⊆ G.neighborFinset v := by
      intro w hw
      rw [Finset.mem_erase] at hw
      rw [mem_neighborFinset]
      exact hs_clique hv hw.2 hw.1.symm
    have hcard_le : (s.erase v).card ≤ (G.neighborFinset v).card := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hv, hs_card, G.card_neighborFinset_eq_degree] at hcard_le
    have hdeg := G.degree_le_maxDegree v
    omega

private lemma chromaticNumber_le_maxDegree_add_one {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.chromaticNumber ≤ ((G.maxDegree + 1 : ℕ) : ℕ∞) := by
  suffices h : G.Colorable (G.maxDegree + 1) from h.chromaticNumber_le
  have hS : ∀ S : Finset V, ∃ c : V → Fin (G.maxDegree + 1),
      ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨c, hc⟩ := ih
      let used : Finset (Fin (G.maxDegree + 1)) :=
        (s.filter (G.Adj a)).image c
      have hused_card : used.card ≤ G.maxDegree := by
        calc used.card ≤ (s.filter (G.Adj a)).card := Finset.card_image_le
          _ ≤ (G.neighborFinset a).card := by
            refine Finset.card_le_card fun w hw => ?_
            rw [Finset.mem_filter] at hw
            exact (mem_neighborFinset G a w).mpr hw.2
          _ = G.degree a := G.card_neighborFinset_eq_degree a
          _ ≤ G.maxDegree := G.degree_le_maxDegree a
      have hlt : used.card < (Finset.univ : Finset (Fin (G.maxDegree + 1))).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨col, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      refine ⟨fun x => if x = a then col else c x, ?_⟩
      intro u hu v hv huv
      rw [Finset.mem_insert] at hu hv
      rcases hu with rfl | hu <;> rcases hv with rfl | hv
      · exact absurd rfl (G.ne_of_adj huv)
      · have hva : v ≠ u := fun h => ha (h ▸ hv)
        simp only [↓reduceIte, if_neg hva]
        intro heq
        apply hcol.2
        rw [Finset.mem_image]
        exact ⟨v, Finset.mem_filter.mpr ⟨hv, huv⟩, heq.symm⟩
      · have hua : u ≠ v := fun h => ha (h ▸ hu)
        simp only [if_neg hua, ↓reduceIte]
        intro heq
        apply hcol.2
        rw [Finset.mem_image]
        exact ⟨u, Finset.mem_filter.mpr ⟨hu, huv.symm⟩, heq⟩
      · have hua : u ≠ a := fun h => ha (h ▸ hu)
        have hva : v ≠ a := fun h => ha (h ▸ hv)
        simp only [if_neg hua, if_neg hva]
        exact hc u hu v hv huv
  obtain ⟨c, hc⟩ := hS Finset.univ
  exact ⟨Coloring.mk c (fun {u v} huv => hc u (Finset.mem_univ u) v (Finset.mem_univ v) huv)⟩

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    9 ≤ G.maxDegree → G.cliqueNum = G.maxDegree → ¬ G.Colorable 2 →
      G.chromaticNumber ≤ ((G.maxDegree : ℕ) : ℕ∞)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    9 ≤ G.maxDegree → G.cliqueNum ≤ G.maxDegree - 1 → ¬ G.Colorable 2 →
      G.chromaticNumber ≤ ((G.maxDegree - 1 : ℕ) : ℕ∞)

theorem main : H1 → H2 → type_of% @OMA.S_opg_the_borodin_kostochka_conjecture.main := by
  intro h1 h2 V _ G _ hΔ
  by_cases hbip : G.Colorable 2
  · have hχ2 : G.chromaticNumber ≤ (2 : ℕ∞) := hbip.chromaticNumber_le
    have hle : (2 : ℕ∞) ≤ ((max (G.maxDegree - 1) G.cliqueNum : ℕ) : ℕ∞) := by
      exact_mod_cast (by omega : 2 ≤ max (G.maxDegree - 1) G.cliqueNum)
    exact le_trans hχ2 hle
  have hω_le : G.cliqueNum ≤ G.maxDegree + 1 := cliqueNum_le_maxDegree_add_one G
  rcases eq_or_lt_of_le hω_le with hω_top | hω_lt
  · have hχ := chromaticNumber_le_maxDegree_add_one G
    have hle : ((G.maxDegree + 1 : ℕ) : ℕ∞) ≤ ((max (G.maxDegree - 1) G.cliqueNum : ℕ) : ℕ∞) := by
      exact_mod_cast (by rw [hω_top]; exact le_max_right _ _)
    exact le_trans hχ hle
  have hω_le_Δ : G.cliqueNum ≤ G.maxDegree := by omega
  rcases eq_or_lt_of_le hω_le_Δ with hω_eq | hω_lt_Δ
  · have hχ := h1 V G hΔ hω_eq hbip
    have hle : ((G.maxDegree : ℕ) : ℕ∞) ≤ ((max (G.maxDegree - 1) G.cliqueNum : ℕ) : ℕ∞) := by
      exact_mod_cast (by rw [hω_eq]; exact le_max_right _ _)
    exact le_trans hχ hle
  · have hω_le_sub : G.cliqueNum ≤ G.maxDegree - 1 := by omega
    have hχ := h2 V G hΔ hω_le_sub hbip
    have hle : ((G.maxDegree - 1 : ℕ) : ℕ∞) ≤ ((max (G.maxDegree - 1) G.cliqueNum : ℕ) : ℕ∞) := by
      exact_mod_cast le_max_left (G.maxDegree - 1) G.cliqueNum
    exact le_trans hχ hle

end OMA.R_opg_the_borodin_kostochka_conjecture_R1
