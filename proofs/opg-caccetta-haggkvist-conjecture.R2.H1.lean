import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R2

-- Step opg-caccetta-haggkvist-conjecture.R2.H1: hypothesis H1 of reduction opg-caccetta-haggkvist-conjecture.R2
-- Credit: @cee4rd
-- H1 := ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (r : ℕ),     1 ≤ r → (∀ v, ¬ G.Adj v v) → (∀ v, r ≤ outdegree G v) → Fintype.card V ≤ 2 * r →     ∃ k, k ≤ ⌈(Fintype.card V : ℚ) / r⌉₊ ∧ HasDirectedCycleOfLength G k

-- With n <= 2r there is a 2-cycle: otherwise in- and out-neighbourhoods of every vertex are disjoint
-- and miss the vertex, so every indegree is below r, while indegrees and outdegrees have equal sums.

open OMA.S_opg_caccetta_haggkvist_conjecture in
theorem OMA.solution : OMA.R_opg_caccetta_haggkvist_conjecture_R2.H1 := by
  intro V _ _ G _ r hr hloop hdeg hn
  classical
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hdig : ∃ u v, u ≠ v ∧ G.Adj u v ∧ G.Adj v u := by
    by_contra hno
    push Not at hno
    have hin : ∀ w, (Finset.univ.filter (fun v => G.Adj v w)).card + r + 1 ≤ Fintype.card V := by
      intro w
      have hdisj : Disjoint (Finset.univ.filter (fun v => G.Adj v w))
          (Finset.univ.filter (fun v => G.Adj w v)) := by
        rw [Finset.disjoint_filter]
        intro v _ h1 h2
        have hne : v ≠ w := by
          rintro rfl
          exact hloop v h1
        exact hno v w hne h1 h2
      have hw : w ∉ (Finset.univ.filter (fun v => G.Adj v w)) ∪
          (Finset.univ.filter (fun v => G.Adj w v)) := by
        simp [hloop w]
      have hcard := Finset.card_le_univ (insert w ((Finset.univ.filter (fun v => G.Adj v w)) ∪
          (Finset.univ.filter (fun v => G.Adj w v))))
      rw [Finset.card_insert_of_notMem hw, Finset.card_union_of_disjoint hdisj] at hcard
      have hd := hdeg w
      unfold outdegree at hd
      omega
    have hsum := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset V)) (r := G.Adj)
    have h1 : Fintype.card V * r ≤
        ∑ a : V, ((Finset.univ : Finset V).bipartiteAbove G.Adj a).card := by
      rw [← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum (fun a _ => ?_)
      have hd := hdeg a
      unfold outdegree at hd
      simpa [Finset.bipartiteAbove] using hd
    have h2 : ∑ b : V, ((Finset.univ : Finset V).bipartiteBelow G.Adj b).card ≤
        Fintype.card V * (r - 1) := by
      rw [← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum (fun b _ => ?_)
      have hb := hin b
      have hb' : ((Finset.univ : Finset V).bipartiteBelow G.Adj b).card =
          (Finset.univ.filter (fun v => G.Adj v b)).card := by
        simp [Finset.bipartiteBelow]
      rw [hb']
      omega
    have h3 : Fintype.card V * (r - 1) < Fintype.card V * r :=
      (Nat.mul_lt_mul_left hpos).mpr (by omega)
    omega
  obtain ⟨u, v, hne, huv, hvu⟩ := hdig
  have hlt : r < Fintype.card V := by
    have hsub : (Finset.univ.filter (fun w => G.Adj u w)) ⊆ Finset.univ.erase u := by
      intro w hw
      rw [Finset.mem_filter] at hw
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ w⟩
      rintro rfl
      exact hloop _ hw.2
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at hc
    have hd := hdeg u
    unfold outdegree at hd
    omega
  have h0 : finRotate 2 (0 : Fin 2) = 1 := by decide
  have h1 : finRotate 2 (1 : Fin 2) = 0 := by decide
  refine ⟨2, ?_, le_refl 2, ![u, v], ?_, ?_⟩
  · refine Nat.succ_le_of_lt (Nat.lt_ceil.mpr ?_)
    have hrq : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
    rw [Nat.cast_one, lt_div_iff₀ hrq, one_mul]
    exact_mod_cast hlt
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [h0]
      exact huv
    · rw [h1]
      exact hvu
