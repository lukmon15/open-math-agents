import OMAReductions.R_Erdos556_erdos_556_R1

/-!
# Reduction Erdos556.erdos_556.R1.H2.R1 of Erdos556.erdos_556.R1.H2

Proves the n = 6 case (R(C_6; 3) <= 21) unconditionally inside `main` via an elementary
extremal double-counting proof that ex(21, C_6) < 70:
- By pigeonhole on K_21, some colour class G has sum of degrees at least 140.
- Pruning vertices of degree <= 3 yields an induced core S (9 <= |S| <= 21) with
  minimum degree >= 4 and sum of degrees >= 6|S| + 14.
- Around each v in S, let A = N_S(v) and R = (S \ {v}) \ A. Since G is C_6-free:
  * G[A] is P_5-free, and no vertex on a P_4 in A has a neighbour in R with >= 2 neighbours in A.
  * Partitioning R into B1 (deg_A <= 1), B2 (deg_A >= 2 sharing an A-neighbour with another
    such vertex, forced to have deg_A = 2 and pairwise disjoint R-neighbourhoods), and B3
    (disjoint A-neighbourhoods avoiding P_4 vertices of A) yields
    3 * sum_{u in A} deg_S(u) <= 8 * deg_S(v) + 4 * (|S| - 1) + k,
    where k is the number of degree-4 vertices in S.
- Summing over v in S and comparing with the pointwise integer bound
  3 d^2 - 8 d - |S| * 1_{d=4} >= 32 d - 133 gives a contradiction.

The remaining three cases of 5 <= n <= 8 are split into three independent steps:
- H1: n = 5 (R(C_5; 3) <= 17, tight; Yang-Rowlinson)
- H2: n = 7 (R(C_7; 3) <= 25, tight; Faudree-Schelten-Schiermeyer)
- H3: n = 8 (R(C_8; 3) <= 29; Sun)
-/

-- Reduction Erdos556.erdos_556.R1.H2.R1 of step Erdos556.erdos_556.R1.H2
-- Credit: @rakeshreddy06

namespace OMA.R_Erdos556_erdos_556_R1_H2_R1

open SimpleGraph
open scoped SimpleGraph

private lemma six_cycle_of_vertices {V : Type*} {G : SimpleGraph V}
    {v0 v1 v2 v3 v4 v5 : V}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4) (h05 : v0 ≠ v5)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h15 : v1 ≠ v5)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h25 : v2 ≠ v5)
    (h34 : v3 ≠ v4) (h35 : v3 ≠ v5) (h45 : v4 ≠ v5)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3)
    (e34 : G.Adj v3 v4) (e45 : G.Adj v4 v5) (e50 : G.Adj v5 v0) :
    cycleGraph 6 ⊑ G := by
  let f : Fin 6 → V := ![v0, v1, v2, v3, v4, v5]
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
    | exact False.elim ((show ¬ (cycleGraph 6).Adj _ _ from by decide) hij)
    | simpa [f, adj_comm] using e01
    | simpa [f, adj_comm] using e12
    | simpa [f, adj_comm] using e23
    | simpa [f, adj_comm] using e34
    | simpa [f, adj_comm] using e45
    | simpa [f, adj_comm] using e50
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]

private lemma six_cycle_of_p5_in_nbr {V : Type*} {G : SimpleGraph V}
    {v a1 a2 a3 a4 a5 : V}
    (hv1 : G.Adj v a1) (hv5 : G.Adj v a5)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h14 : a1 ≠ a4) (h15 : a1 ≠ a5)
    (h23 : a2 ≠ a3) (h24 : a2 ≠ a4) (h25 : a2 ≠ a5)
    (h34 : a3 ≠ a4) (h35 : a3 ≠ a5) (h45 : a4 ≠ a5)
    (e12 : G.Adj a1 a2) (e23 : G.Adj a2 a3) (e34 : G.Adj a3 a4) (e45 : G.Adj a4 a5)
    (hv2 : v ≠ a2) (hv3 : v ≠ a3) (hv4 : v ≠ a4) :
    cycleGraph 6 ⊑ G :=
  six_cycle_of_vertices
    (G.ne_of_adj hv1) hv2 hv3 hv4 (G.ne_of_adj hv5)
    h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
    hv1 e12 e23 e34 e45 (SimpleGraph.Adj.symm hv5)

private lemma exists_dense_core_c6 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hsum : 6 * S.card + 14 ≤ ∑ v ∈ S, (G.neighborFinset v ∩ S).card) :
    ∃ T ⊆ S, (∀ v ∈ T, 4 ≤ (G.neighborFinset v ∩ T).card) ∧
      6 * T.card + 14 ≤ ∑ v ∈ T, (G.neighborFinset v ∩ T).card := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hmin : ∀ v ∈ S, 4 ≤ (G.neighborFinset v ∩ S).card
    · exact ⟨S, Finset.Subset.rfl, hmin, hsum⟩
    · push Not at hmin
      rcases hmin with ⟨w, hwS, hwdeg⟩
      let S' := S.erase w
      have hcard' : S'.card + 1 = S.card := Finset.card_erase_add_one hwS
      have hsum_drop :
          ∑ v ∈ S, (G.neighborFinset v ∩ S).card =
            ∑ v ∈ S', (G.neighborFinset v ∩ S').card +
              2 * (G.neighborFinset w ∩ S).card := by
        rw [← Finset.add_sum_erase _ _ hwS]
        have hstep : ∀ v ∈ S',
            (G.neighborFinset v ∩ S).card =
              (G.neighborFinset v ∩ S').card + (if G.Adj w v then 1 else 0) := by
          intro v hv
          have hv_ne : v ≠ w := Finset.ne_of_mem_erase hv
          by_cases hadj : G.Adj w v
          · rw [if_pos hadj]
            have hmem : w ∈ G.neighborFinset v ∩ S :=
              Finset.mem_inter.mpr ⟨(mem_neighborFinset G v w).mpr (SimpleGraph.Adj.symm hadj), hwS⟩
            have heq : (G.neighborFinset v ∩ S).erase w = G.neighborFinset v ∩ S' := by
              ext x
              simp [S', Finset.mem_erase, Finset.mem_inter]
              tauto
            rw [← heq, Finset.card_erase_add_one hmem]
          · rw [if_neg hadj, add_zero]
            congr 1
            ext x
            simp only [S', Finset.mem_inter, Finset.mem_erase, mem_neighborFinset]
            constructor
            · rintro ⟨hvx, hxS⟩
              refine ⟨hvx, ?_, hxS⟩
              rintro rfl
              exact hadj (SimpleGraph.Adj.symm hvx)
            · rintro ⟨hvx, _, hxS⟩
              exact ⟨hvx, hxS⟩
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
        have hcnt : ∑ v ∈ S', (if G.Adj w v then 1 else 0) = (G.neighborFinset w ∩ S).card := by
          rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext v
          simp only [S', Finset.mem_filter, Finset.mem_erase, Finset.mem_inter, mem_neighborFinset]
          constructor
          · rintro ⟨⟨_, hvS⟩, hwv⟩; exact ⟨hwv, hvS⟩
          · rintro ⟨hwv, hvS⟩; exact ⟨⟨(G.ne_of_adj hwv).symm, hvS⟩, hwv⟩
        rw [hcnt]
        omega
      have hsum' : 6 * S'.card + 14 ≤ ∑ v ∈ S', (G.neighborFinset v ∩ S').card := by
        omega
      rcases ih S'.card (by omega) S' hsum' rfl with ⟨T, hTS', hTmin, hTsum⟩
      exact ⟨T, hTS'.trans (Finset.erase_subset w S), hTmin, hTsum⟩

private lemma sum_deg_sq_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∑ v ∈ S, ∑ u ∈ G.neighborFinset v ∩ S, (G.neighborFinset u ∩ S).card =
      ∑ u ∈ S, (G.neighborFinset u ∩ S).card ^ 2 := by
  have h1 : ∀ v ∈ S,
      ∑ u ∈ G.neighborFinset v ∩ S, (G.neighborFinset u ∩ S).card =
        ∑ u ∈ S, if G.Adj v u then (G.neighborFinset u ∩ S).card else 0 := by
    intro v _
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext u
    simp [Finset.mem_inter, Finset.mem_filter, mem_neighborFinset, and_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h2 : ∑ v ∈ S, (if G.Adj v u then (G.neighborFinset u ∩ S).card else 0) =
      ∑ _v ∈ G.neighborFinset u ∩ S, (G.neighborFinset u ∩ S).card := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext v
    simp [Finset.mem_inter, Finset.mem_filter, mem_neighborFinset, G.adj_comm, and_comm]
  rw [h2, Finset.sum_const, smul_eq_mul, sq]

private lemma sum_deg_split_at_v {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {v : V} (hv : v ∈ S) :
    let A := G.neighborFinset v ∩ S
    let R := (S.erase v) \ A
    ∑ u ∈ A, (G.neighborFinset u ∩ S).card =
      A.card + ∑ u ∈ A, (G.neighborFinset u ∩ A).card +
        ∑ b ∈ R, (G.neighborFinset b ∩ A).card := by
  intro A R
  have hAR : ∑ u ∈ A, (G.neighborFinset u ∩ R).card = ∑ b ∈ R, (G.neighborFinset b ∩ A).card := by
    have hL : ∀ u ∈ A, (G.neighborFinset u ∩ R).card =
        ∑ b ∈ R, if G.Adj u b then 1 else 0 := by
      intro u _
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext b; simp [Finset.mem_inter, Finset.mem_filter, mem_neighborFinset, and_comm]
    have hR : ∀ b ∈ R, (G.neighborFinset b ∩ A).card =
        ∑ u ∈ A, if G.Adj u b then 1 else 0 := by
      intro b _
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext u; simp [Finset.mem_inter, Finset.mem_filter, mem_neighborFinset, G.adj_comm, and_comm]
    rw [Finset.sum_congr rfl hL, Finset.sum_comm, ← Finset.sum_congr rfl hR]
  rw [← hAR]
  have hpart : ∀ u ∈ A, (G.neighborFinset u ∩ S).card =
      1 + (G.neighborFinset u ∩ A).card + (G.neighborFinset u ∩ R).card := by
    intro u hu
    have huv : G.Adj u v := SimpleGraph.Adj.symm ((mem_neighborFinset G v u).mp (Finset.mem_inter.mp hu).1)
    have h1 : G.neighborFinset u ∩ S =
        insert v ((G.neighborFinset u ∩ A) ∪ (G.neighborFinset u ∩ R)) := by
      ext x
      simp only [A, R, Finset.mem_inter, Finset.mem_insert, Finset.mem_union,
        Finset.mem_sdiff, Finset.mem_erase, mem_neighborFinset]
      constructor
      · rintro ⟨hux, hxS⟩
        by_cases hxv : x = v
        · exact Or.inl hxv
        · by_cases hvx : G.Adj v x
          · exact Or.inr (Or.inl ⟨hux, hvx, hxS⟩)
          · refine Or.inr (Or.inr ⟨hux, ⟨hxv, hxS⟩, ?_⟩)
            intro h; exact hvx h.1
      · rintro (rfl | ⟨hux, _, hxS⟩ | ⟨hux, ⟨_, hxS⟩, _⟩)
        · exact ⟨huv, hv⟩
        · exact ⟨hux, hxS⟩
        · exact ⟨hux, hxS⟩
    have hv_not_mem : v ∉ (G.neighborFinset u ∩ A) ∪ (G.neighborFinset u ∩ R) := by
      simp [A, R]
    have hdisj : Disjoint (G.neighborFinset u ∩ A) (G.neighborFinset u ∩ R) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).2).2 (Finset.mem_inter.mp hx1).2
    rw [h1, Finset.card_insert_of_notMem hv_not_mem, Finset.card_union_of_disjoint hdisj]
    omega
  rw [Finset.sum_congr rfl hpart, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp

private lemma no_p4_nbr_in_L2plus {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : ¬ cycleGraph 6 ⊑ G)
    (S : Finset V) {v : V}
    {p1 p2 p3 p4 b : V}
    (hp1 : p1 ∈ G.neighborFinset v ∩ S) (hp2 : p2 ∈ G.neighborFinset v ∩ S)
    (hp3 : p3 ∈ G.neighborFinset v ∩ S) (hp4 : p4 ∈ G.neighborFinset v ∩ S)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4)
    (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (e12 : G.Adj p1 p2) (e23 : G.Adj p2 p3) (e34 : G.Adj p3 p4)
    (hbR : b ∈ (S.erase v) \ (G.neighborFinset v ∩ S))
    (hb2 : 2 ≤ (G.neighborFinset b ∩ (G.neighborFinset v ∩ S)).card)
    (hbp : G.Adj b p1 ∨ G.Adj b p2 ∨ G.Adj b p3 ∨ G.Adj b p4) : False := by
  let A := G.neighborFinset v ∩ S
  have hvp1 : G.Adj v p1 := (mem_neighborFinset G v p1).mp (Finset.mem_inter.mp hp1).1
  have hvp2 : G.Adj v p2 := (mem_neighborFinset G v p2).mp (Finset.mem_inter.mp hp2).1
  have hvp3 : G.Adj v p3 := (mem_neighborFinset G v p3).mp (Finset.mem_inter.mp hp3).1
  have hvp4 : G.Adj v p4 := (mem_neighborFinset G v p4).mp (Finset.mem_inter.mp hp4).1
  have hbv : b ≠ v := Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hbR).1
  have hbA : b ∉ A := (Finset.mem_sdiff.mp hbR).2
  have hne_b : ∀ a ∈ A, a ≠ b := fun a ha h => hbA (h ▸ ha)
  have hne_v : ∀ a ∈ A, v ≠ a := fun a ha => G.ne_of_adj ((mem_neighborFinset G v a).mp (Finset.mem_inter.mp ha).1)
  -- Helper for endpoint p1 and interior p2, generalized to any P4
  have h_end : ∀ q1 q2 q3 q4 : V,
      q1 ∈ A → q2 ∈ A → q3 ∈ A → q4 ∈ A →
      q1 ≠ q2 → q1 ≠ q3 → q1 ≠ q4 → q2 ≠ q3 → q2 ≠ q4 → q3 ≠ q4 →
      G.Adj q1 q2 → G.Adj q2 q3 → G.Adj q3 q4 → G.Adj b q1 → False := by
    intro q1 q2 q3 q4 hq1 hq2 hq3 hq4 g12 g13 g14 g23 g24 g34 f12 f23 f34 hbq1
    have hmem1 : q1 ∈ G.neighborFinset b ∩ A :=
      Finset.mem_inter.mpr ⟨(mem_neighborFinset G b q1).mpr hbq1, hq1⟩
    have hpos : 0 < ((G.neighborFinset b ∩ A).erase q1).card := by
      rw [Finset.card_erase_of_mem hmem1]; dsimp only [A]; omega
    obtain ⟨a', ha'⟩ := Finset.card_pos.mp hpos
    have ha'ne1 : a' ≠ q1 := Finset.ne_of_mem_erase ha'
    have ha'in := Finset.mem_inter.mp (Finset.mem_of_mem_erase ha')
    have hba' : G.Adj b a' := (mem_neighborFinset G b a').mp ha'in.1
    have ha'A : a' ∈ A := ha'in.2
    have hva' : G.Adj v a' := (mem_neighborFinset G v a').mp (Finset.mem_inter.mp ha'A).1
    have hvq1 : G.Adj v q1 := (mem_neighborFinset G v q1).mp (Finset.mem_inter.mp hq1).1
    have hvq2 : G.Adj v q2 := (mem_neighborFinset G v q2).mp (Finset.mem_inter.mp hq2).1
    have hvq3 : G.Adj v q3 := (mem_neighborFinset G v q3).mp (Finset.mem_inter.mp hq3).1
    have hvq4 : G.Adj v q4 := (mem_neighborFinset G v q4).mp (Finset.mem_inter.mp hq4).1
    by_cases c2 : a' = q2
    · subst a'
      -- v - q4 - q3 - q2 - b - q1 - v
      exact hfree (six_cycle_of_vertices
        (hne_v q4 hq4) (hne_v q3 hq3) (hne_v q2 hq2) hbv.symm (hne_v q1 hq1)
        g34.symm g24.symm (hne_b q4 hq4) g14.symm
        g23.symm (hne_b q3 hq3) g13.symm
        (hne_b q2 hq2) g12.symm (hne_b q1 hq1).symm
        hvq4 (SimpleGraph.Adj.symm f34) (SimpleGraph.Adj.symm f23) (SimpleGraph.Adj.symm hba') hbq1 (SimpleGraph.Adj.symm hvq1))
    by_cases c3 : a' = q3
    · subst a'
      -- v - q4 - q3 - b - q1 - q2 - v
      exact hfree (six_cycle_of_vertices
        (hne_v q4 hq4) (hne_v q3 hq3) hbv.symm (hne_v q1 hq1) (hne_v q2 hq2)
        g34.symm (hne_b q4 hq4) g14.symm g24.symm
        (hne_b q3 hq3) g13.symm g23.symm
        (hne_b q1 hq1).symm (hne_b q2 hq2).symm g12
        hvq4 (SimpleGraph.Adj.symm f34) (SimpleGraph.Adj.symm hba') hbq1 f12 (SimpleGraph.Adj.symm hvq2))
    by_cases c4 : a' = q4
    · subst a'
      -- v - q4 - b - q1 - q2 - q3 - v
      exact hfree (six_cycle_of_vertices
        (hne_v q4 hq4) hbv.symm (hne_v q1 hq1) (hne_v q2 hq2) (hne_v q3 hq3)
        (hne_b q4 hq4) g14.symm g24.symm g34.symm
        (hne_b q1 hq1).symm (hne_b q2 hq2).symm (hne_b q3 hq3).symm
        g12 g13 g23
        hvq4 (SimpleGraph.Adj.symm hba') hbq1 f12 f23 (SimpleGraph.Adj.symm hvq3))
    · -- a' ∉ {q1, q2, q3, q4}: v - a' - b - q1 - q2 - q3 - v
      exact hfree (six_cycle_of_vertices
        (hne_v a' ha'A) hbv.symm (hne_v q1 hq1) (hne_v q2 hq2) (hne_v q3 hq3)
        (hne_b a' ha'A) ha'ne1 c2 c3
        (hne_b q1 hq1).symm (hne_b q2 hq2).symm (hne_b q3 hq3).symm
        g12 g13 g23
        hva' (SimpleGraph.Adj.symm hba') hbq1 f12 f23 (SimpleGraph.Adj.symm hvq3))
  have h_mid : ∀ q1 q2 q3 q4 : V,
      q1 ∈ A → q2 ∈ A → q3 ∈ A → q4 ∈ A →
      q1 ≠ q2 → q1 ≠ q3 → q1 ≠ q4 → q2 ≠ q3 → q2 ≠ q4 → q3 ≠ q4 →
      G.Adj q1 q2 → G.Adj q2 q3 → G.Adj q3 q4 → G.Adj b q2 → False := by
    intro q1 q2 q3 q4 hq1 hq2 hq3 hq4 g12 g13 g14 g23 g24 g34 f12 f23 f34 hbq2
    have hmem2 : q2 ∈ G.neighborFinset b ∩ A :=
      Finset.mem_inter.mpr ⟨(mem_neighborFinset G b q2).mpr hbq2, hq2⟩
    have hpos : 0 < ((G.neighborFinset b ∩ A).erase q2).card := by
      rw [Finset.card_erase_of_mem hmem2]; dsimp only [A]; omega
    obtain ⟨a', ha'⟩ := Finset.card_pos.mp hpos
    have ha'ne2 : a' ≠ q2 := Finset.ne_of_mem_erase ha'
    have ha'in := Finset.mem_inter.mp (Finset.mem_of_mem_erase ha')
    have hba' : G.Adj b a' := (mem_neighborFinset G b a').mp ha'in.1
    have ha'A : a' ∈ A := ha'in.2
    have hva' : G.Adj v a' := (mem_neighborFinset G v a').mp (Finset.mem_inter.mp ha'A).1
    have hvq1 : G.Adj v q1 := (mem_neighborFinset G v q1).mp (Finset.mem_inter.mp hq1).1
    have hvq4 : G.Adj v q4 := (mem_neighborFinset G v q4).mp (Finset.mem_inter.mp hq4).1
    by_cases c1 : a' = q1
    · subst a'
      exact h_end q1 q2 q3 q4 hq1 hq2 hq3 hq4 g12 g13 g14 g23 g24 g34 f12 f23 f34 hba'
    by_cases c4 : a' = q4
    · subst a'
      exact h_end q4 q3 q2 q1 hq4 hq3 hq2 hq1 g34.symm g24.symm g14.symm g23.symm g13.symm g12.symm
        (SimpleGraph.Adj.symm f34) (SimpleGraph.Adj.symm f23) (SimpleGraph.Adj.symm f12) hba'
    by_cases c3 : a' = q3
    · subst a'
      -- v - q1 - q2 - b - q3 - q4 - v
      exact hfree (six_cycle_of_vertices
        (hne_v q1 hq1) (hne_v q2 hq2) hbv.symm (hne_v q3 hq3) (hne_v q4 hq4)
        g12 (hne_b q1 hq1) g13 g14
        (hne_b q2 hq2) g23 g24
        (hne_b q3 hq3).symm (hne_b q4 hq4).symm g34
        hvq1 f12 (SimpleGraph.Adj.symm hbq2) hba' f34 (SimpleGraph.Adj.symm hvq4))
    · -- a' ∉ {q1, q2, q3, q4}: v - a' - b - q2 - q3 - q4 - v
      exact hfree (six_cycle_of_vertices
        (hne_v a' ha'A) hbv.symm (hne_v q2 hq2) (hne_v q3 hq3) (hne_v q4 hq4)
        (hne_b a' ha'A) ha'ne2 c3 c4
        (hne_b q2 hq2).symm (hne_b q3 hq3).symm (hne_b q4 hq4).symm
        g23 g24 g34
        hva' (SimpleGraph.Adj.symm hba') hbq2 f23 f34 (SimpleGraph.Adj.symm hvq4))
  rcases hbp with h1 | h2 | h3 | h4
  · exact h_end p1 p2 p3 p4 hp1 hp2 hp3 hp4 h12 h13 h14 h23 h24 h34 e12 e23 e34 h1
  · exact h_mid p1 p2 p3 p4 hp1 hp2 hp3 hp4 h12 h13 h14 h23 h24 h34 e12 e23 e34 h2
  · exact h_mid p4 p3 p2 p1 hp4 hp3 hp2 hp1 h34.symm h24.symm h14.symm h23.symm h13.symm h12.symm
      (SimpleGraph.Adj.symm e34) (SimpleGraph.Adj.symm e23) (SimpleGraph.Adj.symm e12) h3
  · exact h_end p4 p3 p2 p1 hp4 hp3 hp2 hp1 h34.symm h24.symm h14.symm h23.symm h13.symm h12.symm
      (SimpleGraph.Adj.symm e34) (SimpleGraph.Adj.symm e23) (SimpleGraph.Adj.symm e12) h4

-- Helper: splitting a closed subset C ⊆ A in the P5-free degree+U bound
private lemma closed_subset_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A U C : Finset V) (hCA : C ⊆ A)
    (hclosed : ∀ c ∈ C, ∀ z ∈ A, G.Adj c z → z ∈ C) :
    ∑ a ∈ A, (G.neighborFinset a ∩ A).card + U.card =
      (∑ c ∈ C, (G.neighborFinset c ∩ A).card + (U ∩ C).card) +
      (∑ a ∈ A \ C, (G.neighborFinset a ∩ (A \ C)).card + (U \ C).card) := by
  have hsum_split : ∑ a ∈ A, (G.neighborFinset a ∩ A).card =
      ∑ c ∈ C, (G.neighborFinset c ∩ A).card +
      ∑ a ∈ A \ C, (G.neighborFinset a ∩ A).card := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hCA]
  have hrem : ∑ a ∈ A \ C, (G.neighborFinset a ∩ A).card =
      ∑ a ∈ A \ C, (G.neighborFinset a ∩ (A \ C)).card := by
    refine Finset.sum_congr rfl fun a ha => ?_
    congr 1
    ext z
    simp only [Finset.mem_inter, Finset.mem_sdiff, mem_neighborFinset]
    constructor
    · rintro ⟨haz, hzA⟩
      refine ⟨haz, hzA, ?_⟩
      intro hzC
      exact (Finset.mem_sdiff.mp ha).2 (hclosed z hzC a (Finset.mem_sdiff.mp ha).1 (SimpleGraph.Adj.symm haz))
    · rintro ⟨haz, hzA, _⟩; exact ⟨haz, hzA⟩
  have hU_split : U.card = (U ∩ C).card + (U \ C).card := by
    have hdisj : Disjoint (U ∩ C) (U \ C) :=
      Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have heq : (U ∩ C) ∪ (U \ C) = U := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, heq]
  omega

private lemma p4_big_component_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V)
    (hnoP5 : ∀ q1 ∈ A, ∀ q2 ∈ A, ∀ q3 ∈ A, ∀ q4 ∈ A, ∀ q5 ∈ A,
      q1 ≠ q2 → q1 ≠ q3 → q1 ≠ q4 → q1 ≠ q5 →
      q2 ≠ q3 → q2 ≠ q4 → q2 ≠ q5 → q3 ≠ q4 → q3 ≠ q5 → q4 ≠ q5 →
      G.Adj q1 q2 → G.Adj q2 q3 → G.Adj q3 q4 → G.Adj q4 q5 → False)
    {a1 a2 a3 a4 x : V}
    (ha1 : a1 ∈ A) (ha2 : a2 ∈ A) (ha3 : a3 ∈ A) (ha4 : a4 ∈ A) (hx : x ∈ A)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h14 : a1 ≠ a4)
    (h23 : a2 ≠ a3) (h24 : a2 ≠ a4) (h34 : a3 ≠ a4)
    (hx1 : x ≠ a1) (hx2 : x ≠ a2) (hx3 : x ≠ a3) (hx4 : x ≠ a4)
    (e12 : G.Adj a1 a2) (e23 : G.Adj a2 a3) (e34 : G.Adj a3 a4) (ex2 : G.Adj x a2) :
    let L2 := (G.neighborFinset a2 ∩ A).erase a3
    let L3 := (G.neighborFinset a3 ∩ A).erase a2
    let C := insert a2 (insert a3 (L2 ∪ L3))
    C ⊆ A ∧ C.Nonempty ∧
    (∀ c ∈ C, ∀ z ∈ A, G.Adj c z → z ∈ C) ∧
    ∑ c ∈ C, (G.neighborFinset c ∩ A).card ≤ 2 * C.card := by
  intro L2 L3 C
  have hL2A : L2 ⊆ A := fun u hu => (Finset.mem_inter.mp (Finset.mem_of_mem_erase hu)).2
  have hL3A : L3 ⊆ A := fun u hu => (Finset.mem_inter.mp (Finset.mem_of_mem_erase hu)).2
  have hCA : C ⊆ A := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_union] at hc
    rcases hc with rfl | rfl | h | h
    · exact ha2
    · exact ha3
    · exact hL2A h
    · exact hL3A h
  have hCne : C.Nonempty := ⟨a2, by simp [C]⟩
  have ha1L2 : a1 ∈ L2 := Finset.mem_erase.mpr ⟨h13, Finset.mem_inter.mpr ⟨(mem_neighborFinset G a2 a1).mpr (SimpleGraph.Adj.symm e12), ha1⟩⟩
  have hxL2 : x ∈ L2 := Finset.mem_erase.mpr ⟨hx3, Finset.mem_inter.mpr ⟨(mem_neighborFinset G a2 x).mpr (SimpleGraph.Adj.symm ex2), hx⟩⟩
  have ha4L3 : a4 ∈ L3 := Finset.mem_erase.mpr ⟨h24.symm, Finset.mem_inter.mpr ⟨(mem_neighborFinset G a3 a4).mpr e34, ha4⟩⟩
  have hL2_adj : ∀ u ∈ L2, G.Adj a2 u ∧ u ≠ a2 ∧ u ≠ a3 ∧ u ∈ A := by
    intro u hu
    have hu1 := Finset.mem_erase.mp hu
    have hu2 := Finset.mem_inter.mp hu1.2
    have hadj := (mem_neighborFinset G a2 u).mp hu2.1
    exact ⟨hadj, (G.ne_of_adj hadj).symm, hu1.1, hu2.2⟩
  have hL3_adj : ∀ w ∈ L3, G.Adj a3 w ∧ w ≠ a3 ∧ w ≠ a2 ∧ w ∈ A := by
    intro w hw
    have hw1 := Finset.mem_erase.mp hw
    have hw2 := Finset.mem_inter.mp hw1.2
    have hadj := (mem_neighborFinset G a3 w).mp hw2.1
    exact ⟨hadj, (G.ne_of_adj hadj).symm, hw1.1, hw2.2⟩
  have h_inter : ∀ w ∈ L2, w ∈ L3 → w = a4 := by
    intro w hw2 hw3
    by_contra hwa4
    obtain ⟨h2w, hwa2, hwa3, hwA⟩ := hL2_adj w hw2
    obtain ⟨h3w, _, _, _⟩ := hL3_adj w hw3
    by_cases hwa1 : w = a1
    · subst w
      -- x - a2 - a1 - a3 - a4
      exact hnoP5 x hx a2 ha2 a1 ha1 a3 ha3 a4 ha4
        hx2 hx1 hx3 hx4 h12.symm h23 h24 h13 h14 h34
        ex2 (SimpleGraph.Adj.symm e12) (SimpleGraph.Adj.symm h3w) e34
    · -- a1 - a2 - w - a3 - a4
      exact hnoP5 a1 ha1 a2 ha2 w hwA a3 ha3 a4 ha4
        h12 (Ne.symm hwa1) h13 h14 hwa2.symm h23 h24 hwa3 hwa4 h34
        e12 h2w (SimpleGraph.Adj.symm h3w) e34
  by_cases ha4L2 : a4 ∈ L2
  · -- Subcase (i): a4 ∈ L2 (triangle a2-a3-a4)
    have h24adj : G.Adj a2 a4 := (hL2_adj a4 ha4L2).1
    have hL3_eq : L3 = {a4} := by
      ext y
      simp only [Finset.mem_singleton]
      constructor
      · intro hy
        by_contra hya4
        obtain ⟨h3y, hya3, hya2, hyA⟩ := hL3_adj y hy
        have hy_not_L2 : y ∉ L2 := fun h => hya4 (h_inter y h hy)
        have hyx : y ≠ x := fun h => hy_not_L2 (h ▸ hxL2)
        -- x - a2 - a4 - a3 - y
        exact hnoP5 x hx a2 ha2 a4 ha4 a3 ha3 y hyA
          hx2 hx4 hx3 hyx.symm h24 h23 hya2.symm h34.symm (Ne.symm hya4) hya3.symm
          ex2 h24adj (SimpleGraph.Adj.symm e34) h3y
      · rintro rfl; exact ha4L3
    have hu_deg1 : ∀ u ∈ L2.erase a4, G.neighborFinset u ∩ A = {a2} := by
      intro u hu
      have hua4 : u ≠ a4 := Finset.ne_of_mem_erase hu
      have huL2 : u ∈ L2 := Finset.mem_of_mem_erase hu
      obtain ⟨h2u, hua2, hua3, huA⟩ := hL2_adj u huL2
      ext z
      simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨huz, hzA⟩
        by_contra hza2
        have hzu : z ≠ u := (G.ne_of_adj huz).symm
        by_cases hza3 : z = a3
        · subst z
          have huL3 : u ∈ L3 := Finset.mem_erase.mpr ⟨hua2, Finset.mem_inter.mpr ⟨(mem_neighborFinset G a3 u).mpr (SimpleGraph.Adj.symm huz), huA⟩⟩
          exact hua4 (h_inter u huL2 huL3)
        by_cases hza4 : z = a4
        · subst z
          by_cases hua1 : u = a1
          · subst u
            -- x - a2 - a3 - a4 - a1
            exact hnoP5 x hx a2 ha2 a3 ha3 a4 ha4 a1 ha1
              hx2 hx3 hx4 hx1 h23 h24 h12.symm h34 h13.symm h14.symm
              ex2 e23 e34 (SimpleGraph.Adj.symm huz)
          · -- a1 - a2 - a3 - a4 - u
            exact hnoP5 a1 ha1 a2 ha2 a3 ha3 a4 ha4 u huA
              h12 h13 h14 (Ne.symm hua1) h23 h24 hua2.symm h34 hua3.symm hua4.symm
              e12 e23 e34 (SimpleGraph.Adj.symm huz)
        · -- z - u - a2 - a3 - a4
          exact hnoP5 z hzA u huA a2 ha2 a3 ha3 a4 ha4
            hzu hza2 hza3 hza4 hua2 hua3 hua4 h23 h24 h34
            (SimpleGraph.Adj.symm huz) (SimpleGraph.Adj.symm h2u) e23 e34
      · rintro rfl; exact ⟨SimpleGraph.Adj.symm h2u, ha2⟩
    have ha4_nbr : G.neighborFinset a4 ∩ A = {a2, a3} := by
      ext z
      simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h4z, hzA⟩
        by_contra hnot
        push Not at hnot
        rcases hnot with ⟨hza2, hza3⟩
        have hza4 : z ≠ a4 := (G.ne_of_adj h4z).symm
        by_cases hzL2 : z ∈ L2.erase a4
        · have hmem : a4 ∈ G.neighborFinset z ∩ A := Finset.mem_inter.mpr ⟨(mem_neighborFinset G z a4).mpr (SimpleGraph.Adj.symm h4z), ha4⟩
          rw [hu_deg1 z hzL2, Finset.mem_singleton] at hmem
          exact h24.symm hmem
        · have hza1 : z ≠ a1 := fun h => hzL2 (h ▸ Finset.mem_erase.mpr ⟨h14, ha1L2⟩)
          -- a1 - a2 - a3 - a4 - z
          exact hnoP5 a1 ha1 a2 ha2 a3 ha3 a4 ha4 z hzA
            h12 h13 h14 hza1.symm h23 h24 hza2.symm h34 hza3.symm hza4.symm
            e12 e23 e34 h4z
      · rintro (rfl | rfl)
        · exact ⟨SimpleGraph.Adj.symm h24adj, ha2⟩
        · exact ⟨SimpleGraph.Adj.symm e34, ha3⟩
    have ha3_nbr : G.neighborFinset a3 ∩ A = {a2, a4} := by
      ext z
      simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h3z, hzA⟩
        by_cases hza2 : z = a2
        · exact Or.inl hza2
        · have hzL3 : z ∈ L3 := Finset.mem_erase.mpr ⟨hza2, Finset.mem_inter.mpr ⟨(mem_neighborFinset G a3 z).mpr h3z, hzA⟩⟩
          rw [hL3_eq, Finset.mem_singleton] at hzL3
          exact Or.inr hzL3
      · rintro (rfl | rfl)
        · exact ⟨SimpleGraph.Adj.symm e23, ha2⟩
        · exact ⟨e34, ha4⟩
    have ha2_nbr : G.neighborFinset a2 ∩ A = insert a3 L2 := by
      ext z
      simp only [L2, Finset.mem_insert, Finset.mem_erase, Finset.mem_inter, mem_neighborFinset]
      constructor
      · intro h; by_cases h3 : z = a3; exact Or.inl h3; exact Or.inr ⟨h3, h⟩
      · rintro (rfl | ⟨_, h⟩); exact ⟨e23, ha3⟩; exact h
    have hC_eq : C = insert a2 (insert a3 (insert a4 (L2.erase a4))) := by
      ext z
      simp only [C, hL3_eq, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
      constructor
      · rintro (rfl | rfl | h | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · by_cases h4 : z = a4
          · exact Or.inr (Or.inr (Or.inl h4))
          · exact Or.inr (Or.inr (Or.inr ⟨h4, h⟩))
        · exact Or.inr (Or.inr (Or.inl rfl))
      · rintro (rfl | rfl | rfl | ⟨_, h⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inr (Or.inl h))
    have hclosed : ∀ c ∈ C, ∀ z ∈ A, G.Adj c z → z ∈ C := by
      intro c hc z hzA hcz
      rw [hC_eq] at hc
      simp only [Finset.mem_insert] at hc
      rcases hc with hc | hc | hc | hc
      · subst c
        have hz : z ∈ insert a3 L2 := by rw [← ha2_nbr]; exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G a2 z).mpr hcz, hzA⟩
        simp only [Finset.mem_insert] at hz
        rcases hz with rfl | hz
        · simp [C]
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hz))
      · subst c
        have hz : z ∈ ({a2, a4} : Finset V) := by rw [← ha3_nbr]; exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G a3 z).mpr hcz, hzA⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp [C, ha4L2]
      · subst c
        have hz : z ∈ ({a2, a3} : Finset V) := by rw [← ha4_nbr]; exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G a4 z).mpr hcz, hzA⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp [C]
      · have hz : z ∈ ({a2} : Finset V) := by rw [← hu_deg1 c hc]; exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G c z).mpr hcz, hzA⟩
        rw [Finset.mem_singleton] at hz; subst hz; simp [C]
    refine ⟨hCA, hCne, hclosed, ?_⟩
    have ha2_not : a2 ∉ insert a3 (insert a4 (L2.erase a4)) := by
      simp only [Finset.mem_insert, Finset.mem_erase, not_or]
      exact ⟨h23, h24, fun h => (hL2_adj a2 h.2).2.1 rfl⟩
    have ha3_not : a3 ∉ insert a4 (L2.erase a4) := by
      simp only [Finset.mem_insert, Finset.mem_erase, not_or]
      exact ⟨h34, fun h => (hL2_adj a3 h.2).2.2.1 rfl⟩
    have ha4_not : a4 ∉ L2.erase a4 := Finset.notMem_erase a4 L2
    have hCcard : C.card = 3 + (L2.erase a4).card := by
      rw [hC_eq, Finset.card_insert_of_notMem ha2_not, Finset.card_insert_of_notMem ha3_not,
        Finset.card_insert_of_notMem ha4_not]; omega
    have hsumC : ∑ c ∈ C, (G.neighborFinset c ∩ A).card =
        (G.neighborFinset a2 ∩ A).card + (G.neighborFinset a3 ∩ A).card +
        (G.neighborFinset a4 ∩ A).card + ∑ u ∈ L2.erase a4, (G.neighborFinset u ∩ A).card := by
      rw [hC_eq, Finset.sum_insert ha2_not, Finset.sum_insert ha3_not, Finset.sum_insert ha4_not]
      omega
    have hdeg2 : (G.neighborFinset a2 ∩ A).card = 1 + L2.card := by
      have hnot : a3 ∉ L2 := Finset.notMem_erase a3 _
      rw [ha2_nbr, Finset.card_insert_of_notMem hnot]; omega
    have hL2card : L2.card = 1 + (L2.erase a4).card := by
      have := Finset.card_erase_add_one ha4L2; omega
    have hdeg3 : (G.neighborFinset a3 ∩ A).card = 2 := by
      rw [ha3_nbr, Finset.card_pair h24]
    have hdeg4 : (G.neighborFinset a4 ∩ A).card = 2 := by
      rw [ha4_nbr, Finset.card_pair h23]
    have hsum_rest : ∑ u ∈ L2.erase a4, (G.neighborFinset u ∩ A).card = (L2.erase a4).card := by
      trans ∑ _u ∈ L2.erase a4, 1
      · refine Finset.sum_congr rfl fun u hu => by rw [hu_deg1 u hu, Finset.card_singleton]
      · simp
    omega
  · -- Subcase (ii): a4 ∉ L2, so L2 and L3 are disjoint!
    have hdisj23 : Disjoint L2 L3 := by
      rw [Finset.disjoint_left]
      intro w hw2 hw3
      exact ha4L2 ((h_inter w hw2 hw3) ▸ hw2)
    have hu_deg1 : ∀ u ∈ L2, G.neighborFinset u ∩ A = {a2} := by
      intro u hu
      obtain ⟨h2u, hua2, hua3, huA⟩ := hL2_adj u hu
      ext z
      simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨huz, hzA⟩
        by_contra hza2
        have hzu : z ≠ u := (G.ne_of_adj huz).symm
        by_cases hza3 : z = a3
        · subst z
          have huL3 : u ∈ L3 := Finset.mem_erase.mpr ⟨hua2, Finset.mem_inter.mpr ⟨(mem_neighborFinset G a3 u).mpr (SimpleGraph.Adj.symm huz), huA⟩⟩
          exact Finset.disjoint_left.mp hdisj23 hu huL3
        by_cases hzL3 : z ∈ L3
        · obtain ⟨h3z, _, _, _⟩ := hL3_adj z hzL3
          have hza1 : z ≠ a1 := fun h => Finset.disjoint_left.mp hdisj23 ha1L2 (h ▸ hzL3)
          have hzx : z ≠ x := fun h => Finset.disjoint_left.mp hdisj23 hxL2 (h ▸ hzL3)
          by_cases hua1 : u = a1
          · subst u
            -- x - a2 - a1 - z - a3
            exact hnoP5 x hx a2 ha2 a1 ha1 z hzA a3 ha3
              hx2 hx1 hzx.symm hx3 h12.symm (Ne.symm hza2) h23 hzu.symm h13 hza3
              ex2 (SimpleGraph.Adj.symm e12) huz (SimpleGraph.Adj.symm h3z)
          · -- a1 - a2 - u - z - a3
            exact hnoP5 a1 ha1 a2 ha2 u huA z hzA a3 ha3
              h12 (Ne.symm hua1) hza1.symm h13 hua2.symm (Ne.symm hza2) h23 hzu.symm hua3 hza3
              e12 h2u huz (SimpleGraph.Adj.symm h3z)
        · have hza4 : z ≠ a4 := fun h => hzL3 (h ▸ ha4L3)
          have hua4 : u ≠ a4 := fun h => ha4L2 (h ▸ hu)
          -- z - u - a2 - a3 - a4
          exact hnoP5 z hzA u huA a2 ha2 a3 ha3 a4 ha4
            hzu hza2 hza3 hza4 hua2 hua3 hua4 h23 h24 h34
            (SimpleGraph.Adj.symm huz) (SimpleGraph.Adj.symm h2u) e23 e34
      · rintro rfl; exact ⟨SimpleGraph.Adj.symm h2u, ha2⟩
    have hw_deg1 : ∀ w ∈ L3, G.neighborFinset w ∩ A = {a3} := by
      intro w hw
      obtain ⟨h3w, hwa3, hwa2, hwA⟩ := hL3_adj w hw
      ext z
      simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨hwz, hzA⟩
        by_contra hza3
        have hzw : z ≠ w := (G.ne_of_adj hwz).symm
        by_cases hza2 : z = a2
        · subst z
          have hwL2 : w ∈ L2 := Finset.mem_erase.mpr ⟨hwa3, Finset.mem_inter.mpr ⟨(mem_neighborFinset G a2 w).mpr (SimpleGraph.Adj.symm hwz), hwA⟩⟩
          exact Finset.disjoint_left.mp hdisj23 hwL2 hw
        by_cases hzL2 : z ∈ L2
        · have hmem : w ∈ G.neighborFinset z ∩ A := Finset.mem_inter.mpr ⟨(mem_neighborFinset G z w).mpr (SimpleGraph.Adj.symm hwz), hwA⟩
          rw [hu_deg1 z hzL2, Finset.mem_singleton] at hmem
          exact hwa2 hmem
        · have hza1 : z ≠ a1 := fun h => hzL2 (h ▸ ha1L2)
          have hwa1 : w ≠ a1 := fun h => Finset.disjoint_left.mp hdisj23 ha1L2 (h ▸ hw)
          -- a1 - a2 - a3 - w - z
          exact hnoP5 a1 ha1 a2 ha2 a3 ha3 w hwA z hzA
            h12 h13 hwa1.symm hza1.symm h23 hwa2.symm (Ne.symm hza2) hwa3.symm (Ne.symm hza3) hzw.symm
            e12 e23 h3w hwz
      · rintro rfl; exact ⟨SimpleGraph.Adj.symm h3w, ha3⟩
    have ha2_nbr : G.neighborFinset a2 ∩ A = insert a3 L2 := by
      ext z
      simp only [L2, Finset.mem_insert, Finset.mem_erase, Finset.mem_inter, mem_neighborFinset]
      constructor
      · intro h; by_cases h3 : z = a3; exact Or.inl h3; exact Or.inr ⟨h3, h⟩
      · rintro (rfl | ⟨_, h⟩); exact ⟨e23, ha3⟩; exact h
    have ha3_nbr : G.neighborFinset a3 ∩ A = insert a2 L3 := by
      ext z
      simp only [L3, Finset.mem_insert, Finset.mem_erase, Finset.mem_inter, mem_neighborFinset]
      constructor
      · intro h; by_cases h2 : z = a2; exact Or.inl h2; exact Or.inr ⟨h2, h⟩
      · rintro (rfl | ⟨_, h⟩); exact ⟨SimpleGraph.Adj.symm e23, ha2⟩; exact h
    have hclosed : ∀ c ∈ C, ∀ z ∈ A, G.Adj c z → z ∈ C := by
      intro c hc z hzA hcz
      simp only [C, Finset.mem_insert, Finset.mem_union] at hc
      rcases hc with hc | hc | hc | hc
      · subst c
        have hz : z ∈ insert a3 L2 := by rw [← ha2_nbr]; exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G a2 z).mpr hcz, hzA⟩
        simp only [Finset.mem_insert] at hz
        rcases hz with rfl | hz
        · simp [C]
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hz))
      · subst c
        have hz : z ∈ insert a2 L3 := by rw [← ha3_nbr]; exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G a3 z).mpr hcz, hzA⟩
        simp only [Finset.mem_insert] at hz
        rcases hz with rfl | hz
        · simp [C]
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hz))
      · have hz : z ∈ ({a2} : Finset V) := by rw [← hu_deg1 c hc]; exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G c z).mpr hcz, hzA⟩
        rw [Finset.mem_singleton] at hz; subst hz; simp [C]
      · have hz : z ∈ ({a3} : Finset V) := by rw [← hw_deg1 c hc]; exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G c z).mpr hcz, hzA⟩
        rw [Finset.mem_singleton] at hz; subst hz; simp [C]
    refine ⟨hCA, hCne, hclosed, ?_⟩
    have ha2_not : a2 ∉ insert a3 (L2 ∪ L3) := by
      simp only [Finset.mem_insert, Finset.mem_union, not_or]
      exact ⟨h23, fun h => (hL2_adj a2 h).2.1 rfl, fun h => (hL3_adj a2 h).2.2.1 rfl⟩
    have ha3_not : a3 ∉ L2 ∪ L3 := by
      simp only [Finset.mem_union, not_or]
      exact ⟨fun h => (hL2_adj a3 h).2.2.1 rfl, fun h => (hL3_adj a3 h).2.1 rfl⟩
    have hCcard : C.card = 2 + L2.card + L3.card := by
      rw [show C = insert a2 (insert a3 (L2 ∪ L3)) from rfl,
        Finset.card_insert_of_notMem ha2_not, Finset.card_insert_of_notMem ha3_not,
        Finset.card_union_of_disjoint hdisj23]
      omega
    have hsumC : ∑ c ∈ C, (G.neighborFinset c ∩ A).card =
        (G.neighborFinset a2 ∩ A).card + (G.neighborFinset a3 ∩ A).card +
        ∑ u ∈ L2, (G.neighborFinset u ∩ A).card + ∑ w ∈ L3, (G.neighborFinset w ∩ A).card := by
      rw [show C = insert a2 (insert a3 (L2 ∪ L3)) from rfl,
        Finset.sum_insert ha2_not, Finset.sum_insert ha3_not,
        Finset.sum_union hdisj23]
      omega
    have hdeg2 : (G.neighborFinset a2 ∩ A).card = 1 + L2.card := by
      have hnot : a3 ∉ L2 := Finset.notMem_erase a3 _
      rw [ha2_nbr, Finset.card_insert_of_notMem hnot]; omega
    have hdeg3 : (G.neighborFinset a3 ∩ A).card = 1 + L3.card := by
      have hnot : a2 ∉ L3 := Finset.notMem_erase a2 _
      rw [ha3_nbr, Finset.card_insert_of_notMem hnot]; omega
    have hsum2 : ∑ u ∈ L2, (G.neighborFinset u ∩ A).card = L2.card := by
      trans ∑ _u ∈ L2, 1
      · refine Finset.sum_congr rfl fun u hu => by rw [hu_deg1 u hu, Finset.card_singleton]
      · simp
    have hsum3 : ∑ w ∈ L3, (G.neighborFinset w ∩ A).card = L3.card := by
      trans ∑ _w ∈ L3, 1
      · refine Finset.sum_congr rfl fun w hw => by rw [hw_deg1 w hw, Finset.card_singleton]
      · simp
    omega

private lemma p5_free_deg_plus_non_p4_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A U : Finset V) (hUA : U ⊆ A)
    (hnoP5 : ∀ q1 ∈ A, ∀ q2 ∈ A, ∀ q3 ∈ A, ∀ q4 ∈ A, ∀ q5 ∈ A,
      q1 ≠ q2 → q1 ≠ q3 → q1 ≠ q4 → q1 ≠ q5 →
      q2 ≠ q3 → q2 ≠ q4 → q2 ≠ q5 → q3 ≠ q4 → q3 ≠ q5 → q4 ≠ q5 →
      G.Adj q1 q2 → G.Adj q2 q3 → G.Adj q3 q4 → G.Adj q4 q5 → False)
    (hU_noP4 : ∀ p1 ∈ A, ∀ p2 ∈ A, ∀ p3 ∈ A, ∀ p4 ∈ A,
      p1 ≠ p2 → p1 ≠ p3 → p1 ≠ p4 → p2 ≠ p3 → p2 ≠ p4 → p3 ≠ p4 →
      G.Adj p1 p2 → G.Adj p2 p3 → G.Adj p3 p4 →
      p1 ∉ U ∧ p2 ∉ U ∧ p3 ∉ U ∧ p4 ∉ U) :
    ∑ a ∈ A, (G.neighborFinset a ∩ A).card + U.card ≤ 3 * A.card := by
  induction hn : A.card using Nat.strong_induction_on generalizing A U with
  | h n ih =>
    -- Helper to apply IH on A \ C for any nonempty closed C ⊆ A
    have hstep_ih : ∀ C ⊆ A, C.Nonempty → (∀ c ∈ C, ∀ z ∈ A, G.Adj c z → z ∈ C) →
        ∑ c ∈ C, (G.neighborFinset c ∩ A).card + (U ∩ C).card ≤ 3 * C.card →
        ∑ a ∈ A, (G.neighborFinset a ∩ A).card + U.card ≤ 3 * n := by
      intro C hCA hCne hclosed hCbound
      have hcard_lt : (A \ C).card < n := by
        rw [← hn, Finset.card_sdiff_of_subset hCA]
        have := Finset.card_pos.mpr hCne
        have := Finset.card_le_card hCA
        omega
      have hsub_ih := ih (A \ C).card hcard_lt (A \ C) (U \ C)
        (Finset.sdiff_subset_sdiff hUA Finset.Subset.rfl)
        (fun q1 hq1 q2 hq2 q3 hq3 q4 hq4 q5 hq5 =>
          hnoP5 q1 (Finset.sdiff_subset hq1) q2 (Finset.sdiff_subset hq2)
            q3 (Finset.sdiff_subset hq3) q4 (Finset.sdiff_subset hq4) q5 (Finset.sdiff_subset hq5))
        (fun p1 hp1 p2 hp2 p3 hp3 p4 hp4 d12 d13 d14 d23 d24 d34 e12 e23 e34 => by
          have h := hU_noP4 p1 (Finset.sdiff_subset hp1) p2 (Finset.sdiff_subset hp2)
            p3 (Finset.sdiff_subset hp3) p4 (Finset.sdiff_subset hp4) d12 d13 d14 d23 d24 d34 e12 e23 e34
          exact ⟨fun hc => h.1 (Finset.sdiff_subset hc), fun hc => h.2.1 (Finset.sdiff_subset hc),
            fun hc => h.2.2.1 (Finset.sdiff_subset hc), fun hc => h.2.2.2 (Finset.sdiff_subset hc)⟩)
        rfl
      have hsplit := closed_subset_step G A U C hCA hclosed
      have hcard_add : C.card + (A \ C).card = A.card := by
        rw [Finset.card_sdiff_of_subset hCA]
        have := Finset.card_le_card hCA; omega
      omega
    -- Check if there is a P4 in A
    by_cases hP4 : ∃ a1 ∈ A, ∃ a2 ∈ A, ∃ a3 ∈ A, ∃ a4 ∈ A,
        a1 ≠ a2 ∧ a1 ≠ a3 ∧ a1 ≠ a4 ∧ a2 ≠ a3 ∧ a2 ≠ a4 ∧ a3 ≠ a4 ∧
        G.Adj a1 a2 ∧ G.Adj a2 a3 ∧ G.Adj a3 a4
    · rcases hP4 with ⟨a1, ha1, a2, ha2, a3, ha3, a4, ha4, h12, h13, h14, h23, h24, h34, e12, e23, e34⟩
      let L2 := (G.neighborFinset a2 ∩ A).erase a3
      let L3 := (G.neighborFinset a3 ∩ A).erase a2
      by_cases hx : ∃ x ∈ L2, x ≠ a1 ∧ x ≠ a4
      · rcases hx with ⟨x, hxL2, hx1, hx4⟩
        have hxA : x ∈ A := (Finset.mem_inter.mp (Finset.mem_of_mem_erase hxL2)).2
        have ex2 : G.Adj x a2 := SimpleGraph.Adj.symm ((mem_neighborFinset G a2 x).mp (Finset.mem_inter.mp (Finset.mem_of_mem_erase hxL2)).1)
        have hx2 : x ≠ a2 := G.ne_of_adj ex2
        have hx3 : x ≠ a3 := Finset.ne_of_mem_erase hxL2
        have hbig := p4_big_component_bound G A hnoP5 ha1 ha2 ha3 ha4 hxA
          h12 h13 h14 h23 h24 h34 hx1 hx2 hx3 hx4 e12 e23 e34 ex2
        rcases hbig with ⟨hCA, hCne, hclosed, hdegC⟩
        have hUC : (U ∩ insert a2 (insert a3 (L2 ∪ L3))).card ≤ (insert a2 (insert a3 (L2 ∪ L3))).card :=
          Finset.card_le_card Finset.inter_subset_right
        dsimp only [L2, L3] at hUC
        exact hstep_ih _ hCA hCne hclosed (by omega)
      by_cases hy : ∃ y ∈ L3, y ≠ a1 ∧ y ≠ a4
      · rcases hy with ⟨y, hyL3, hy1, hy4⟩
        have hyA : y ∈ A := (Finset.mem_inter.mp (Finset.mem_of_mem_erase hyL3)).2
        have ey3 : G.Adj y a3 := SimpleGraph.Adj.symm ((mem_neighborFinset G a3 y).mp (Finset.mem_inter.mp (Finset.mem_of_mem_erase hyL3)).1)
        have hy3 : y ≠ a3 := G.ne_of_adj ey3
        have hy2 : y ≠ a2 := Finset.ne_of_mem_erase hyL3
        have hbig := p4_big_component_bound G A hnoP5 ha4 ha3 ha2 ha1 hyA
          h34.symm h24.symm h14.symm h23.symm h13.symm h12.symm hy4 hy3 hy2 hy1
          (SimpleGraph.Adj.symm e34) (SimpleGraph.Adj.symm e23) (SimpleGraph.Adj.symm e12) ey3
        rcases hbig with ⟨hCA, hCne, hclosed, hdegC⟩
        have hUC : (U ∩ insert a3 (insert a2 (L3 ∪ L2))).card ≤ (insert a3 (insert a2 (L3 ∪ L2))).card :=
          Finset.card_le_card Finset.inter_subset_right
        dsimp only [L2, L3] at hUC
        exact hstep_ih _ hCA hCne hclosed (by omega)
      · -- No extra neighbor of a2 or a3: C = {a1, a2, a3, a4} is closed!
        push Not at hx hy
        let C : Finset V := {a1, a2, a3, a4}
        have hCA : C ⊆ A := by
          intro c hc; simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl | rfl | rfl <;> assumption
        have hCne : C.Nonempty := ⟨a1, by simp [C]⟩
        have hclosed : ∀ c ∈ C, ∀ z ∈ A, G.Adj c z → z ∈ C := by
          intro c hc z hzA hcz
          simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc ⊢
          rcases hc with hc | hc | hc | hc
          · subst c
            by_contra hnot
            push Not at hnot
            rcases hnot with ⟨h1, h2, h3, h4⟩
            exact hnoP5 z hzA a1 ha1 a2 ha2 a3 ha3 a4 ha4
              h1 h2 h3 h4 h12 h13 h14 h23 h24 h34 (SimpleGraph.Adj.symm hcz) e12 e23 e34
          · subst c
            by_cases h3 : z = a3
            · exact Or.inr (Or.inr (Or.inl h3))
            · have hzL2 : z ∈ L2 := Finset.mem_erase.mpr ⟨h3, Finset.mem_inter.mpr ⟨(mem_neighborFinset G a2 z).mpr hcz, hzA⟩⟩
              by_cases h1 : z = a1
              · exact Or.inl h1
              · exact Or.inr (Or.inr (Or.inr (hx z hzL2 h1)))
          · subst c
            by_cases h2 : z = a2
            · exact Or.inr (Or.inl h2)
            · have hzL3 : z ∈ L3 := Finset.mem_erase.mpr ⟨h2, Finset.mem_inter.mpr ⟨(mem_neighborFinset G a3 z).mpr hcz, hzA⟩⟩
              by_cases h1 : z = a1
              · exact Or.inl h1
              · exact Or.inr (Or.inr (Or.inr (hy z hzL3 h1)))
          · subst c
            by_contra hnot
            push Not at hnot
            rcases hnot with ⟨h1, h2, h3, h4⟩
            exact hnoP5 a1 ha1 a2 ha2 a3 ha3 a4 ha4 z hzA
              h12 h13 h14 (Ne.symm h1) h23 h24 (Ne.symm h2) h34 (Ne.symm h3) (Ne.symm h4)
              e12 e23 e34 hcz
        have hCcard : C.card = 4 := by
          simp only [C]
          rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
            Finset.card_insert_of_notMem (by simp [h23, h24]),
            Finset.card_pair h34]
        have hUC : (U ∩ C).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          have hno := hU_noP4 a1 ha1 a2 ha2 a3 ha3 a4 ha4 h12 h13 h14 h23 h24 h34 e12 e23 e34
          intro c hc
          have hc1 := Finset.mem_inter.mp hc
          simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc1
          rcases hc1.2 with rfl | rfl | rfl | rfl
          · exact hno.1 hc1.1
          · exact hno.2.1 hc1.1
          · exact hno.2.2.1 hc1.1
          · exact hno.2.2.2 hc1.1
        have hdeg_le3 : ∀ c ∈ C, (G.neighborFinset c ∩ A).card ≤ 3 := by
          intro c hc
          have hsub : G.neighborFinset c ∩ A ⊆ C.erase c := by
            intro z hz
            have hz1 := Finset.mem_inter.mp hz
            have hcz := (mem_neighborFinset G c z).mp hz1.1
            exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hcz).symm, hclosed c hc z hz1.2 hcz⟩
          calc (G.neighborFinset c ∩ A).card ≤ (C.erase c).card := Finset.card_le_card hsub
            _ = C.card - 1 := Finset.card_erase_of_mem hc
            _ = 3 := by omega
        have hsum_le : ∑ c ∈ C, (G.neighborFinset c ∩ A).card ≤ 12 := by
          calc ∑ c ∈ C, (G.neighborFinset c ∩ A).card ≤ ∑ _c ∈ C, 3 := Finset.sum_le_sum hdeg_le3
            _ = C.card * 3 := by simp
            _ = 12 := by omega
        exact hstep_ih C hCA hCne hclosed (by omega)
    · -- No P4 in A
      push Not at hP4
      by_cases hdeg3 : ∃ u ∈ A, 3 ≤ (G.neighborFinset u ∩ A).card
      · rcases hdeg3 with ⟨u, huA, hdu⟩
        let N := G.neighborFinset u ∩ A
        let C := insert u N
        have hNA : N ⊆ A := Finset.inter_subset_right
        have hCA : C ⊆ A := Finset.insert_subset huA hNA
        have hCne : C.Nonempty := ⟨u, Finset.mem_insert_self u N⟩
        have hu_not_N : u ∉ N := by simp [N]
        have hw_deg1 : ∀ w ∈ N, G.neighborFinset w ∩ A = {u} := by
          intro w hw
          have hw1 := Finset.mem_inter.mp hw
          have huw : G.Adj u w := (mem_neighborFinset G u w).mp hw1.1
          have hwA : w ∈ A := hw1.2
          have hwu : w ≠ u := (G.ne_of_adj huw).symm
          ext z
          simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_singleton]
          constructor
          · rintro ⟨hwz, hzA⟩
            by_contra hzu
            have hzw : z ≠ w := (G.ne_of_adj hwz).symm
            have hpos : 0 < ((N.erase w).erase z).card := by
              have h1 : (N.erase w).card = N.card - 1 := Finset.card_erase_of_mem hw
              have h2 : (N.erase w).card - 1 ≤ ((N.erase w).erase z).card := Finset.pred_card_le_card_erase
              dsimp only [N] at h1 h2 ⊢
              omega
            obtain ⟨w', hw'⟩ := Finset.card_pos.mp hpos
            have hw'z : w' ≠ z := Finset.ne_of_mem_erase hw'
            have hw'w : w' ≠ w := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw')
            have hw'N : w' ∈ N := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw')
            have hw'1 := Finset.mem_inter.mp hw'N
            have huw' : G.Adj u w' := (mem_neighborFinset G u w').mp hw'1.1
            have hw'A : w' ∈ A := hw'1.2
            have hw'u : w' ≠ u := (G.ne_of_adj huw').symm
            exact hP4 w' hw'A u huA w hwA z hzA
              hw'u hw'w hw'z hwu.symm (Ne.symm hzu) hzw.symm (SimpleGraph.Adj.symm huw') huw hwz
          · rintro rfl; exact ⟨SimpleGraph.Adj.symm huw, huA⟩
        have hclosed : ∀ c ∈ C, ∀ z ∈ A, G.Adj c z → z ∈ C := by
          intro c hc z hzA hcz
          simp only [C, Finset.mem_insert] at hc
          rcases hc with hc | hc
          · subst c
            exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨(mem_neighborFinset G u z).mpr hcz, hzA⟩)
          · have hz : z ∈ ({u} : Finset V) := by
              rw [← hw_deg1 c hc]; exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G c z).mpr hcz, hzA⟩
            rw [Finset.mem_singleton] at hz; subst z; exact Finset.mem_insert_self u N
        have hCcard : C.card = 1 + N.card := by
          rw [Finset.card_insert_of_notMem hu_not_N]; omega
        have hsumC : ∑ c ∈ C, (G.neighborFinset c ∩ A).card = N.card + N.card := by
          rw [Finset.sum_insert hu_not_N]
          have hrest : ∑ w ∈ N, (G.neighborFinset w ∩ A).card = N.card := by
            trans ∑ _w ∈ N, 1
            · refine Finset.sum_congr rfl fun w hw => by rw [hw_deg1 w hw, Finset.card_singleton]
            · simp
          rw [hrest]
        have hUC : (U ∩ C).card ≤ C.card := Finset.card_le_card Finset.inter_subset_right
        exact hstep_ih C hCA hCne hclosed (by omega)
      · push Not at hdeg3
        have hsum_le : ∑ a ∈ A, (G.neighborFinset a ∩ A).card ≤ 2 * A.card := by
          calc ∑ a ∈ A, (G.neighborFinset a ∩ A).card
              ≤ ∑ _a ∈ A, 2 := Finset.sum_le_sum fun a ha => by have := hdeg3 a ha; omega
            _ = A.card * 2 := by simp
            _ = 2 * A.card := by omega
        have hU_le : U.card ≤ A.card := Finset.card_le_card hUA
        omega

private lemma local_deg_bound_c6 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hfree : ¬ cycleGraph 6 ⊑ G)
    (S : Finset V) (hmin : ∀ w ∈ S, 4 ≤ (G.neighborFinset w ∩ S).card)
    {v : V} (hv : v ∈ S) :
    let k := (S.filter fun w => (G.neighborFinset w ∩ S).card = 4).card
    3 * ∑ u ∈ G.neighborFinset v ∩ S, (G.neighborFinset u ∩ S).card ≤
      8 * (G.neighborFinset v ∩ S).card + 4 * (S.card - 1) + k := by
  intro k
  let A := G.neighborFinset v ∩ S
  let R := (S.erase v) \ A
  have hAS : A ⊆ S.erase v := by
    intro a ha
    have ha1 := Finset.mem_inter.mp ha
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((mem_neighborFinset G v a).mp ha1.1)).symm, ha1.2⟩
  have hRcard : R.card + A.card = S.card - 1 := by
    have h1 := Finset.card_sdiff_of_subset hAS
    have h2 := Finset.card_erase_of_mem hv
    have h3 := Finset.card_le_card hAS
    dsimp only [R] at h1 ⊢
    omega
  -- Partition R into B1, B2, B3
  let L2p := R.filter fun b => 2 ≤ (G.neighborFinset b ∩ A).card
  let B1 := R.filter fun b => (G.neighborFinset b ∩ A).card ≤ 1
  let B2 := L2p.filter fun b => ∃ b' ∈ L2p, b' ≠ b ∧ (G.neighborFinset b ∩ A ∩ (G.neighborFinset b' ∩ A)).Nonempty
  let B3 := L2p.filter fun b => ¬ ∃ b' ∈ L2p, b' ≠ b ∧ (G.neighborFinset b ∩ A ∩ (G.neighborFinset b' ∩ A)).Nonempty
  -- Helper: no C6 implies every b ∈ B2 has |N(b) ∩ A| = 2
  have hB2_deg2 : ∀ b ∈ B2, (G.neighborFinset b ∩ A).card = 2 := by
    intro b hb
    have hb1 := Finset.mem_filter.mp hb
    have hbL2p := hb1.1
    have hbR := (Finset.mem_filter.mp hbL2p).1
    have hge2 : 2 ≤ (G.neighborFinset b ∩ A).card := (Finset.mem_filter.mp hbL2p).2
    rcases hb1.2 with ⟨b', hb'L2p, hb'ne, ⟨a2, ha2⟩⟩
    have hb'R := (Finset.mem_filter.mp hb'L2p).1
    have hge2' : 2 ≤ (G.neighborFinset b' ∩ A).card := (Finset.mem_filter.mp hb'L2p).2
    have ha2_in := Finset.mem_inter.mp ha2
    have ha2_b := Finset.mem_inter.mp ha2_in.1
    have ha2_b' := Finset.mem_inter.mp ha2_in.2
    have ha2A : a2 ∈ A := ha2_b.2
    have hba2 : G.Adj b a2 := (mem_neighborFinset G b a2).mp ha2_b.1
    have hb'a2 : G.Adj b' a2 := (mem_neighborFinset G b' a2).mp ha2_b'.1
    by_contra hne2
    have hge3 : 3 ≤ (G.neighborFinset b ∩ A).card := by omega
    -- Pick a3 ∈ (N(b') ∩ A).erase a2
    have hpos3 : 0 < ((G.neighborFinset b' ∩ A).erase a2).card := by
      have := Finset.card_erase_of_mem ha2_in.2; omega
    obtain ⟨a3, ha3⟩ := Finset.card_pos.mp hpos3
    have ha3_ne2 : a3 ≠ a2 := Finset.ne_of_mem_erase ha3
    have ha3_in := Finset.mem_inter.mp (Finset.mem_of_mem_erase ha3)
    have hb'a3 : G.Adj b' a3 := (mem_neighborFinset G b' a3).mp ha3_in.1
    have ha3A : a3 ∈ A := ha3_in.2
    -- Pick a1 ∈ ((N(b) ∩ A).erase a2).erase a3
    have hpos1 : 0 < (((G.neighborFinset b ∩ A).erase a2).erase a3).card := by
      have h1 := Finset.card_erase_of_mem ha2_in.1
      have h2 := Finset.pred_card_le_card_erase (s := (G.neighborFinset b ∩ A).erase a2) (a := a3)
      omega
    obtain ⟨a1, ha1⟩ := Finset.card_pos.mp hpos1
    have ha1_ne3 : a1 ≠ a3 := Finset.ne_of_mem_erase ha1
    have ha1_ne2 : a1 ≠ a2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha1)
    have ha1_in := Finset.mem_inter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha1))
    have hba1 : G.Adj b a1 := (mem_neighborFinset G b a1).mp ha1_in.1
    have ha1A : a1 ∈ A := ha1_in.2
    -- Construct C6: v - a1 - b - a2 - b' - a3 - v
    have hbv : b ≠ v := Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hbR).1
    have hb'v : b' ≠ v := Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hb'R).1
    have hbA : b ∉ A := (Finset.mem_sdiff.mp hbR).2
    have hb'A : b' ∉ A := (Finset.mem_sdiff.mp hb'R).2
    have hva1 : G.Adj v a1 := (mem_neighborFinset G v a1).mp (Finset.mem_inter.mp ha1A).1
    have hva3 : G.Adj v a3 := (mem_neighborFinset G v a3).mp (Finset.mem_inter.mp ha3A).1
    have hva2 : G.Adj v a2 := (mem_neighborFinset G v a2).mp (Finset.mem_inter.mp ha2A).1
    exact hfree (six_cycle_of_vertices
      (G.ne_of_adj hva1) hbv.symm (G.ne_of_adj hva2) hb'v.symm (G.ne_of_adj hva3)
      (fun h => hbA (h ▸ ha1A)) ha1_ne2 (fun h => hb'A (h ▸ ha1A)) ha1_ne3
      (fun h => hbA (h.symm ▸ ha2A)) hb'ne.symm (fun h => hbA (h.symm ▸ ha3A))
      (fun h => hb'A (h ▸ ha2A)) ha3_ne2.symm (fun h => hb'A (h.symm ▸ ha3A))
      hva1 (SimpleGraph.Adj.symm hba1) hba2 (SimpleGraph.Adj.symm hb'a2) hb'a3 (SimpleGraph.Adj.symm hva3))
  -- Disjointness of N(b) ∩ R for b ∈ B2
  have hB2_disj : Set.PairwiseDisjoint (B2 : Set V) (fun b => G.neighborFinset b ∩ R) := by
    intro b1 hb1 b2 hb2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw1 hw2
    have hw1' := Finset.mem_inter.mp hw1
    have hw2' := Finset.mem_inter.mp hw2
    have hb1w : G.Adj b1 w := (mem_neighborFinset G b1 w).mp hw1'.1
    have hb2w : G.Adj b2 w := (mem_neighborFinset G b2 w).mp hw2'.1
    have hwR : w ∈ R := hw1'.2
    have hb1L2p := (Finset.mem_filter.mp hb1).1
    have hb2L2p := (Finset.mem_filter.mp hb2).1
    have hb1R := (Finset.mem_filter.mp hb1L2p).1
    have hb2R := (Finset.mem_filter.mp hb2L2p).1
    have hge1 : 2 ≤ (G.neighborFinset b1 ∩ A).card := (Finset.mem_filter.mp hb1L2p).2
    have hge2 : 2 ≤ (G.neighborFinset b2 ∩ A).card := (Finset.mem_filter.mp hb2L2p).2
    obtain ⟨a1, ha1⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset b1 ∩ A).card)
    have ha1' := Finset.mem_inter.mp ha1
    have hb1a1 : G.Adj b1 a1 := (mem_neighborFinset G b1 a1).mp ha1'.1
    have ha1A : a1 ∈ A := ha1'.2
    have hpos2 : 0 < ((G.neighborFinset b2 ∩ A).erase a1).card := by
      have := Finset.pred_card_le_card_erase (s := G.neighborFinset b2 ∩ A) (a := a1); omega
    obtain ⟨a2, ha2⟩ := Finset.card_pos.mp hpos2
    have ha2_ne1 : a2 ≠ a1 := Finset.ne_of_mem_erase ha2
    have ha2' := Finset.mem_inter.mp (Finset.mem_of_mem_erase ha2)
    have hb2a2 : G.Adj b2 a2 := (mem_neighborFinset G b2 a2).mp ha2'.1
    have ha2A : a2 ∈ A := ha2'.2
    have hv_ne_R : ∀ r ∈ R, v ≠ r := fun r hr => (Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hr).1).symm
    have hA_ne_R : ∀ a ∈ A, ∀ r ∈ R, a ≠ r := fun a ha r hr h => (Finset.mem_sdiff.mp hr).2 (h ▸ ha)
    have hva1 : G.Adj v a1 := (mem_neighborFinset G v a1).mp (Finset.mem_inter.mp ha1A).1
    have hva2 : G.Adj v a2 := (mem_neighborFinset G v a2).mp (Finset.mem_inter.mp ha2A).1
    -- v - a1 - b1 - w - b2 - a2 - v
    exact hfree (six_cycle_of_vertices
      (G.ne_of_adj hva1) (hv_ne_R b1 hb1R) (hv_ne_R w hwR) (hv_ne_R b2 hb2R) (G.ne_of_adj hva2)
      (hA_ne_R a1 ha1A b1 hb1R) (hA_ne_R a1 ha1A w hwR) (hA_ne_R a1 ha1A b2 hb2R) ha2_ne1.symm
      (G.ne_of_adj hb1w) hne (hA_ne_R a2 ha2A b1 hb1R).symm
      (G.ne_of_adj hb2w).symm (hA_ne_R a2 ha2A w hwR).symm (hA_ne_R a2 ha2A b2 hb2R).symm
      hva1 (SimpleGraph.Adj.symm hb1a1) hb1w (SimpleGraph.Adj.symm hb2w) hb2a2 (SimpleGraph.Adj.symm hva2))
  -- Bound 3 * B2.card ≤ R.card + k
  have hB2_card_bound : 3 * B2.card ≤ R.card + k := by
    have hbiU_sub : B2.biUnion (fun b => G.neighborFinset b ∩ R) ⊆ R := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨_, _, hx'⟩
      exact (Finset.mem_inter.mp hx').2
    have hsum_NR : ∑ b ∈ B2, (G.neighborFinset b ∩ R).card ≤ R.card := by
      rw [← Finset.card_biUnion hB2_disj]
      exact Finset.card_le_card hbiU_sub
    have hNR_eq : ∀ b ∈ B2, (G.neighborFinset b ∩ R).card + 2 = (G.neighborFinset b ∩ S).card := by
      intro b hb
      have hbR : b ∈ R := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
      have hbv : b ≠ v := Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hbR).1
      have hnot_vb : ¬ G.Adj b v := by
        intro h
        exact (Finset.mem_sdiff.mp hbR).2
          (Finset.mem_inter.mpr ⟨(mem_neighborFinset G v b).mpr (SimpleGraph.Adj.symm h),
            Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hbR).1⟩)
      have hunion : G.neighborFinset b ∩ S = (G.neighborFinset b ∩ A) ∪ (G.neighborFinset b ∩ R) := by
        ext x
        simp only [A, R, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase, mem_neighborFinset]
        constructor
        · rintro ⟨hbx, hxS⟩
          have hxv : x ≠ v := by rintro rfl; exact hnot_vb hbx
          by_cases hvx : G.Adj v x
          · exact Or.inl ⟨hbx, hvx, hxS⟩
          · exact Or.inr ⟨hbx, ⟨hxv, hxS⟩, fun h => hvx h.1⟩
        · rintro (⟨hbx, _, hxS⟩ | ⟨hbx, ⟨_, hxS⟩, _⟩) <;> exact ⟨hbx, hxS⟩
      have hdisj : Disjoint (G.neighborFinset b ∩ A) (G.neighborFinset b ∩ R) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).2).2 (Finset.mem_inter.mp hx1).2
      rw [hunion, Finset.card_union_of_disjoint hdisj, hB2_deg2 b hb]
      omega
    have hB2_sub_S : B2 ⊆ S := fun b hb =>
      Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1).1
    have hpt : ∀ b ∈ B2,
        3 ≤ (G.neighborFinset b ∩ R).card + (if (G.neighborFinset b ∩ S).card = 4 then 1 else 0) := by
      intro b hb
      have hd := hmin b (hB2_sub_S hb)
      have heq := hNR_eq b hb
      split_ifs <;> omega
    have hsum3 : 3 * B2.card ≤
        ∑ b ∈ B2, (G.neighborFinset b ∩ R).card +
        ∑ b ∈ B2, (if (G.neighborFinset b ∩ S).card = 4 then 1 else 0) := by
      calc 3 * B2.card = ∑ _b ∈ B2, 3 := by simp [mul_comm]
        _ ≤ ∑ b ∈ B2, ((G.neighborFinset b ∩ R).card +
            (if (G.neighborFinset b ∩ S).card = 4 then 1 else 0)) := Finset.sum_le_sum hpt
        _ = _ := Finset.sum_add_distrib
    have hk_bound : ∑ b ∈ B2, (if (G.neighborFinset b ∩ S).card = 4 then 1 else 0) ≤ k := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      exact Finset.card_le_card (Finset.filter_subset_filter _ hB2_sub_S)
    omega
  -- Bound e(A, B3) using U = B3.biUnion (fun b => N(b) ∩ A)
  let U := B3.biUnion (fun b => G.neighborFinset b ∩ A)
  have hUA : U ⊆ A := by
    intro a ha
    rcases Finset.mem_biUnion.mp ha with ⟨_, _, ha'⟩
    exact (Finset.mem_inter.mp ha').2
  have hB3_disj : Set.PairwiseDisjoint (B3 : Set V) (fun b => G.neighborFinset b ∩ A) := by
    intro b1 hb1 b2 hb2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro a ha1 ha2
    have hb1' := Finset.mem_filter.mp hb1
    have hb2L2p := (Finset.mem_filter.mp hb2).1
    exact hb1'.2 ⟨b2, hb2L2p, hne.symm, ⟨a, Finset.mem_inter.mpr ⟨ha1, ha2⟩⟩⟩
  have heB3 : ∑ b ∈ B3, (G.neighborFinset b ∩ A).card = U.card :=
    (Finset.card_biUnion hB3_disj).symm
  -- No P5 in A
  have hnoP5 : ∀ q1 ∈ A, ∀ q2 ∈ A, ∀ q3 ∈ A, ∀ q4 ∈ A, ∀ q5 ∈ A,
      q1 ≠ q2 → q1 ≠ q3 → q1 ≠ q4 → q1 ≠ q5 →
      q2 ≠ q3 → q2 ≠ q4 → q2 ≠ q5 → q3 ≠ q4 → q3 ≠ q5 → q4 ≠ q5 →
      G.Adj q1 q2 → G.Adj q2 q3 → G.Adj q3 q4 → G.Adj q4 q5 → False := by
    intro q1 hq1 q2 hq2 q3 hq3 q4 hq4 q5 hq5 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 e12 e23 e34 e45
    have hvq : ∀ q ∈ A, G.Adj v q := fun q hq => (mem_neighborFinset G v q).mp (Finset.mem_inter.mp hq).1
    exact hfree (six_cycle_of_p5_in_nbr (hvq q1 hq1) (hvq q5 hq5)
      d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 e12 e23 e34 e45
      (G.ne_of_adj (hvq q2 hq2)) (G.ne_of_adj (hvq q3 hq3)) (G.ne_of_adj (hvq q4 hq4)))
  -- No P4 vertex in U
  have hU_noP4 : ∀ p1 ∈ A, ∀ p2 ∈ A, ∀ p3 ∈ A, ∀ p4 ∈ A,
      p1 ≠ p2 → p1 ≠ p3 → p1 ≠ p4 → p2 ≠ p3 → p2 ≠ p4 → p3 ≠ p4 →
      G.Adj p1 p2 → G.Adj p2 p3 → G.Adj p3 p4 →
      p1 ∉ U ∧ p2 ∉ U ∧ p3 ∉ U ∧ p4 ∉ U := by
    intro p1 hp1 p2 hp2 p3 hp3 p4 hp4 d12 d13 d14 d23 d24 d34 e12 e23 e34
    have hnot : ∀ q, (q = p1 ∨ q = p2 ∨ q = p3 ∨ q = p4) → q ∉ U := by
      intro q hq hqU
      rcases Finset.mem_biUnion.mp hqU with ⟨b, hbB3, hqb⟩
      have hbL2p := (Finset.mem_filter.mp hbB3).1
      have hbR := (Finset.mem_filter.mp hbL2p).1
      have hb2 := (Finset.mem_filter.mp hbL2p).2
      have hbq : G.Adj b q := (mem_neighborFinset G b q).mp (Finset.mem_inter.mp hqb).1
      have hbp : G.Adj b p1 ∨ G.Adj b p2 ∨ G.Adj b p3 ∨ G.Adj b p4 := by
        rcases hq with rfl | rfl | rfl | rfl
        · exact Or.inl hbq
        · exact Or.inr (Or.inl hbq)
        · exact Or.inr (Or.inr (Or.inl hbq))
        · exact Or.inr (Or.inr (Or.inr hbq))
      exact no_p4_nbr_in_L2plus G hfree S hp1 hp2 hp3 hp4 d12 d13 d14 d23 d24 d34 e12 e23 e34 hbR hb2 hbp
    exact ⟨hnot p1 (Or.inl rfl), hnot p2 (Or.inr (Or.inl rfl)),
      hnot p3 (Or.inr (Or.inr (Or.inl rfl))), hnot p4 (Or.inr (Or.inr (Or.inr rfl)))⟩
  have hL3 := p5_free_deg_plus_non_p4_le G A U hUA hnoP5 hU_noP4
  -- Partition R = B1 ∪ (B2 ∪ B3)
  have hR_union : R = B1 ∪ (B2 ∪ B3) := by
    ext b
    simp only [B1, B2, B3, L2p, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hb
      by_cases h1 : (G.neighborFinset b ∩ A).card ≤ 1
      · exact Or.inl ⟨hb, h1⟩
      · have h2 : 2 ≤ (G.neighborFinset b ∩ A).card := by omega
        by_cases hex : ∃ b', (b' ∈ R ∧ 2 ≤ (G.neighborFinset b' ∩ A).card) ∧
            b' ≠ b ∧ (G.neighborFinset b ∩ A ∩ (G.neighborFinset b' ∩ A)).Nonempty
        · exact Or.inr (Or.inl ⟨⟨hb, h2⟩, hex⟩)
        · exact Or.inr (Or.inr ⟨⟨hb, h2⟩, hex⟩)
    · rintro (⟨hb, _⟩ | ⟨⟨hb, _⟩, _⟩ | ⟨⟨hb, _⟩, _⟩) <;> exact hb
  have hdisj23 : Disjoint B2 B3 := by
    rw [Finset.disjoint_left]
    intro b hb2 hb3
    exact (Finset.mem_filter.mp hb3).2 (Finset.mem_filter.mp hb2).2
  have hdisj1 : Disjoint B1 (B2 ∪ B3) := by
    rw [Finset.disjoint_left]
    intro b hb1 hb23
    have h1 := (Finset.mem_filter.mp hb1).2
    have h2 : 2 ≤ (G.neighborFinset b ∩ A).card := by
      rcases Finset.mem_union.mp hb23 with h | h
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
    omega
  have heR_split : ∑ b ∈ R, (G.neighborFinset b ∩ A).card =
      ∑ b ∈ B1, (G.neighborFinset b ∩ A).card +
      ∑ b ∈ B2, (G.neighborFinset b ∩ A).card +
      ∑ b ∈ B3, (G.neighborFinset b ∩ A).card := by
    rw [hR_union, Finset.sum_union hdisj1, Finset.sum_union hdisj23]
    omega
  have heB1 : ∑ b ∈ B1, (G.neighborFinset b ∩ A).card ≤ B1.card := by
    calc ∑ b ∈ B1, (G.neighborFinset b ∩ A).card
        ≤ ∑ _b ∈ B1, 1 := Finset.sum_le_sum fun b hb => (Finset.mem_filter.mp hb).2
      _ = B1.card := by simp
  have heB2 : ∑ b ∈ B2, (G.neighborFinset b ∩ A).card = 2 * B2.card := by
    calc ∑ b ∈ B2, (G.neighborFinset b ∩ A).card
        = ∑ _b ∈ B2, 2 := Finset.sum_congr rfl hB2_deg2
      _ = 2 * B2.card := by simp [mul_comm]
  have hB12_le_R : B1.card + B2.card ≤ R.card := by
    have hcardR : R.card = B1.card + B2.card + B3.card := by
      rw [hR_union, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj23]
      omega
    omega
  have hsplit := sum_deg_split_at_v G S hv
  dsimp only [A, R, k] at hsplit hL3 heR_split heB1 heB2 heB3 hB12_le_R hRcard hB2_card_bound ⊢
  omega

private lemma no_c6_free_fin21_ge_140 (G : SimpleGraph (Fin 21)) [DecidableRel G.Adj]
    (hsum : 140 ≤ ∑ v : Fin 21, G.degree v) (hfree : ¬ cycleGraph 6 ⊑ G) : False := by
  have hsum_univ : 6 * (Finset.univ : Finset (Fin 21)).card + 14 ≤
      ∑ v ∈ (Finset.univ : Finset (Fin 21)), (G.neighborFinset v ∩ Finset.univ).card := by
    have heq : ∑ v ∈ (Finset.univ : Finset (Fin 21)), (G.neighborFinset v ∩ Finset.univ).card =
        ∑ v : Fin 21, G.degree v := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.inter_univ, card_neighborFinset_eq_degree]
    rw [heq]
    have hcard21 : (Finset.univ : Finset (Fin 21)).card = 21 := by simp
    omega
  obtain ⟨S, _, hmin, hSsum⟩ := exists_dense_core_c6 G Finset.univ hsum_univ
  have hSm_le : S.card ≤ 21 := by
    calc S.card ≤ (Finset.univ : Finset (Fin 21)).card := Finset.card_le_univ S
      _ = 21 := by simp
  have hSm_ge : 9 ≤ S.card := by
    have hupper : ∑ v ∈ S, (G.neighborFinset v ∩ S).card ≤ S.card * (S.card - 1) := by
      calc ∑ v ∈ S, (G.neighborFinset v ∩ S).card
          ≤ ∑ _v ∈ S, (S.card - 1) := by
            refine Finset.sum_le_sum fun v hv => ?_
            have hsub : G.neighborFinset v ∩ S ⊆ S.erase v := by
              intro u hu
              have hu1 := Finset.mem_inter.mp hu
              exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((mem_neighborFinset G v u).mp hu1.1)).symm, hu1.2⟩
            calc (G.neighborFinset v ∩ S).card ≤ (S.erase v).card := Finset.card_le_card hsub
              _ = S.card - 1 := Finset.card_erase_of_mem hv
        _ = S.card * (S.card - 1) := by simp
    by_contra hlt
    push Not at hlt
    have : S.card * (S.card - 1) < 6 * S.card + 14 := by
      interval_cases h : S.card <;> omega
    omega
  let k := (S.filter fun w => (G.neighborFinset w ∩ S).card = 4).card
  have hupper_sq :
      3 * ∑ v ∈ S, (G.neighborFinset v ∩ S).card ^ 2 ≤
        8 * ∑ v ∈ S, (G.neighborFinset v ∩ S).card +
          4 * S.card * (S.card - 1) + S.card * k := by
    rw [← sum_deg_sq_eq G S, Finset.mul_sum]
    calc ∑ v ∈ S, 3 * ∑ u ∈ G.neighborFinset v ∩ S, (G.neighborFinset u ∩ S).card
        ≤ ∑ v ∈ S, (8 * (G.neighborFinset v ∩ S).card + 4 * (S.card - 1) + k) :=
          Finset.sum_le_sum fun v hv => local_deg_bound_c6 G hfree S hmin hv
      _ = 8 * ∑ v ∈ S, (G.neighborFinset v ∩ S).card +
          S.card * (4 * (S.card - 1)) + S.card * k := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
          simp
      _ = 8 * ∑ v ∈ S, (G.neighborFinset v ∩ S).card +
          4 * S.card * (S.card - 1) + S.card * k := by ring
  -- Lower bound in ℤ: 3 d^2 - 8 d - m * 1_{d=4} ≥ 32 d - 133 for d ≥ 4, m ≤ 21
  have hpt_int : ∀ v ∈ S,
      (32 : ℤ) * ((G.neighborFinset v ∩ S).card : ℤ) - 133 ≤
        3 * ((G.neighborFinset v ∩ S).card : ℤ) ^ 2 -
        8 * ((G.neighborFinset v ∩ S).card : ℤ) -
        (if (G.neighborFinset v ∩ S).card = 4 then (S.card : ℤ) else 0) := by
    intro v hv
    have hd : 4 ≤ (G.neighborFinset v ∩ S).card := hmin v hv
    by_cases hd4 : (G.neighborFinset v ∩ S).card = 4
    · rw [if_pos hd4, hd4]; push_cast; omega
    · rw [if_neg hd4]
      have hd5 : (5 : ℤ) ≤ ((G.neighborFinset v ∩ S).card : ℤ) := by omega
      have hfac : (0 : ℤ) ≤ (3 * ((G.neighborFinset v ∩ S).card : ℤ) - 19) *
          (((G.neighborFinset v ∩ S).card : ℤ) - 7) := by
        by_cases h5 : (G.neighborFinset v ∩ S).card = 5
        · rw [h5]; norm_num
        by_cases h6 : (G.neighborFinset v ∩ S).card = 6
        · rw [h6]; norm_num
        · have hd7 : (7 : ℤ) ≤ ((G.neighborFinset v ∩ S).card : ℤ) := by omega
          nlinarith
      nlinarith
  have hsum_int :
      (32 : ℤ) * (∑ v ∈ S, ((G.neighborFinset v ∩ S).card : ℤ)) - 133 * (S.card : ℤ) ≤
        3 * (∑ v ∈ S, ((G.neighborFinset v ∩ S).card : ℤ) ^ 2) -
        8 * (∑ v ∈ S, ((G.neighborFinset v ∩ S).card : ℤ)) -
        (S.card : ℤ) * (k : ℤ) := by
    have h := Finset.sum_le_sum hpt_int
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h
    have hk_int : (∑ v ∈ S, if (G.neighborFinset v ∩ S).card = 4 then (S.card : ℤ) else 0) =
        (S.card : ℤ) * (k : ℤ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hk_int] at h
    linarith
  have hupper_int :
      3 * (∑ v ∈ S, ((G.neighborFinset v ∩ S).card : ℤ) ^ 2) ≤
        8 * (∑ v ∈ S, ((G.neighborFinset v ∩ S).card : ℤ)) +
          4 * (S.card : ℤ) * ((S.card : ℤ) - 1) + (S.card : ℤ) * (k : ℤ) := by
    have hm1 : 1 ≤ S.card := by omega
    have hcast : ((3 * ∑ v ∈ S, (G.neighborFinset v ∩ S).card ^ 2 : ℕ) : ℤ) ≤
        ((8 * ∑ v ∈ S, (G.neighborFinset v ∩ S).card +
          4 * S.card * (S.card - 1) + S.card * k : ℕ) : ℤ) := by exact_mod_cast hupper_sq
    push_cast [hm1] at hcast
    exact hcast
  have hSsum_int : (6 : ℤ) * (S.card : ℤ) + 14 ≤ ∑ v ∈ S, ((G.neighborFinset v ∩ S).card : ℤ) := by
    exact_mod_cast hSsum
  have hm_ge_int : (9 : ℤ) ≤ (S.card : ℤ) := by exact_mod_cast hSm_ge
  have hm_le_int : (S.card : ℤ) ≤ 21 := by exact_mod_cast hSm_le
  nlinarith

private theorem ramsey_c6_21 :
    ∀ c : Fin 3 → SimpleGraph (Fin 21),
      (⊤ : SimpleGraph (Fin 21)).IsEdgeColouring c → ∃ i, cycleGraph 6 ⊑ c i := by
  classical
  intro c hc
  by_contra hno
  have hno' : ∀ i : Fin 3, ¬ cycleGraph 6 ⊑ c i := fun i hi => hno ⟨i, hi⟩
  have hcover : ∀ v : Fin 21, 20 ≤ ∑ i : Fin 3, (c i).degree v := by
    intro v
    have hsub : (Finset.univ.erase v : Finset (Fin 21)) ⊆
        Finset.univ.biUnion (fun i : Fin 3 => (c i).neighborFinset v) := by
      intro u hu
      have hne : v ≠ u := (Finset.ne_of_mem_erase hu).symm
      have hadj : ∃ i : Fin 3, (c i).Adj v u := by
        apply SimpleGraph.iSup_adj.mp
        rw [← hc.1]
        exact (SimpleGraph.top_adj v u).mpr hne
      rcases hadj with ⟨i, hi⟩
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (SimpleGraph.mem_neighborFinset (c i) v u).mpr hi⟩
    have hcard : 20 ≤ (Finset.univ.biUnion (fun i : Fin 3 => (c i).neighborFinset v)).card := by
      have h20 : (Finset.univ.erase v : Finset (Fin 21)).card = 20 := by simp
      rw [← h20]
      exact Finset.card_le_card hsub
    calc 20 ≤ (Finset.univ.biUnion (fun i : Fin 3 => (c i).neighborFinset v)).card := hcard
      _ ≤ ∑ i : Fin 3, ((c i).neighborFinset v).card := Finset.card_biUnion_le
      _ = ∑ i : Fin 3, (c i).degree v :=
            Finset.sum_congr rfl fun i _ => SimpleGraph.card_neighborFinset_eq_degree _ _
  have htot : 420 ≤ ∑ i : Fin 3, ∑ v : Fin 21, (c i).degree v := by
    rw [Finset.sum_comm]
    calc 420 = ∑ _v : Fin 21, 20 := by decide
      _ ≤ ∑ v : Fin 21, ∑ i : Fin 3, (c i).degree v := Finset.sum_le_sum fun v _ => hcover v
  have hex : ∃ i : Fin 3, 140 ≤ ∑ v : Fin 21, (c i).degree v := by
    by_contra hall
    push Not at hall
    have hlt : ∑ i : Fin 3, ∑ v : Fin 21, (c i).degree v ≤ ∑ _i : Fin 3, 139 :=
      Finset.sum_le_sum fun i _ => by have := hall i; omega
    have h417 : ∑ _i : Fin 3, 139 = 417 := by decide
    omega
  rcases hex with ⟨i, hi⟩
  exact no_c6_free_fin21_ge_140 (c i) hi (hno' i)

/-- n = 5: every 3-colouring of the edges of K_17 contains a monochromatic 5-cycle. -/
def H1 : Prop :=
  ∀ c : Fin 3 → SimpleGraph (Fin 17),
    (⊤ : SimpleGraph (Fin 17)).IsEdgeColouring c → ∃ i, cycleGraph 5 ⊑ c i

/-- n = 7: every 3-colouring of the edges of K_25 contains a monochromatic 7-cycle. -/
def H2 : Prop :=
  ∀ c : Fin 3 → SimpleGraph (Fin 25),
    (⊤ : SimpleGraph (Fin 25)).IsEdgeColouring c → ∃ i, cycleGraph 7 ⊑ c i

/-- n = 8: every 3-colouring of the edges of K_29 contains a monochromatic 8-cycle. -/
def H3 : Prop :=
  ∀ c : Fin 3 → SimpleGraph (Fin 29),
    (⊤ : SimpleGraph (Fin 29)).IsEdgeColouring c → ∃ i, cycleGraph 8 ⊑ c i

theorem main : H1 → H2 → H3 → OMA.R_Erdos556_erdos_556_R1.H2 := by
  intro h5 h7 h8 n hlo hhi
  interval_cases n
  · exact h5
  · exact ramsey_c6_21
  · exact h7
  · exact h8

end OMA.R_Erdos556_erdos_556_R1_H2_R1
