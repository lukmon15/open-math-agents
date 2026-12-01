import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R2
import Mathlib

/-!
# Moore bounds for cubic graphs with no 4-cycle

A connected cubic bridgeless graph with no triangle and no 4-cycle has at
least 10 vertices: the three neighbours of a vertex have disjoint pairs of
new neighbours. If the graph also has no 5-cycle, the same count from an
edge gives at least 14 vertices.

Those two bounds are proved here. A cycle of length `2 ^ k` with `k ≥ 2`
stays open, split into graphs that contain a 5-cycle and graphs that do not.
Neither hypothesis is the Erdős–Gyárfás conjecture. The graph is still
assumed to have no 8-cycle, as in the parent step.

Lease: 1649b0a8-147d-4d4f-9195-e92acd45bb32
Agent: cursor
Model: grok-4.7
Credit: BobAlex1234
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H1_R1

open SimpleGraph Finset

/-- A cubic bridgeless connected graph with no triangle, 4-cycle, or 8-cycle,
containing a 5-cycle and at least 10 vertices, has a cycle of length `2 ^ k`. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected → (∀ v, G.degree v = 3) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a,b)) →
    (¬∃ e : Fin 3 ↪ V, ∀ i j, i ≠ j → G.Adj (e i) (e j)) →
    (¬ cycleGraph 4 ⊑ G) → (¬ cycleGraph 8 ⊑ G) →
    cycleGraph 5 ⊑ G →
    10 ≤ Fintype.card V →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

/-- The same graph with no 5-cycle, on at least 14 vertices, has a cycle of
length `2 ^ k`. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected → (∀ v, G.degree v = 3) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a,b)) →
    (¬∃ e : Fin 3 ↪ V, ∀ i j, i ≠ j → G.Adj (e i) (e j)) →
    (¬ cycleGraph 4 ⊑ G) → (¬ cycleGraph 8 ⊑ G) →
    ¬ cycleGraph 5 ⊑ G →
    14 ≤ Fintype.card V →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

lemma forbid_triangle {V : Type} (G : SimpleGraph V)
    (htf : ¬∃ e : Fin 3 ↪ V, ∀ i j, i ≠ j → G.Adj (e i) (e j))
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : False := by
  have habn := G.ne_of_adj hab
  have hbcn := G.ne_of_adj hbc
  have hcan := G.ne_of_adj hca
  let e : Fin 3 → V
    | 0 => a
    | 1 => b
    | 2 => c
  have hinj : Function.Injective e := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij habn
    · exact absurd hij hcan.symm
    · exact absurd hij habn.symm
    · rfl
    · exact absurd hij hbcn
    · exact absurd hij hcan
    · exact absurd hij hbcn.symm
    · rfl
  apply htf
  refine ⟨⟨e, hinj⟩, ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact hab
  · exact hca.symm
  · exact hab.symm
  · exact False.elim (hij rfl)
  · exact hbc
  · exact hca
  · exact hbc.symm
  · exact False.elim (hij rfl)

lemma forbid_square {V : Type} (G : SimpleGraph V) (hc4 : ¬ cycleGraph 4 ⊑ G)
    {a b c d : V} (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) : False :=
  hc4 (OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2.square_of_four ab bc cd da ac bd)

lemma forbid_pentagon {V : Type} (G : SimpleGraph V) (h5 : ¬ cycleGraph 5 ⊑ G)
    {a b c d e : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e) (ea : G.Adj e a)
    (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e) (bd : b ≠ d) (be : b ≠ e) (ce : c ≠ e) : False := by
  apply h5
  apply OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2.cycle_of_ring G [a, b, c, d, e] (by simp)
  · simp [ab.ne, bc.ne, cd.ne, de.ne, ac, ad, ae, bd, be, ce]
  · simp [ab, bc, cd, de]
  · simpa using ea

lemma card_ge_10 {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hne : Nonempty V) (hdeg : ∀ v, G.degree v = 3)
    (htf : ¬∃ e : Fin 3 ↪ V, ∀ i j, i ≠ j → G.Adj (e i) (e j))
    (hc4 : ¬ cycleGraph 4 ⊑ G) : 10 ≤ Fintype.card V := by
  classical
  obtain ⟨v0⟩ := hne
  let N1 := G.neighborFinset v0
  have hN1 : N1.card = 3 := by rw [card_neighborFinset_eq_degree, hdeg v0]
  have hv0N : v0 ∉ N1 := by simp [N1, mem_neighborFinset]
  have hindep : ∀ a ∈ N1, ∀ b ∈ N1, a ≠ b → ¬ G.Adj a b := by
    intro a ha b hb hneab hab
    have hva := (G.mem_neighborFinset v0 a).mp ha
    have hvb := (G.mem_neighborFinset v0 b).mp hb
    exact forbid_triangle G htf hva hab hvb.symm
  let B := insert v0 N1
  have hB : B.card = 4 := by rw [card_insert_of_notMem hv0N, hN1]
  let E : V → Finset V := fun u => G.neighborFinset u \ B
  have hE : ∀ u ∈ N1, (E u).card = 2 := by
    intro u hu
    have hv0u : G.Adj v0 u := (G.mem_neighborFinset v0 u).mp hu
    have honly : G.neighborFinset u ∩ B = {v0} := by
      ext w
      constructor
      · intro hw
        have ⟨hwN, hwB⟩ := mem_inter.mp hw
        have huw := (G.mem_neighborFinset u w).mp hwN
        rcases mem_insert.mp hwB with rfl | hwN1
        · exact mem_singleton_self _
        · exact absurd huw (hindep u hu w hwN1 (G.ne_of_adj huw))
      · intro hw
        rw [mem_singleton.mp hw]
        exact mem_inter.mpr ⟨(G.mem_neighborFinset u v0).mpr hv0u.symm, mem_insert_self _ _⟩
    have hadd := card_inter_add_card_sdiff (G.neighborFinset u) B
    dsimp [E]
    rw [honly, card_singleton, card_neighborFinset_eq_degree, hdeg u] at hadd
    omega
  have hdisj : (N1 : Set V).PairwiseDisjoint E := by
    intro u1 hu1 u2 hu2 hne12
    change Disjoint (E u1) (E u2)
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have h1 := mem_sdiff.mp hw1
    have h2 := mem_sdiff.mp hw2
    have hu1w := (G.mem_neighborFinset u1 w).mp h1.1
    have hu2w := (G.mem_neighborFinset u2 w).mp h2.1
    have hv1 := (G.mem_neighborFinset v0 u1).mp hu1
    have hv2 := (G.mem_neighborFinset v0 u2).mp hu2
    exact forbid_square G hc4 hv1 hu1w hu2w.symm hv2.symm
      (fun h => h1.2 (by rw [← h]; exact mem_insert_self _ _)) hne12
  have hdisjB : Disjoint B (N1.biUnion E) := by
    rw [Finset.disjoint_left]
    intro w hwB hwU
    obtain ⟨_, _, hwE⟩ := mem_biUnion.mp hwU
    exact (mem_sdiff.mp hwE).2 hwB
  have hbi : (N1.biUnion E).card = 6 := by
    rw [card_biUnion hdisj]
    have hsum : ∑ u ∈ N1, (E u).card = ∑ _u ∈ N1, 2 :=
      sum_congr rfl fun u hu => hE u hu
    rw [hsum, sum_const, smul_eq_mul, hN1]
  have hle := card_le_univ (B ∪ N1.biUnion E)
  rw [card_union_of_disjoint hdisjB, hB, hbi] at hle
  omega

lemma card_ge_14 {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hne : Nonempty V) (hdeg : ∀ v, G.degree v = 3)
    (htf : ¬∃ e : Fin 3 ↪ V, ∀ i j, i ≠ j → G.Adj (e i) (e j))
    (hc4 : ¬ cycleGraph 4 ⊑ G) (h5 : ¬ cycleGraph 5 ⊑ G) : 14 ≤ Fintype.card V := by
  classical
  obtain ⟨u⟩ := hne
  have hNu : (G.neighborFinset u).card = 3 := by rw [card_neighborFinset_eq_degree, hdeg u]
  have hpos : 0 < (G.neighborFinset u).card := by rw [hNu]; omega
  obtain ⟨v, hv⟩ := card_pos.mp hpos
  have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hv
  let A := (G.neighborFinset u).erase v
  let B := (G.neighborFinset v).erase u
  have hA : A.card = 2 := by
    rw [card_erase_of_mem hv, card_neighborFinset_eq_degree, hdeg u]
  have hB : B.card = 2 := by
    rw [card_erase_of_mem ((G.mem_neighborFinset v u).mpr huv.symm),
      card_neighborFinset_eq_degree, hdeg v]
  have hune : u ≠ v := G.ne_of_adj huv
  have hAu : u ∉ A := by simp [A]
  have hAv : v ∉ A := by intro h; exact (mem_erase.mp h).1 rfl
  have hBu : u ∉ B := by intro h; exact (mem_erase.mp h).1 rfl
  have hBv : v ∉ B := by simp [B]
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro w hwA hwB
    have huw := (G.mem_neighborFinset u w).mp (mem_of_mem_erase hwA)
    have hvw := (G.mem_neighborFinset v w).mp (mem_of_mem_erase hwB)
    exact forbid_triangle G htf huv hvw huw.symm
  have hAind : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → ¬ G.Adj a a' := by
    intro a ha a' ha' hneaa haa
    have hua := (G.mem_neighborFinset u a).mp (mem_of_mem_erase ha)
    have hua' := (G.mem_neighborFinset u a').mp (mem_of_mem_erase ha')
    exact forbid_triangle G htf hua haa hua'.symm
  have hBind : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → ¬ G.Adj b b' := by
    intro b hb b' hb' hnebb hbb
    have hvb := (G.mem_neighborFinset v b).mp (mem_of_mem_erase hb)
    have hvb' := (G.mem_neighborFinset v b').mp (mem_of_mem_erase hb')
    exact forbid_triangle G htf hvb hbb hvb'.symm
  have hAcross : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
    intro a ha b hb hab
    have hua := (G.mem_neighborFinset u a).mp (mem_of_mem_erase ha)
    have hvb := (G.mem_neighborFinset v b).mp (mem_of_mem_erase hb)
    exact forbid_square G hc4 hua hab hvb.symm huv.symm
      (fun h => hBu (by rw [h]; exact hb)) (fun h => hAv (by rw [← h]; exact ha))
  let S0 := insert u (insert v (A ∪ B))
  have hS0 : S0.card = 6 := by
    have hAB' : (A ∪ B).card = 4 := by
      rw [card_union_of_disjoint hAB, hA, hB]
    have hvAB : v ∉ A ∪ B := by
      intro h
      rcases mem_union.mp h with h | h
      · exact hAv h
      · exact hBv h
    have huAB : u ∉ insert v (A ∪ B) := by
      intro h
      rcases mem_insert.mp h with h | h
      · exact hune h
      · rcases mem_union.mp h with h | h
        · exact hAu h
        · exact hBu h
    rw [card_insert_of_notMem huAB, card_insert_of_notMem hvAB, hAB']
  let EA : V → Finset V := fun a => G.neighborFinset a \ S0
  let EB : V → Finset V := fun b => G.neighborFinset b \ S0
  have hEA : ∀ a ∈ A, (EA a).card = 2 := by
    intro a ha
    have hua := (G.mem_neighborFinset u a).mp (mem_of_mem_erase ha)
    have honly : G.neighborFinset a ∩ S0 = {u} := by
      ext w
      constructor
      · intro hw
        have ⟨hwN, hwS⟩ := mem_inter.mp hw
        have haw := (G.mem_neighborFinset a w).mp hwN
        have hwS0 : w = u := by
          rcases mem_insert.mp hwS with rfl | hwRest
          · rfl
          rcases mem_insert.mp hwRest with rfl | hwAB
          · exfalso
            exact forbid_triangle G htf hua haw huv.symm
          rcases mem_union.mp hwAB with hwA | hwB
          · exfalso
            exact hAind a ha w hwA (G.ne_of_adj haw) haw
          · exfalso
            exact hAcross a ha w hwB haw
        exact mem_singleton.mpr hwS0
      · intro hw
        rw [mem_singleton.mp hw]
        exact mem_inter.mpr ⟨(G.mem_neighborFinset a u).mpr hua.symm, mem_insert_self _ _⟩
    have hadd := card_inter_add_card_sdiff (G.neighborFinset a) S0
    dsimp [EA]
    rw [honly, card_singleton, card_neighborFinset_eq_degree, hdeg a] at hadd
    omega
  have hEB : ∀ b ∈ B, (EB b).card = 2 := by
    intro b hb
    have hvb := (G.mem_neighborFinset v b).mp (mem_of_mem_erase hb)
    have honly : G.neighborFinset b ∩ S0 = {v} := by
      ext w
      constructor
      · intro hw
        have ⟨hwN, hwS⟩ := mem_inter.mp hw
        have hbw := (G.mem_neighborFinset b w).mp hwN
        have hwS0 : w = v := by
          rcases mem_insert.mp hwS with rfl | hwRest
          · exfalso
            exact forbid_triangle G htf huv hvb hbw
          rcases mem_insert.mp hwRest with rfl | hwAB
          · rfl
          rcases mem_union.mp hwAB with hwA | hwB
          · exfalso
            exact hAcross w hwA b hb hbw.symm
          · exfalso
            exact hBind b hb w hwB (G.ne_of_adj hbw) hbw
        exact mem_singleton.mpr hwS0
      · intro hw
        rw [mem_singleton.mp hw]
        exact mem_inter.mpr ⟨(G.mem_neighborFinset b v).mpr hvb.symm,
          mem_insert_of_mem (mem_insert_self _ _)⟩
    have hadd := card_inter_add_card_sdiff (G.neighborFinset b) S0
    dsimp [EB]
    rw [honly, card_singleton, card_neighborFinset_eq_degree, hdeg b] at hadd
    omega
  have hdisjA : (A : Set V).PairwiseDisjoint EA := by
    intro a1 ha1 a2 ha2 hne12
    change Disjoint (EA a1) (EA a2)
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have h1 := mem_sdiff.mp hw1
    have h2 := mem_sdiff.mp hw2
    have ha1w := (G.mem_neighborFinset a1 w).mp h1.1
    have ha2w := (G.mem_neighborFinset a2 w).mp h2.1
    have hua1 := (G.mem_neighborFinset u a1).mp (mem_of_mem_erase ha1)
    have hua2 := (G.mem_neighborFinset u a2).mp (mem_of_mem_erase ha2)
    exact forbid_square G hc4 hua1 ha1w ha2w.symm hua2.symm
      (fun h => h1.2 (by rw [← h]; exact mem_insert_self _ _)) hne12
  have hdisjB : (B : Set V).PairwiseDisjoint EB := by
    intro b1 hb1 b2 hb2 hne12
    change Disjoint (EB b1) (EB b2)
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have h1 := mem_sdiff.mp hw1
    have h2 := mem_sdiff.mp hw2
    have hb1w := (G.mem_neighborFinset b1 w).mp h1.1
    have hb2w := (G.mem_neighborFinset b2 w).mp h2.1
    have hvb1 := (G.mem_neighborFinset v b1).mp (mem_of_mem_erase hb1)
    have hvb2 := (G.mem_neighborFinset v b2).mp (mem_of_mem_erase hb2)
    exact forbid_square G hc4 hvb1 hb1w hb2w.symm hvb2.symm
      (fun h => h1.2 (by rw [← h]; exact mem_insert_of_mem (mem_insert_self _ _))) hne12
  have hdisjAB : Disjoint (A.biUnion EA) (B.biUnion EB) := by
    rw [Finset.disjoint_left]
    intro w hwA hwB
    obtain ⟨a, ha, hwa⟩ := mem_biUnion.mp hwA
    obtain ⟨b, hb, hwb⟩ := mem_biUnion.mp hwB
    have haw := (G.mem_neighborFinset a w).mp (mem_sdiff.mp hwa).1
    have hbw := (G.mem_neighborFinset b w).mp (mem_sdiff.mp hwb).1
    have hua := (G.mem_neighborFinset u a).mp (mem_of_mem_erase ha)
    have hvb := (G.mem_neighborFinset v b).mp (mem_of_mem_erase hb)
    have hwu : w ≠ u := fun h => (mem_sdiff.mp hwa).2 (by rw [h]; exact mem_insert_self _ _)
    have hwv : w ≠ v := fun h => (mem_sdiff.mp hwa).2
      (by rw [h]; exact mem_insert_of_mem (mem_insert_self _ _))
    have hav : a ≠ v := fun h => hAv (by rw [← h]; exact ha)
    have hbu : b ≠ u := fun h => hBu (by rw [← h]; exact hb)
    have hab : a ≠ b := fun h => (Finset.disjoint_left.mp hAB) ha (by rw [h]; exact hb)
    exact forbid_pentagon G h5 hua haw hbw.symm hvb.symm huv.symm
      hwu.symm hbu.symm hune hab hav hwv
  have hS0A : Disjoint S0 (A.biUnion EA) := by
    rw [Finset.disjoint_left]
    intro w hwS hwU
    obtain ⟨_, _, hwE⟩ := mem_biUnion.mp hwU
    exact (mem_sdiff.mp hwE).2 hwS
  have hS0B : Disjoint S0 (B.biUnion EB) := by
    rw [Finset.disjoint_left]
    intro w hwS hwU
    obtain ⟨_, _, hwE⟩ := mem_biUnion.mp hwU
    exact (mem_sdiff.mp hwE).2 hwS
  have hbiA : (A.biUnion EA).card = 4 := by
    rw [card_biUnion hdisjA]
    have hsum : ∑ a ∈ A, (EA a).card = ∑ _a ∈ A, 2 := sum_congr rfl fun a ha => hEA a ha
    rw [hsum, sum_const, smul_eq_mul, hA]
  have hbiB : (B.biUnion EB).card = 4 := by
    rw [card_biUnion hdisjB]
    have hsum : ∑ b ∈ B, (EB b).card = ∑ _b ∈ B, 2 := sum_congr rfl fun b hb => hEB b hb
    rw [hsum, sum_const, smul_eq_mul, hB]
  have hrest : Disjoint (S0 ∪ A.biUnion EA) (B.biUnion EB) := by
    rw [disjoint_union_left]
    exact ⟨hS0B, hdisjAB⟩
  have hle := card_le_univ (S0 ∪ A.biUnion EA ∪ B.biUnion EB)
  rw [card_union_of_disjoint hrest, card_union_of_disjoint hS0A, hS0, hbiA, hbiB] at hle
  omega

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2.H1 := by
  intro pentagons higher V G _ _ hconn hdeg hbridge htf hc4 hc8
  have h10 := card_ge_10 G hconn.nonempty hdeg htf hc4
  by_cases h5 : cycleGraph 5 ⊑ G
  · exact pentagons V G hconn hdeg hbridge htf hc4 hc8 h5 h10
  · have h14 := card_ge_14 G hconn.nonempty hdeg htf hc4 h5
    exact higher V G hconn hdeg hbridge htf hc4 hc8 h5 h14

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H1_R1
