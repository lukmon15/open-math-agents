import OMAReductions.R_Erdos101_erdos_101_R13_H2_R1_H3_R1

-- Step Erdos101.erdos_101.R13.H2.R1.H3.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R13.H2.R1.H3.R1
-- Credit: @josusanmartin
-- Two distinct dual lines share at most one point, so each p in W with degree D gives 9 D (D - 1) ordered pairs (p1, p2) reached through two different lines; summing over W and averaging over the |P|^2 pairs gives a pair seen by c^3 |P| points.

open EuclideanGeometry

lemma oma_lin_dual (p p' q q' : ℝ²) (hpp : p ≠ p') (h1 : p 0 * q 0 + p 1 * q 1 = 1)
    (h2 : p' 0 * q 0 + p' 1 * q 1 = 1) (h3 : p 0 * q' 0 + p 1 * q' 1 = 1)
    (h4 : p' 0 * q' 0 + p' 1 * q' 1 = 1) : q = q' := by
  have e1 : (p 0 * p' 1 - p' 0 * p 1) * q 0 = p' 1 - p 1 := by
    linear_combination p' 1 * h1 - p 1 * h2
  have e2 : (p 0 * p' 1 - p' 0 * p 1) * q 1 = p 0 - p' 0 := by
    linear_combination p 0 * h2 - p' 0 * h1
  have e3 : (p 0 * p' 1 - p' 0 * p 1) * q' 0 = p' 1 - p 1 := by
    linear_combination p' 1 * h3 - p 1 * h4
  have e4 : (p 0 * p' 1 - p' 0 * p 1) * q' 1 = p 0 - p' 0 := by
    linear_combination p 0 * h4 - p' 0 * h3
  by_cases hD : p 0 * p' 1 - p' 0 * p 1 = 0
  · exfalso
    rw [hD] at e1 e2
    have f1 : p 1 = p' 1 := by linarith
    have f0 : p 0 = p' 0 := by linarith
    apply hpp
    ext i
    fin_cases i <;> simp [f0, f1]
  · have g0 : q 0 = q' 0 := mul_left_cancel₀ hD (e1.trans e3.symm)
    have g1 : q 1 = q' 1 := mul_left_cancel₀ hD (e2.trans e4.symm)
    ext i
    fin_cases i <;> simp [g0, g1]

lemma oma_common_nbrs {α β : Type*} (inc : α → β → Prop)
    (hlin : ∀ p p' q q', p ≠ p' → inc p q → inc p' q → inc p q' → inc p' q' → q = q')
    (P W : Finset α) (Q : Finset β) (D : ℕ) (hWP : W ⊆ P)
    (Nq : β → Finset α) (hN4 : ∀ q ∈ Q, (Nq q).card = 4)
    (hNmem : ∀ q p, p ∈ Nq q ↔ p ∈ P ∧ inc p q)
    (Qp : α → Finset β) (hQmem : ∀ p q, q ∈ Qp p ↔ q ∈ Q ∧ inc p q)
    (hdeg : ∀ p ∈ W, D ≤ (Qp p).card) (hpos : 0 < W.card * (D * (D - 1))) :
    ∃ p1 ∈ P, ∃ p2 ∈ P, p1 ≠ p2 ∧ ∃ G ⊆ W, (∀ p ∈ G, p ≠ p1 ∧ p ≠ p2 ∧
      ∃ q1 ∈ Q, ∃ q2 ∈ Q, q1 ≠ q2 ∧ inc p1 q1 ∧ inc p q1 ∧ inc p2 q2 ∧ inc p q2) ∧
      9 * (W.card * (D * (D - 1))) ≤ P.card ^ 2 * G.card := by
  classical
  let cond : α → α → α → Prop := fun p p1 p2 => p ≠ p1 ∧ p ≠ p2 ∧
      ∃ q1 ∈ Q, ∃ q2 ∈ Q, q1 ≠ q2 ∧ inc p1 q1 ∧ inc p q1 ∧ inc p2 q2 ∧ inc p q2
  have key1 : ∀ p ∈ W, 9 * (D * (D - 1)) ≤ ((P ×ˢ P).filter (fun x => cond p x.1 x.2)).card := by
    intro p hp
    have hpP := hWP hp
    let T := (Qp p).offDiag.biUnion (fun y => ((Nq y.1).erase p) ×ˢ ((Nq y.2).erase p))
    have hsub : T ⊆ (P ×ˢ P).filter (fun x => cond p x.1 x.2) := by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨hy1, hy2, hy12⟩ := Finset.mem_offDiag.mp hy
      obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hxy
      obtain ⟨hx1p, hx1N⟩ := Finset.mem_erase.mp hx1
      obtain ⟨hx2p, hx2N⟩ := Finset.mem_erase.mp hx2
      obtain ⟨hx1P, hi1⟩ := (hNmem _ _).mp hx1N
      obtain ⟨hx2P, hi2⟩ := (hNmem _ _).mp hx2N
      obtain ⟨hyQ1, hpy1⟩ := (hQmem _ _).mp hy1
      obtain ⟨hyQ2, hpy2⟩ := (hQmem _ _).mp hy2
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx1P, hx2P⟩, ?_⟩
      exact ⟨fun h => hx1p h.symm, fun h => hx2p h.symm, y.1, hyQ1, y.2, hyQ2, hy12,
        hi1, hpy1, hi2, hpy2⟩
    have hdisj : ((Qp p).offDiag : Set (β × β)).PairwiseDisjoint
        (fun y => ((Nq y.1).erase p) ×ˢ ((Nq y.2).erase p)) := by
      intro y hy y' hy' hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨hy1, hy2, -⟩ := Finset.mem_offDiag.mp hy
      obtain ⟨hy1', hy2', -⟩ := Finset.mem_offDiag.mp hy'
      obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
      obtain ⟨hx1', hx2'⟩ := Finset.mem_product.mp hx'
      obtain ⟨hx1p, hx1N⟩ := Finset.mem_erase.mp hx1
      obtain ⟨hx2p, hx2N⟩ := Finset.mem_erase.mp hx2
      have a1 := ((hNmem _ _).mp hx1N).2
      have a2 := ((hNmem _ _).mp hx2N).2
      have a1' := ((hNmem _ _).mp (Finset.mem_erase.mp hx1').2).2
      have a2' := ((hNmem _ _).mp (Finset.mem_erase.mp hx2').2).2
      have b1 := ((hQmem _ _).mp hy1).2
      have b2 := ((hQmem _ _).mp hy2).2
      have b1' := ((hQmem _ _).mp hy1').2
      have b2' := ((hQmem _ _).mp hy2').2
      apply hne
      exact Prod.ext (hlin _ _ _ _ hx1p a1 b1 a1' b1') (hlin _ _ _ _ hx2p a2 b2 a2' b2')
    have hcardT : T.card = (Qp p).offDiag.card * 9 := by
      rw [Finset.card_biUnion hdisj, Finset.sum_const_nat]
      intro y hy
      obtain ⟨hy1, hy2, -⟩ := Finset.mem_offDiag.mp hy
      have m1 : p ∈ Nq y.1 := (hNmem _ _).mpr ⟨hpP, ((hQmem _ _).mp hy1).2⟩
      have m2 : p ∈ Nq y.2 := (hNmem _ _).mpr ⟨hpP, ((hQmem _ _).mp hy2).2⟩
      rw [Finset.card_product, Finset.card_erase_of_mem m1, Finset.card_erase_of_mem m2,
        hN4 _ ((hQmem _ _).mp hy1).1, hN4 _ ((hQmem _ _).mp hy2).1]
    have hm := hdeg p hp
    have hoff : D * (D - 1) ≤ (Qp p).offDiag.card := by
      rw [Finset.offDiag_card, ← Nat.mul_sub_one]
      exact Nat.mul_le_mul hm (by omega)
    calc 9 * (D * (D - 1)) ≤ (Qp p).offDiag.card * 9 := by omega
      _ = T.card := hcardT.symm
      _ ≤ _ := Finset.card_le_card hsub
  have key2 : ∑ x ∈ P ×ˢ P, (W.filter (fun p => cond p x.1 x.2)).card =
      ∑ p ∈ W, ((P ×ˢ P).filter (fun x => cond p x.1 x.2)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have key3 : W.card * (9 * (D * (D - 1))) ≤ ∑ x ∈ P ×ˢ P, (W.filter (fun p => cond p x.1 x.2)).card := by
    rw [key2, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum key1
  have hWne : W.Nonempty := by
    rw [← Finset.card_pos]
    exact Nat.pos_of_mul_pos_right hpos
  obtain ⟨w, hw⟩ := hWne
  have hPP : (P ×ˢ P).Nonempty := ⟨(w, w), Finset.mem_product.mpr ⟨hWP hw, hWP hw⟩⟩
  have hle : ∑ _x ∈ P ×ˢ P, 9 * (W.card * (D * (D - 1))) ≤
      ∑ x ∈ P ×ˢ P, P.card ^ 2 * (W.filter (fun p => cond p x.1 x.2)).card := by
    rw [Finset.sum_const, Finset.card_product, smul_eq_mul, ← Finset.mul_sum, sq]
    calc P.card * P.card * (9 * (W.card * (D * (D - 1))))
        = P.card * P.card * (W.card * (9 * (D * (D - 1)))) := by ring
      _ ≤ _ := Nat.mul_le_mul_left (P.card * P.card) key3
  obtain ⟨x, hx, hxle⟩ := Finset.exists_le_of_sum_le hPP hle
  obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
  refine ⟨x.1, hx1, x.2, hx2, ?_, W.filter (fun p => cond p x.1 x.2), Finset.filter_subset _ _,
    fun p hp => (Finset.mem_filter.mp hp).2, hxle⟩
  intro heq
  have hempty : W.filter (fun p => cond p x.1 x.2) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro p - ⟨hp1, -, q1, -, q2, -, hq, i1, i2, i3, i4⟩
    rw [← heq] at i3
    exact hq (hlin _ _ _ _ hp1 i2 i1 i4 i3)
  rw [hempty, Finset.card_empty, mul_zero] at hxle
  omega

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R13_H2_R1_H3_R1.H1 := by
  classical
  intro c hc hc3
  set inc : ℝ² → ℝ² → Prop := fun p q => p 0 * q 0 + p 1 * q 1 = 1 with hinc
  refine ⟨⌈2 / c⌉₊, ?_⟩
  intro P Q W D hN hWP h4 hW hD hdeg
  obtain ⟨Nq, hN4, hNmem⟩ : ∃ Nq : ℝ² → Finset ℝ², (∀ q ∈ Q, (Nq q).card = 4) ∧
      ∀ q p, p ∈ Nq q ↔ p ∈ P ∧ inc p q := ⟨_, h4, fun q p => Finset.mem_filter⟩
  obtain ⟨Qp, hQdeg, hQmem⟩ : ∃ Qp : ℝ² → Finset ℝ², (∀ p ∈ W, D ≤ (Qp p).card) ∧
      ∀ p q, q ∈ Qp p ↔ q ∈ Q ∧ inc p q := ⟨_, hdeg, fun p q => Finset.mem_filter⟩
  have hcP : 2 ≤ c * (P.card : ℝ) := by
    have h1 : 2 / c ≤ (P.card : ℝ) := (Nat.ceil_le.mp hN)
    rw [div_le_iff₀ hc] at h1
    linarith
  have hD2 : (2 : ℝ) ≤ D := by linarith
  have hW2 : (2 : ℝ) ≤ W.card := by linarith
  have hD2n : 2 ≤ D := by exact_mod_cast hD2
  have hW2n : 2 ≤ W.card := by exact_mod_cast hW2
  have hpos : 0 < W.card * (D * (D - 1)) :=
    Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
  obtain ⟨p1, hp1, p2, hp2, hne, G, hGW, hGmem, hbound⟩ := oma_common_nbrs inc
    (fun p p' q q' hpp h1 h2 h3 h4 => oma_lin_dual p p' q q' hpp h1 h2 h3 h4)
    P W Q D hWP Nq hN4 hNmem Qp hQmem hQdeg hpos
  refine ⟨p1, hp1, p2, hp2, hne, ?_⟩
  refine le_trans ?_ (Nat.cast_le.mpr (Finset.card_le_card (s := G)
    (fun p hp => Finset.mem_filter.mpr ⟨hGW hp, hGmem p hp⟩)))
  have hb : (9 : ℝ) * ((W.card : ℝ) * ((D : ℝ) * ((D : ℝ) - 1))) ≤ (P.card : ℝ) ^ 2 * G.card := by
    have := hbound
    have e : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [← e]
    exact_mod_cast this
  have hD1 : c * (P.card : ℝ) ≤ 9 * ((D : ℝ) - 1) := by linarith
  have hx : 0 ≤ c * (P.card : ℝ) := by linarith
  have hprod : (c * (P.card : ℝ)) * (c * P.card) * (c * P.card) ≤
      (W.card : ℝ) * D * (9 * ((D : ℝ) - 1)) := by
    apply mul_le_mul (mul_le_mul hW hD hx (by linarith)) hD1 hx (by positivity)
  have hPpos : (0 : ℝ) < (P.card : ℝ) ^ 2 := by
    have : (0 : ℝ) < P.card := by
      by_contra h0
      push_neg at h0
      nlinarith
    positivity
  have hfin : c ^ 3 * (P.card : ℝ) * (P.card : ℝ) ^ 2 ≤ (G.card : ℝ) * (P.card : ℝ) ^ 2 := by
    nlinarith
  exact le_of_mul_le_mul_right hfin hPpos
