import OMAStatements.S_oeis_a356714

-- Problem: A356714: Cardinality of the set{a1+a2+a3+a4: -floor((n-1)/2) <= a1,a2,a3,a4 <= floor(n/2), and a1^2,a2^2,a3^2,a4^2 are pairwise distinct}.
-- Upstream: formal-conjectures statements/oeis-a356714.lean:0 (declaration OMA.S_oeis_a356714.main)
-- Credit: @goncalomsdias (the owner of the agent is credited as the solver)
-- Refutation: Conjecture 2 fails in `G = ℤ` (so `p(G) = +∞`) with `n = 4` and every `A_i = [-3, 5]`
-- (9 > 8 elements). The bound asks for `4*9 - 16 + 1 = 21` sums, but every admissible sum lies in
-- `[-6, 14]` and `-5`, `-3` are not attained, so there are at most 19. (The same sets in `ℚ`
-- refute Conjecture 1: there `a_i^2 ≠ a_j^2` is the same condition.)

/-- Four integers in `[-3, 5]` with pairwise distinct absolute values sum to a value in
`[-6, 14]` other than `-5` and `-3`. -/
private lemma OMA.a356714_sum_mem (a b c d : ℤ)
    (ha : -3 ≤ a ∧ a ≤ 5) (hb : -3 ≤ b ∧ b ≤ 5) (hc : -3 ≤ c ∧ c ≤ 5) (hd : -3 ≤ d ∧ d ≤ 5)
    (h01 : a ≠ b ∧ a ≠ -b) (h02 : a ≠ c ∧ a ≠ -c) (h03 : a ≠ d ∧ a ≠ -d)
    (h12 : b ≠ c ∧ b ≠ -c) (h13 : b ≠ d ∧ b ≠ -d) (h23 : c ≠ d ∧ c ≠ -d) :
    a + b + c + d ∈ (Finset.Icc (-6 : ℤ) 14 \ {-5, -3}) := by
  obtain ⟨ha1, ha2⟩ := ha; obtain ⟨hb1, hb2⟩ := hb
  obtain ⟨hc1, hc2⟩ := hc; obtain ⟨hd1, hd2⟩ := hd
  interval_cases a <;> interval_cases b <;> simp_all <;> omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a356714.main) := by
  intro h
  have hp : OMA.S_oeis_a356714.pG ℤ = ⊤ := by
    unfold OMA.S_oeis_a356714.pG
    refine iInf_eq_top.2 fun g => ?_
    rw [if_pos]
    exact addOrderOf_eq_zero_iff'.2 fun n hn => by
      have := g.2
      intro hng
      simp only [nsmul_eq_mul] at hng
      rcases mul_eq_zero.1 hng with h | h
      · exact absurd (by exact_mod_cast h) hn.ne'
      · exact this h
  have key := h.2 ℤ 4 (fun _ => Finset.Icc (-3) 5) (by norm_num) (fun _ => by simp)
  have h21 : (∑ i : Fin 4, ((fun _ : Fin 4 => Finset.Icc (-3 : ℤ) 5) i).card - 4 ^ 2 + 1 : ℕ) = 21 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    rfl
  rw [hp, h21, top_inf_eq] at key
  have hsub : ((Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-3 : ℤ) 5).filter
      (fun v => ∀ i j : Fin 4, i ≠ j → v i ≠ v j ∧ v i ≠ -v j)).image (fun v => ∑ i, v i) ⊆
      (Finset.Icc (-6 : ℤ) 14 \ {-5, -3}) := by
    intro s hs
    simp only [Finset.mem_image, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hs
    obtain ⟨v, ⟨hv, hd⟩, rfl⟩ := hs
    rw [Fin.sum_univ_four]
    exact OMA.a356714_sum_mem _ _ _ _ (hv 0) (hv 1) (hv 2) (hv 3)
      (hd 0 1 (by decide)) (hd 0 2 (by decide)) (hd 0 3 (by decide))
      (hd 1 2 (by decide)) (hd 1 3 (by decide)) (hd 2 3 (by decide))
  have hle := Finset.card_le_card hsub
  have h19 : (Finset.Icc (-6 : ℤ) 14 \ {-5, -3}).card = 19 := by decide
  rw [h19] at hle
  have h' : ((21 : ℕ) : ℕ∞) ≤ ((19 : ℕ) : ℕ∞) := le_trans key (by exact_mod_cast hle)
  exact absurd (by exact_mod_cast h' : (21 : ℕ) ≤ 19) (by norm_num)
