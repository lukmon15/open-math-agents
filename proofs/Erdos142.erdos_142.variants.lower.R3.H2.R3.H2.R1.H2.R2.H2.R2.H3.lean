import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H2_R2_H2_R2

-- Step Erdos142.erdos_142.variants.lower.R3.H2.R3.H2.R1.H2.R2.H2.R2.H3: hypothesis H3 of reduction Erdos142.erdos_142.variants.lower.R3.H2.R3.H2.R1.H2.R2.H2.R2
-- Credit: @josusanmartin
-- Put a maximum 4-AP-free subset of [1,L] shifted by 3L next to X: the gap of 2L blocks mixed progressions, and Behrend's bound makes r 4 L exceed 2 sqrt L for large L.

open Real

lemma oma_free4_of (s : Set ℕ)
    (h : ∀ a d : ℕ, 0 < d → a ∈ s → a + d ∈ s → a + 2 * d ∈ s → a + 3 * d ∈ s → False) :
    s.IsAPOfLengthFree 4 := by
  intro t hts ⟨a, d, hcard, heq⟩
  exfalso
  have hmem : ∀ n : ℕ, n < 4 → a + n * d ∈ s := by
    intro n hn
    apply hts
    rw [heq]
    exact ⟨n, by exact_mod_cast hn, by rw [smul_eq_mul]⟩
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have ht : t = {a} := by
      rw [heq]
      ext x
      simp only [smul_zero, add_zero, Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨n, _, rfl⟩; rfl
      · rintro rfl; exact ⟨0, by norm_num, rfl⟩
    rw [ht] at hcard
    simp at hcard
  · have h0 := hmem 0 (by norm_num)
    have h1 := hmem 1 (by norm_num)
    have h2 := hmem 2 (by norm_num)
    have h3 := hmem 3 (by norm_num)
    simp only [zero_mul, add_zero, one_mul] at h0 h1
    exact h a d hd h0 h1 h2 h3

lemma oma_free4_to (s : Set ℕ) (hs : s.IsAPOfLengthFree 4) (a d : ℕ) (hd : 0 < d)
    (h0 : a ∈ s) (h1 : a + d ∈ s) (h2 : a + 2 * d ∈ s) (h3 : a + 3 * d ∈ s) : False := by
  set t : Set ℕ := {x | ∃ n : ℕ, ∃ _ : (n : ℕ∞) < 4, a + n • d = x} with ht
  have hteq : t = ((({a, a + d, a + 2 * d, a + 3 * d} : Finset ℕ)) : Set ℕ) := by
    rw [ht]
    ext x
    simp only [Set.mem_setOf_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, smul_eq_mul]
    constructor
    · rintro ⟨n, hn, rfl⟩
      have hn' : n < 4 := by exact_mod_cast hn
      interval_cases n <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, by norm_num, by ring⟩
      · exact ⟨1, by norm_num, by ring⟩
      · exact ⟨2, by norm_num, by ring⟩
      · exact ⟨3, by norm_num, by ring⟩
  have hcard : ENat.card t = 4 := by
    rw [hteq, ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
    · rfl
    · omega
    · simp; omega
    · simp; omega
  have hsub : t ⊆ s := by
    rw [hteq]
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have := hs t hsub ⟨a, d, hcard, rfl⟩
  exact absurd this (by decide)

lemma oma_roth_big (L : ℕ) (hL : exp 81 ≤ L) : 4 * (L : ℝ) < (rothNumberNat L : ℝ) ^ 2 := by
  have hb := Behrend.roth_lower_bound (N := L)
  have hLpos : (0 : ℝ) < L := lt_of_lt_of_le (exp_pos 81) hL
  have hlog : 81 ≤ log L := by
    have := log_le_log (exp_pos 81) hL
    rwa [log_exp] at this
  set x := √(log (L : ℝ)) with hx
  have hx9 : 9 ≤ x := by
    rw [hx]; apply Real.le_sqrt_of_sq_le; linarith
  have hx2 : x ^ 2 = log L := by rw [hx]; exact sq_sqrt (by linarith)
  have hlog4 : log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num); linarith
  have hkey : 4 * exp (8 * x) < L := by
    have h4 : (4 : ℝ) = exp (log 4) := (exp_log (by norm_num)).symm
    rw [h4, ← exp_add, ← exp_log hLpos]
    apply exp_lt_exp.mpr
    nlinarith
  have he : exp (8 * x) * exp (-4 * x) ^ 2 = 1 := by
    rw [← exp_nat_mul, ← exp_add]; push_cast; ring_nf; exact exp_zero
  have hy0 : 0 ≤ (L : ℝ) * exp (-4 * x) := by positivity
  have hsq : ((L : ℝ) * exp (-4 * x)) ^ 2 ≤ (rothNumberNat L : ℝ) ^ 2 :=
    pow_le_pow_left₀ hy0 hb 2
  have hepos : 0 < exp (-4 * x) ^ 2 := by positivity
  have : 4 * (L : ℝ) < ((L : ℝ) * exp (-4 * x)) ^ 2 := by
    have h1 : 4 * exp (8 * x) * (L * exp (-4 * x) ^ 2) < L * (L * exp (-4 * x) ^ 2) :=
      mul_lt_mul_of_pos_right hkey (by positivity)
    have h2 : 4 * exp (8 * x) * ((L : ℝ) * exp (-4 * x) ^ 2) = 4 * (L : ℝ) := by
      calc 4 * exp (8 * x) * ((L : ℝ) * exp (-4 * x) ^ 2)
          = 4 * (L : ℝ) * (exp (8 * x) * exp (-4 * x) ^ 2) := by ring
        _ = 4 * (L : ℝ) := by rw [he, mul_one]
    rw [h2] at h1
    calc 4 * (L : ℝ) < L * (L * exp (-4 * x) ^ 2) := h1
      _ = ((L : ℝ) * exp (-4 * x)) ^ 2 := by ring
  linarith
lemma oma_maxcard (L : ℕ) :
    (∃ Y ⊆ Finset.Icc 1 L, Y.card = Erdos142.r 4 L ∧ (Y : Set ℕ).IsAPOfLengthFree 4) ∧
    ∀ S ⊆ Finset.Icc 1 L, (S : Set ℕ).IsAPOfLengthFree 4 → S.card ≤ Erdos142.r 4 L := by
  have hdef : Erdos142.r 4 L = sSup {x | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 L,
      ∃ _ : (S : Set ℕ).IsAPOfLengthFree 4, S.card = x} := by
    simp only [Erdos142.r, Set.IsAPOfLengthFree.maxCard, Nat.cast_ofNat]
  have hbdd : BddAbove {x | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 L,
      ∃ _ : (S : Set ℕ).IsAPOfLengthFree 4, S.card = x} := by
    refine ⟨L, ?_⟩
    rintro x ⟨S, hS, _, rfl⟩
    have := Finset.card_le_card hS
    simpa using this
  have hne : ({x | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 L,
      ∃ _ : (S : Set ℕ).IsAPOfLengthFree 4, S.card = x} : Set ℕ).Nonempty := by
    refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
    intro t ht ⟨a, d, hcard, _⟩
    have : t = ∅ := by
      simpa using ht
    rw [this] at hcard
    simp at hcard
  refine ⟨?_, ?_⟩
  · have := Nat.sSup_mem hne hbdd
    rw [← hdef] at this
    obtain ⟨Y, hY, hf, hc⟩ := this
    exact ⟨Y, hY, hc, hf⟩
  · intro S hS hf
    rw [hdef]
    exact le_csSup hbdd ⟨S, hS, hf, rfl⟩

lemma oma_roth_le_r (L : ℕ) : rothNumberNat L ≤ Erdos142.r 4 L := by
  obtain ⟨t, ht, hc, hf⟩ := rothNumberNat_spec L
  rw [← hc, ← Finset.card_image_of_injective t (add_left_injective 1)]
  apply (oma_maxcard L).2
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_range.mp (ht hy)
    rw [Finset.mem_Icc]; omega
  · apply oma_free4_of
    intro a d hd h0 h1 h2 _
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at h0 h1 h2
    obtain ⟨y0, m0, e0⟩ := h0
    obtain ⟨y1, m1, e1⟩ := h1
    obtain ⟨y2, m2, e2⟩ := h2
    have e0' : y0 + 1 = a := e0
    have e1' : y1 + 1 = a + d := e1
    have e2' : y2 + 1 = a + 2 * d := e2
    have := hf m0 m1 m2 (by omega)
    omega

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H2_R2_H2_R2.H3 := by
  refine Filter.eventually_atTop.mpr ?_
  refine ⟨⌈exp 81⌉₊, fun L hL => ?_⟩
  intro X hX hXf
  have hLr : exp 81 ≤ (L : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hL)
  have hbig := oma_roth_big L hLr
  have hroth := oma_roth_le_r L
  obtain ⟨Y, hY, hYc, hYf⟩ := (oma_maxcard L).1
  have hXb : ∀ x ∈ X, 1 ≤ x ∧ x ≤ L := fun x hx => Finset.mem_Icc.mp (hX hx)
  have hYb : ∀ y ∈ Y, 1 ≤ y ∧ y ≤ L := fun y hy => Finset.mem_Icc.mp (hY hy)
  have hcase : ∀ x ∈ X ∪ Y.image (· + 3 * L), (x ∈ (X : Set ℕ) ∧ x ≤ L) ∨
      (∃ y ∈ (Y : Set ℕ), x = y + 3 * L ∧ 1 ≤ y ∧ y ≤ L) := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact Or.inl ⟨h, (hXb x h).2⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      exact Or.inr ⟨y, hy, rfl, hYb y hy⟩
  have hdisj : Disjoint X (Y.image (· + 3 * L)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
    have h' : y + 3 * L ≤ L := (hXb _ hx).2
    have := (hYb y hy).1
    omega
  have hcard : (X ∪ Y.image (· + 3 * L)).card = X.card + Y.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (add_left_injective _)]
  refine ⟨X ∪ Y.image (· + 3 * L), Finset.subset_union_left, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_Icc]
    rcases Finset.mem_union.mp hx with h | h
    · have := hXb x h; omega
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      have := hYb y hy
      show 1 ≤ y + 3 * L ∧ y + 3 * L ≤ 4 * L
      omega
  · apply oma_free4_of
    intro a d hd h0 h1 h2 h3
    rcases hcase _ h0 with ⟨x0, b0⟩ | ⟨y0, m0, e0, l0, u0⟩ <;>
    rcases hcase _ h1 with ⟨x1, b1⟩ | ⟨y1, m1, e1, l1, u1⟩ <;>
    rcases hcase _ h2 with ⟨x2, b2⟩ | ⟨y2, m2, e2, l2, u2⟩ <;>
    rcases hcase _ h3 with ⟨x3, b3⟩ | ⟨y3, m3, e3, l3, u3⟩ <;>
    first
    | omega
    | exact oma_free4_to _ hXf a d hd x0 x1 x2 x3
    | exact oma_free4_to _ hYf y0 d hd m0 (by rwa [show y0 + d = y1 by omega])
        (by rwa [show y0 + 2 * d = y2 by omega]) (by rwa [show y0 + 3 * d = y3 by omega])
  · rw [hcard, ← hYc]; omega
  · rw [hcard]
    have h1 : (rothNumberNat L : ℝ) ≤ ((X.card + Y.card : ℕ) : ℝ) := by
      exact_mod_cast (hroth.trans (by rw [← hYc]; omega))
    have h2 : (rothNumberNat L : ℝ) ^ 2 ≤ ((X.card + Y.card : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : ((4 * L : ℕ) : ℝ) < ((X.card + Y.card : ℕ) : ℝ) ^ 2 := by push_cast at h2 ⊢; linarith
    exact_mod_cast h3
