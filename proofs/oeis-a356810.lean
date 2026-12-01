import OMAStatements.S_oeis_a356810

namespace A356810aux

open Real Set Filter Topology

noncomputable def E (x : ℝ) : ℝ := (Real.log x ^ (x - 1) - 1) / (Real.log x - 1)

lemma lhs_eq (x : ℝ) : OMA.S_oeis_a356810.lhs x = x ^ (x ^ E x) := rfl

lemma log_ne_one (x : ℝ) (hx : 0 < x) (hxe : x ≠ Real.exp 1) : Real.log x ≠ 1 := by
  intro h
  apply hxe
  rw [← h, Real.exp_log hx]

lemma E_ge_one (x : ℝ) (hx : 2 ≤ x) (hxe : x ≠ Real.exp 1) : 1 ≤ E x := by
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hL1 := log_ne_one x hx0 hxe
  unfold E
  rcases lt_or_gt_of_ne hL1 with h | h
  · have hP : Real.log x ^ (x - 1) ≤ Real.log x ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hL h.le (by linarith)
    rw [Real.rpow_one] at hP
    rw [le_div_iff_of_neg (by linarith)]
    linarith
  · have hP : Real.log x ^ (1 : ℝ) ≤ Real.log x ^ (x - 1) :=
      Real.rpow_le_rpow_of_exponent_le h.le (by linarith)
    rw [Real.rpow_one] at hP
    rw [le_div_iff₀ (by linarith)]
    linarith

lemma lhs_gt (x : ℝ) (hx : 2 ≤ x) (hxe : x ≠ Real.exp 1) :
    x + 1 < OMA.S_oeis_a356810.lhs x := by
  rw [lhs_eq]
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have h1 : x ≤ x ^ E x := by
    have := Real.rpow_le_rpow_of_exponent_le hx1 (E_ge_one x hx hxe)
    rwa [Real.rpow_one] at this
  have h2 : x ^ (2 : ℝ) ≤ x ^ (x ^ E x) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h3 : x ^ (2 : ℝ) = x ^ 2 := by norm_cast
  rw [h3] at h2
  nlinarith

lemma log_lt_one (x : ℝ) (hx : 0 < x) (hx2 : x ≤ 2) : Real.log x < 1 := by
  have h2 : Real.log x ≤ Real.log 2 := Real.log_le_log hx hx2
  linarith [Real.log_two_lt_d9]

lemma E_le_one (x : ℝ) (hx : 1 < x) (hx2 : x ≤ 2) : E x ≤ 1 := by
  have hL : 0 < Real.log x := Real.log_pos hx
  have hL1 : Real.log x < 1 := log_lt_one x (by linarith) hx2
  unfold E
  have hP : Real.log x ^ (1 : ℝ) ≤ Real.log x ^ (x - 1) :=
    Real.rpow_le_rpow_of_exponent_ge hL hL1.le (by linarith)
  rw [Real.rpow_one] at hP
  rw [div_le_iff_of_neg (by linarith)]
  linarith

lemma lhs_lt (x : ℝ) (hx : 1 < x) (hx2 : x ≤ 7 / 4) :
    OMA.S_oeis_a356810.lhs x < x + 1 := by
  rw [lhs_eq]
  have hx0 : 0 < x := by linarith
  have h1 : x ^ E x ≤ x := by
    have := Real.rpow_le_rpow_of_exponent_le hx.le (E_le_one x hx (by linarith))
    rwa [Real.rpow_one] at this
  have h2 : x ^ (x ^ E x) ≤ x ^ x := Real.rpow_le_rpow_of_exponent_le hx.le h1
  have h3 : x ^ x = x * x ^ (x - 1) := by
    rw [Real.rpow_sub hx0, Real.rpow_one]
    field_simp
  have h4 : x ^ (x - 1) ≤ 1 + (x - 1) * (x - 1) := by
    have := rpow_one_add_le_one_add_mul_self (s := x - 1) (by linarith)
      (p := x - 1) (by linarith) (by linarith)
    simpa [add_sub_cancel] using this
  have : x * x ^ (x - 1) ≤ x * (1 + (x - 1) * (x - 1)) := mul_le_mul_of_nonneg_left h4 hx0.le
  nlinarith

lemma lhs_two : OMA.S_oeis_a356810.lhs 2 = 4 := by
  rw [lhs_eq]
  have hL1 : Real.log 2 - 1 ≠ 0 := by linarith [Real.log_two_lt_d9]
  have : E 2 = 1 := by
    unfold E
    norm_num
    exact hL1
  rw [this, Real.rpow_one]
  norm_num

end A356810aux

namespace A356810aux

open Real Set Filter Topology

lemma log_lower (a : ℝ) (ha : 0 < a) : Real.log 2 - (2 / a - 1) ≤ Real.log a := by
  have h1 : Real.log (2 / a) = Real.log 2 - Real.log a := Real.log_div (by norm_num) ha.ne'
  have h2 := Real.log_le_sub_one_of_pos (show 0 < 2 / a by positivity)
  linarith

lemma log_upper (b : ℝ) (hb : 0 < b) : Real.log b ≤ Real.log 2 - (1 - b / 2) := by
  have h1 : Real.log (2 / b) = Real.log 2 - Real.log b := Real.log_div (by norm_num) hb.ne'
  have h2 := Real.one_sub_inv_le_log_of_pos (show 0 < 2 / b by positivity)
  rw [inv_div] at h2
  linarith

lemma rpow_le_of_pow (u q : ℝ) (p n : ℕ) (hu : 0 ≤ u) (hq : 0 ≤ q) (hn : n ≠ 0)
    (h : u ^ p ≤ q ^ n) : u ^ ((p : ℝ) / n) ≤ q := by
  rw [div_eq_mul_inv, Real.rpow_mul hu, Real.rpow_natCast]
  calc (u ^ p) ^ ((n : ℝ)⁻¹) ≤ (q ^ n) ^ ((n : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) h (by positivity)
    _ = q := Real.pow_rpow_inv_natCast hq hn

/-- The numerator of E'(x), multiplied by x log x. -/
noncomputable def Nf (x : ℝ) : ℝ :=
  Real.log x * (1 - Real.log x ^ (x - 1)) -
    Real.log x ^ (x - 1) * (1 - Real.log x) * ((x - 1) + x * Real.log x * Real.log (Real.log x))

lemma N_piece (x a b la ub qb ta : ℝ) (hax : a ≤ x) (hxb : x ≤ b) (ha0 : 0 < a)
    (hla : la ≤ Real.log x) (hub : Real.log x ≤ ub) (hub1 : ub < 1) (hla0 : 0 < la)
    (hta : ta ≤ x - 1) (hta0 : 0 ≤ ta) (hq : ub ^ ta ≤ qb) (hqb1 : qb ≤ 1)
    (hnum : 0 < la * (1 - qb) - qb * (1 - la) * max 0 (a * la * (ub - 1) + (b - 1))) :
    0 ≤ Nf x := by
  unfold Nf
  set L := Real.log x with hLdef
  set P := L ^ (x - 1) with hPdef
  have hL0 : 0 < L := by linarith
  have hL1 : L < 1 := by linarith
  have hP0 : 0 ≤ P := Real.rpow_nonneg hL0.le _
  have hPq : P ≤ qb := by
    calc P ≤ L ^ ta := Real.rpow_le_rpow_of_exponent_ge hL0 hL1.le hta
      _ ≤ ub ^ ta := Real.rpow_le_rpow hL0.le hub hta0
      _ ≤ qb := hq
  have hlogL : Real.log L ≤ ub - 1 := by
    have := Real.log_le_sub_one_of_pos hL0
    linarith
  have hxL : a * la ≤ x * L := mul_le_mul hax hla hla0.le (by linarith)
  have hY : (x - 1) + x * L * Real.log L ≤ a * la * (ub - 1) + (b - 1) := by
    have h1 : x * L * Real.log L ≤ x * L * (ub - 1) :=
      mul_le_mul_of_nonneg_left hlogL (mul_nonneg (by linarith) hL0.le)
    have h2 : x * L * (ub - 1) ≤ a * la * (ub - 1) :=
      mul_le_mul_of_nonpos_right hxL (by linarith)
    linarith
  set M := max 0 (a * la * (ub - 1) + (b - 1)) with hM
  have hM0 : 0 ≤ M := le_max_left _ _
  have hYM : (x - 1) + x * L * Real.log L ≤ M := le_trans hY (le_max_right _ _)
  have hA : P * (1 - L) * ((x - 1) + x * L * Real.log L) ≤ qb * (1 - la) * M := by
    have h1 : P * (1 - L) * ((x - 1) + x * L * Real.log L) ≤ P * (1 - L) * M :=
      mul_le_mul_of_nonneg_left hYM (mul_nonneg hP0 (by linarith))
    have h2 : P * (1 - L) ≤ qb * (1 - la) := mul_le_mul hPq (by linarith) (by linarith)
      (by linarith)
    have h3 : P * (1 - L) * M ≤ qb * (1 - la) * M := mul_le_mul_of_nonneg_right h2 hM0
    linarith
  have hB : la * (1 - qb) ≤ L * (1 - P) := mul_le_mul hla (by linarith) (by linarith)
    (by linarith)
  linarith

lemma Nf_nonneg (x : ℝ) (h1 : 7 / 4 ≤ x) (h2 : x ≤ 2) : 0 ≤ Nf x := by
  have hx0 : 0 < x := by linarith
  have l2a := Real.log_two_gt_d9
  have l2b := Real.log_two_lt_d9
  have hlo : ∀ a : ℝ, 0 < a → a ≤ x → (0.6931471803 : ℝ) - (2 / a - 1) ≤ Real.log x := by
    intro a ha hax
    have := log_lower a ha
    have := Real.log_le_log ha hax
    linarith
  have hhi : ∀ b : ℝ, 0 < b → x ≤ b → Real.log x ≤ (0.6931471808 : ℝ) - (1 - b / 2) := by
    intro b hb hxb
    have := log_upper b hb
    have := Real.log_le_log hx0 hxb
    linarith
  by_cases c1 : x ≤ 9 / 5
  · apply N_piece x (7 / 4) (9 / 5) _ _ (0.677) (3 / 4) h1 c1 (by norm_num)
      (hlo (7 / 4) (by norm_num) h1) (hhi (9 / 5) (by norm_num) c1) (by norm_num) (by norm_num)
      (by linarith) (by norm_num) _ (by norm_num) (by norm_num [max_def])
    have := rpow_le_of_pow ((0.6931471808 : ℝ) - (1 - 9 / 5 / 2)) 0.677 3 4 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num at this ⊢
    exact this
  by_cases c2 : x ≤ 15 / 8
  · push Not at c1
    apply N_piece x (9 / 5) (15 / 8) _ _ (0.693) (4 / 5) c1.le c2 (by norm_num)
      (hlo (9 / 5) (by norm_num) c1.le) (hhi (15 / 8) (by norm_num) c2) (by norm_num)
      (by norm_num) (by linarith) (by norm_num) _ (by norm_num) (by norm_num [max_def])
    have := rpow_le_of_pow ((0.6931471808 : ℝ) - (1 - 15 / 8 / 2)) 0.693 4 5 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num at this ⊢
    exact this
  by_cases c3 : x ≤ 31 / 16
  · push Not at c2
    apply N_piece x (15 / 8) (31 / 16) _ _ (0.698) (7 / 8) c2.le c3 (by norm_num)
      (hlo (15 / 8) (by norm_num) c2.le) (hhi (31 / 16) (by norm_num) c3) (by norm_num)
      (by norm_num) (by linarith) (by norm_num) _ (by norm_num) (by norm_num [max_def])
    have := rpow_le_of_pow ((0.6931471808 : ℝ) - (1 - 31 / 16 / 2)) 0.698 7 8 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num at this ⊢
    exact this
  · push Not at c3
    apply N_piece x (31 / 16) 2 _ _ (0.711) (15 / 16) c3.le h2 (by norm_num)
      (hlo (31 / 16) (by norm_num) c3.le) (hhi 2 (by norm_num) h2) (by norm_num)
      (by norm_num) (by linarith) (by norm_num) _ (by norm_num) (by norm_num [max_def])
    have := rpow_le_of_pow ((0.6931471808 : ℝ) - (1 - 2 / 2)) 0.711 15 16 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num at this ⊢
    exact this

end A356810aux

namespace A356810aux

open Real Set Filter Topology

lemma E_hasDeriv (x : ℝ) (hx : 1 < x) (hx2 : x ≤ 2) :
    HasDerivAt E (Nf x / (x * Real.log x * (Real.log x - 1) ^ 2)) x := by
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos hx
  have hL1' : Real.log x < 1 := log_lt_one x hx0 hx2
  have hL1 : Real.log x - 1 ≠ 0 := by linarith
  have hP := (Real.hasDerivAt_log hx0.ne').rpow ((hasDerivAt_id x).sub_const 1) hL
  have hE := (hP.sub_const 1).div ((Real.hasDerivAt_log hx0.ne').sub_const 1) hL1
  have hfun : ((fun y => Real.log y ^ (id y - 1) - 1) / fun y => Real.log y - 1) = E := by
    funext y; simp [E]
  rw [hfun] at hE
  refine hE.congr_deriv ?_
  simp only [id]
  rw [Real.rpow_sub_one hL.ne' (x - 1)]
  unfold Nf
  field_simp
  ring

lemma E_mono : MonotoneOn E (Icc (7 / 4) 2) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · intro x hx
    exact (E_hasDeriv x (by linarith [hx.1]) hx.2).continuousAt.continuousWithinAt
  · rw [interior_Icc]
    intro x hx
    exact (E_hasDeriv x (by linarith [hx.1]) hx.2.le).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    rw [(E_hasDeriv x (by linarith [hx.1]) hx.2.le).deriv]
    have hL : 0 < Real.log x := Real.log_pos (by linarith [hx.1])
    apply div_nonneg (Nf_nonneg x hx.1.le hx.2.le)
    have : 0 < x := by linarith [hx.1]
    positivity

lemma E_pos (x : ℝ) (hx : 1 < x) (hx2 : x ≤ 2) : 0 < E x := by
  have hL : 0 < Real.log x := Real.log_pos hx
  have hL1 : Real.log x < 1 := log_lt_one x (by linarith) hx2
  have hP : Real.log x ^ (x - 1) < 1 := Real.rpow_lt_one hL.le hL1 (by linarith)
  unfold E
  exact div_pos_of_neg_of_neg (by linarith) (by linarith)

lemma lhs_contAt (x : ℝ) (hx : 1 < x) (hx2 : x ≤ 2) :
    ContinuousAt OMA.S_oeis_a356810.lhs x := by
  have hx0 : x ≠ 0 := by linarith
  have hE : ContinuousAt E x := (E_hasDeriv x hx hx2).continuousAt
  have h1 : ContinuousAt (fun y => y ^ E y) x :=
    ContinuousAt.rpow continuousAt_id hE (Or.inl hx0)
  exact ContinuousAt.rpow continuousAt_id h1 (Or.inl hx0)

lemma root_id (x : ℝ) (hx : 1 < x) (h : OMA.S_oeis_a356810.lhs x = x + 1) :
    x ^ E x - 1 = Real.log (1 + 1 / x) / Real.log x := by
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos hx
  rw [lhs_eq] at h
  have h1 := congrArg Real.log h
  rw [Real.log_rpow hx0] at h1
  have h2 : x + 1 = x * (1 + 1 / x) := by field_simp
  rw [h2, Real.log_mul hx0.ne' (by have := one_div_pos.mpr hx0; linarith)] at h1
  rw [eq_div_iff hL.ne']
  linarith

lemma strict (x y : ℝ) (hx : 7 / 4 ≤ x) (hxy : x < y) (hy : y ≤ 2) :
    x ^ E x - 1 - Real.log (1 + 1 / x) / Real.log x <
      y ^ E y - 1 - Real.log (1 + 1 / y) / Real.log y := by
  have hx0 : 0 < x := by linarith
  have h1 : x ^ E x < y ^ E x := Real.rpow_lt_rpow hx0.le hxy (E_pos x (by linarith) (by linarith))
  have h2 : y ^ E x ≤ y ^ E y := Real.rpow_le_rpow_of_exponent_le (by linarith)
    (E_mono ⟨hx, by linarith⟩ ⟨by linarith, hy⟩ hxy.le)
  have hLx : 0 < Real.log x := Real.log_pos (by linarith)
  have hLxy : Real.log x < Real.log y := Real.log_lt_log hx0 hxy
  have hn : Real.log (1 + 1 / y) ≤ Real.log (1 + 1 / x) := by
    apply Real.log_le_log (by have := one_div_pos.mpr (show 0 < y by linarith); linarith)
    have : 1 / y ≤ 1 / x := one_div_le_one_div_of_le hx0 hxy.le
    linarith
  have hn0 : 0 < Real.log (1 + 1 / x) := Real.log_pos (by
    have : 0 < 1 / x := one_div_pos.mpr hx0
    linarith)
  have h3 : Real.log (1 + 1 / y) / Real.log y ≤ Real.log (1 + 1 / x) / Real.log y :=
    div_le_div_of_nonneg_right hn (by linarith)
  have h4 : Real.log (1 + 1 / x) / Real.log y < Real.log (1 + 1 / x) / Real.log x :=
    div_lt_div_of_pos_left hn0 hLx hLxy
  linarith

lemma sol_range (x : ℝ) (h1 : 1 ≤ x) (he : x ≠ Real.exp 1)
    (h : OMA.S_oeis_a356810.lhs x = x + 1) : 7 / 4 < x ∧ x < 2 := by
  rcases eq_or_lt_of_le h1 with h1 | h1
  · subst h1
    rw [lhs_eq, Real.one_rpow] at h
    norm_num at h
  constructor
  · by_contra hc
    push Not at hc
    have := lhs_lt x h1 hc
    linarith
  · by_contra hc
    push Not at hc
    have := lhs_gt x hc he
    linarith

end A356810aux

open A356810aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a356810.main := by
  have hcont : ContinuousOn (fun x => OMA.S_oeis_a356810.lhs x - (x + 1)) (Set.Icc (7 / 4) 2) := by
    intro x hx
    exact ((lhs_contAt x (by linarith [hx.1]) hx.2).sub
      (continuousAt_id.add continuousAt_const)).continuousWithinAt
  have ha : OMA.S_oeis_a356810.lhs (7 / 4) - (7 / 4 + 1) < 0 := by
    have := lhs_lt (7 / 4) (by norm_num) le_rfl
    linarith
  have hb : OMA.S_oeis_a356810.lhs 2 - (2 + 1) = 1 := by
    rw [lhs_two]; norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc ((fun x => OMA.S_oeis_a356810.lhs x - (x + 1)) (7 / 4))
      ((fun x => OMA.S_oeis_a356810.lhs x - (x + 1)) 2) := by
    constructor
    · simp only; linarith
    · simp only; rw [hb]; norm_num
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc (by norm_num : (7 / 4 : ℝ) ≤ 2) hcont hmem
  have he : ∀ z : ℝ, z ≤ 2 → z ≠ Real.exp 1 := by
    intro z hz hze
    have := Real.exp_one_gt_d9
    linarith
  have hrsol : OMA.S_oeis_a356810.lhs r = r + 1 := by simp only at hr0; linarith
  refine ⟨r, ⟨by linarith [hr.1], he r hr.2, hrsol⟩, ?_⟩
  rintro y ⟨hy1, hye, hy⟩
  obtain ⟨ry1, ry2⟩ := sol_range r (by linarith [hr.1]) (he r hr.2) hrsol
  obtain ⟨yy1, yy2⟩ := sol_range y hy1 hye hy
  have er := root_id r (by linarith) hrsol
  have ey := root_id y (by linarith) hy
  rcases lt_trichotomy y r with h | h | h
  · have := strict y r yy1.le h ry2.le
    linarith
  · exact h
  · have := strict r y ry1.le h yy2.le
    linarith

-- The statement statements/oeis-a356810.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
