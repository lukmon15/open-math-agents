import OMAStatements.S_mo_354276

namespace OMA.P_mo_354276

open OMA.S_mo_354276

private def aSeq (n : ℕ) : ℚ :=
  (Nat.factorial n : ℚ) / (2 : ℚ) ^ n

private lemma aSeq_holonomic : IsHolonomic aSeq := by
  refine ⟨1, fun _ => Polynomial.X + 1, fun _ => Polynomial.C 2, by omega, ?_, ?_⟩
  · intro _ n _
    simp
  · intro n _
    simp only [Fin.sum_univ_one, Fin.val_zero, add_zero, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_C, aSeq, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, pow_succ]
    ring

private lemma two_pow_mul_factorial_dvd (m : ℕ) :
    2 ^ m * Nat.factorial m ∣ Nat.factorial (2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h1, Nat.factorial_succ, Nat.factorial_succ, pow_succ, Nat.factorial_succ]
    have h2 : 2 ^ m * 2 * ((m + 1) * Nat.factorial m) =
        (2 * m + 2) * (2 ^ m * Nat.factorial m) := by ring
    rw [h2]
    rcases ih with ⟨c, hc⟩
    refine ⟨(2 * m + 1) * c, ?_⟩
    rw [hc]
    ring

private lemma two_pow_dvd_log_mul_factorial :
    ∀ k : ℕ, 1 ≤ k → 2 ^ k ∣ 2 ^ (Nat.log 2 k + 1) * Nat.factorial k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases hk1 : k = 1
    · subst hk1
      simp
    · have hk2 : 2 ≤ k := by omega
      set m := k / 2
      have hm1 : 1 ≤ m := by omega
      have hmk : m < k := by omega
      have hlog : Nat.log 2 k = Nat.log 2 m + 1 :=
        Nat.log_of_one_lt_of_le (by norm_num) hk2
      have hih : 2 ^ m ∣ 2 ^ (Nat.log 2 m + 1) * Nat.factorial m := ih m hmk hm1
      have hfac1 : 2 ^ m * Nat.factorial m ∣ Nat.factorial (2 * m) :=
        two_pow_mul_factorial_dvd m
      have hfac2 : Nat.factorial (2 * m) ∣ Nat.factorial k :=
        Nat.factorial_dvd_factorial (by omega)
      have hpow : 2 ^ k ∣ 2 ^ (2 * m + 1) := Nat.pow_dvd_pow 2 (by omega)
      have hstep1 : 2 ^ (2 * m + 1) ∣ 2 ^ (Nat.log 2 m + 2) * (2 ^ m * Nat.factorial m) := by
        rcases hih with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        have h3 : 2 ^ (Nat.log 2 m + 2) * (2 ^ m * Nat.factorial m) =
            2 * 2 ^ m * (2 ^ (Nat.log 2 m + 1) * Nat.factorial m) := by ring
        rw [h3, hc]
        ring
      have hstep2 : 2 ^ (Nat.log 2 m + 2) * (2 ^ m * Nat.factorial m) ∣
          2 ^ (Nat.log 2 k + 1) * Nat.factorial k := by
        rw [hlog]
        exact mul_dvd_mul_left _ (dvd_trans hfac1 hfac2)
      exact dvd_trans hpow (dvd_trans hstep1 hstep2)

private lemma rat_den_dvd_of_mul_eq_nat (q : ℚ) (D c : ℕ) (h : (D : ℚ) * q = (c : ℚ)) :
    q.den ∣ D := by
  have hden0 : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have h1 : (D : ℚ) * (q.num : ℚ) = (c : ℚ) * (q.den : ℚ) := by
    have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    rw [hq] at h
    field_simp [hden0] at h
    linarith
  have h2 : (D : ℤ) * q.num = (c : ℤ) * (q.den : ℤ) := by exact_mod_cast h1
  have h3 : D * q.num.natAbs = c * q.den := by
    have := congrArg Int.natAbs h2
    simpa [Int.natAbs_mul] using this
  have hdvd : q.den ∣ D * q.num.natAbs := ⟨c, by linarith⟩
  have hcop : Nat.Coprime q.den q.num.natAbs := q.reduced.symm
  exact hcop.dvd_of_dvd_mul_right hdvd

private lemma leastCommonDenom_aSeq_le (n : ℕ) (hn : 1 ≤ n) :
    leastCommonDenom aSeq n ≤ 2 * n := by
  have hdvd : leastCommonDenom aSeq n ∣ 2 ^ (Nat.log 2 n + 1) := by
    unfold leastCommonDenom
    refine Finset.lcm_dvd fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have h1 : 2 ^ k ∣ 2 ^ (Nat.log 2 k + 1) * Nat.factorial k :=
      two_pow_dvd_log_mul_factorial k hk.1
    have h2 : 2 ^ (Nat.log 2 k + 1) ∣ 2 ^ (Nat.log 2 n + 1) :=
      Nat.pow_dvd_pow 2 (Nat.add_le_add_right (Nat.log_mono_right hk.2) 1)
    have h3 : 2 ^ k ∣ 2 ^ (Nat.log 2 n + 1) * Nat.factorial k :=
      dvd_trans h1 (mul_dvd_mul_right h2 _)
    rcases h3 with ⟨c, hc⟩
    apply rat_den_dvd_of_mul_eq_nat (aSeq k) (2 ^ (Nat.log 2 n + 1)) c
    unfold aSeq
    have hpow0 : ((2 : ℚ) ^ k) ≠ 0 := by positivity
    rw [mul_div_assoc', div_eq_iff hpow0]
    have hcQ : ((2 : ℚ) ^ (Nat.log 2 n + 1)) * (Nat.factorial k : ℚ) =
        (2 : ℚ) ^ k * (c : ℚ) := by exact_mod_cast hc
    push_cast
    linarith
  have hle1 : leastCommonDenom aSeq n ≤ 2 ^ (Nat.log 2 n + 1) :=
    Nat.le_of_dvd (by positivity) hdvd
  have hlog : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  calc
    leastCommonDenom aSeq n ≤ 2 ^ (Nat.log 2 n + 1) := hle1
    _ = 2 * 2 ^ Nat.log 2 n := by ring
    _ ≤ 2 * n := by omega

private lemma odd_factor_two_mul_add_one_factorial (r : ℕ) :
    ∃ o : ℕ, Odd o ∧ Nat.factorial (2 * r + 1) = 2 ^ r * Nat.factorial r * o := by
  induction r with
  | zero =>
    exact ⟨1, odd_one, by simp⟩
  | succ r ih =>
    rcases ih with ⟨o, ho, hfac⟩
    refine ⟨(2 * r + 3) * o, Odd.mul ⟨r + 1, by ring⟩ ho, ?_⟩
    have h1 : 2 * (r + 1) + 1 = 2 * r + 3 := by omega
    rw [h1, Nat.factorial_succ, Nat.factorial_succ, hfac, pow_succ, Nat.factorial_succ]
    ring

private lemma odd_factor_two_pow_sub_one_factorial :
    ∀ m : ℕ, ∃ o : ℕ, Odd o ∧ Nat.factorial (2 ^ m - 1) = 2 ^ (2 ^ m - 1 - m) * o := by
  intro m
  induction m with
  | zero =>
    exact ⟨1, odd_one, by simp⟩
  | succ m ih =>
    rcases ih with ⟨o, ho, hfac⟩
    have hpow_ge : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hm_le : m ≤ 2 ^ m - 1 := by
      have : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
      omega
    have h1 : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by
      rw [pow_succ]
      omega
    rcases odd_factor_two_mul_add_one_factorial (2 ^ m - 1) with ⟨o', ho', hfac'⟩
    refine ⟨o * o', Odd.mul ho ho', ?_⟩
    rw [h1, hfac', hfac]
    have hexp : 2 ^ m - 1 + (2 ^ m - 1 - m) = 2 * (2 ^ m - 1) + 1 - (m + 1) := by omega
    rw [← hexp, pow_add]
    ring

private lemma two_pow_le_leastCommonDenom_aSeq (m : ℕ) (hm : 1 ≤ m) :
    2 ^ m ≤ leastCommonDenom aSeq (2 ^ m - 1) := by
  set k := 2 ^ m - 1
  have hk_ge : m ≤ k := by
    have : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
    omega
  have hk1 : 1 ≤ k := by omega
  rcases odd_factor_two_pow_sub_one_factorial m with ⟨o, ho, hfac⟩
  have hnum : ((aSeq k).den : ℚ) * aSeq k = ((aSeq k).num : ℚ) := by
    rw [mul_comm, Rat.mul_den_eq_num]
  have h1 : ((aSeq k).den : ℚ) * (Nat.factorial k : ℚ) =
      ((aSeq k).num : ℚ) * (2 : ℚ) ^ k := by
    unfold aSeq at hnum
    have hpow0 : ((2 : ℚ) ^ k) ≠ 0 := by positivity
    rw [mul_div_assoc', div_eq_iff hpow0] at hnum
    exact hnum
  have h2 : ((aSeq k).den : ℤ) * (Nat.factorial k : ℤ) =
      (aSeq k).num * ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast h1
  have h3 : (aSeq k).den * Nat.factorial k = (aSeq k).num.natAbs * 2 ^ k := by
    have := congrArg Int.natAbs h2
    simpa [Int.natAbs_mul] using this
  have hsplit : 2 ^ k = 2 ^ (k - m) * 2 ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hk_ge]
  rw [hfac, hsplit] at h3
  have h4 : 2 ^ (k - m) * ((aSeq k).den * o) = 2 ^ (k - m) * ((aSeq k).num.natAbs * 2 ^ m) := by
    linarith
  have h5 : (aSeq k).den * o = (aSeq k).num.natAbs * 2 ^ m :=
    mul_left_cancel₀ (by positivity) h4
  have hcop : Nat.Coprime (2 ^ m) o := by
    refine Nat.Coprime.pow_left m ?_
    rcases ho with ⟨t, rfl⟩
    exact Nat.coprime_two_left.mpr ⟨t, rfl⟩
  have hdvd_den : 2 ^ m ∣ (aSeq k).den :=
    hcop.dvd_of_dvd_mul_right ⟨(aSeq k).num.natAbs, by linarith⟩
  have hdvd_lcm : (aSeq k).den ∣ leastCommonDenom aSeq k :=
    Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hk1, le_refl k⟩)
  have hlcm_pos : 0 < leastCommonDenom aSeq k := by
    apply Nat.pos_of_ne_zero
    unfold leastCommonDenom
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    rcases h0 with ⟨i, _, hi⟩
    exact (aSeq i).den_ne_zero hi
  exact Nat.le_of_dvd hlcm_pos (dvd_trans hdvd_den hdvd_lcm)

private lemma quad_le_one_add_pow {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    1 + (n : ℝ) * δ + (n : ℝ) * ((n : ℝ) - 1) / 2 * δ ^ 2 ≤ (1 + δ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    push_cast
    rw [pow_succ (1 + δ) n]
    have hstep :
        (1 + (n : ℝ) * δ + (n : ℝ) * ((n : ℝ) - 1) / 2 * δ ^ 2) * (1 + δ) ≤
          (1 + δ) ^ n * (1 + δ) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hnn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
      cases n with
      | zero => norm_num
      | succ m =>
        push_cast
        have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith
    have hδ3 : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 * δ ^ 2 * δ :=
      mul_nonneg (mul_nonneg (div_nonneg hnn (by norm_num)) (sq_nonneg δ)) hδ
    have halg : 1 + ((n : ℝ) + 1) * δ + ((n : ℝ) + 1) * ((n : ℝ) + 1 - 1) / 2 * δ ^ 2 +
        (n : ℝ) * ((n : ℝ) - 1) / 2 * δ ^ 2 * δ =
        (1 + (n : ℝ) * δ + (n : ℝ) * ((n : ℝ) - 1) / 2 * δ ^ 2) * (1 + δ) := by ring
    linarith

lemma main_aux : type_of% @OMA.S_mo_354276.main := by
  refine ⟨aSeq, aSeq_holonomic, ?_, ?_⟩
  · intro M
    refine ⟨2 ^ (M + 1) - 1, ?_⟩
    have h1 : M < 2 ^ (M + 1) := by
      have : M + 1 < 2 ^ (M + 1) := Nat.lt_two_pow_self
      omega
    have h2 : 2 ^ (M + 1) ≤ leastCommonDenom aSeq (2 ^ (M + 1) - 1) :=
      two_pow_le_leastCommonDenom_aSeq (M + 1) (by omega)
    omega
  · intro c hc
    set δ := c - 1
    have hδ : 0 < δ := by linarith
    obtain ⟨K, hK⟩ := exists_nat_gt (4 / δ ^ 2 + 2)
    refine ⟨max 2 K, fun n hn => ?_⟩
    have hn2 : 2 ≤ n := le_trans (le_max_left 2 K) hn
    have hnK : K ≤ n := le_trans (le_max_right 2 K) hn
    have hnR : 4 / δ ^ 2 + 2 < (n : ℝ) := lt_of_lt_of_le hK (by exact_mod_cast hnK)
    have hδ2 : 0 < δ ^ 2 := by positivity
    have hmul : 4 < ((n : ℝ) - 1) * δ ^ 2 := by
      have h1 : 4 / δ ^ 2 < (n : ℝ) - 1 := by linarith
      have h2 := (div_lt_iff₀ hδ2).mp h1
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hquad : 1 + (n : ℝ) * δ + (n : ℝ) * ((n : ℝ) - 1) / 2 * δ ^ 2 ≤ c ^ n := by
      have hc' : 1 + δ = c := by ring
      simpa [hc'] using quad_le_one_add_pow (le_of_lt hδ) n
    have hden : (leastCommonDenom aSeq n : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast leastCommonDenom_aSeq_le n (by omega)
    nlinarith

end OMA.P_mo_354276

theorem OMA.solution : type_of% @OMA.S_mo_354276.main :=
  OMA.P_mo_354276.main_aux
