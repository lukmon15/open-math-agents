import FormalConjectures.ErdosProblems.«294»

open Filter Real Finset Chebyshev

theorem OMA.solution : type_of% @Erdos294.erdos_294.variants.erdos_graham_upper := by
  refine Asymptotics.IsBigO.of_bound 200 ?_
  filter_upwards [eventually_gt_atTop 1] with N hN
  have hN : (1 : ℝ) < N := by exact_mod_cast hN
  set x := log (N : ℝ)
  have hx0 : 0 < x := log_pos hN
  have hq1 : 1 ≤ 100 * (N / x) := by
    rw [mul_div_assoc', le_div_iff₀ hx0]; linarith [log_le_self (Nat.cast_nonneg N)]
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul _ (Nat.floor_pos.2 hq1).ne'
  have h5 : 100 * N < p * x := by
    rw [← div_lt_iff₀ hx0, ← mul_div_assoc']
    exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hlt)
  set L := N / p
  have hL : (L : ℝ) ≤ x / 100 :=
    Nat.cast_div_le.trans (by rw [div_le_div_iff₀ (Nat.cast_pos.2 hp.pos) (by norm_num)]; linarith)
  have hψ := psi_le_const_mul_self (Nat.cast_nonneg L)
  rw [psi_eq_log_lcmUpto] at hψ
  set D := Nat.lcmUpto L
  have hE := quadratic_le_exp_of_nonneg (half_pos hx0).le
  have hEE : exp (x / 2) * exp (x / 2) = N := by rw [← exp_add, add_halves]; exact exp_log (by linarith)
  have hD : (D : ℝ) ≤ exp (x / 2) := (le_exp_log _).trans (exp_le_exp.2 (by
    linarith [mul_le_mul_of_nonneg_right (log_le_self (by norm_num : (0:ℝ) ≤ 4)) (Nat.cast_nonneg L)]))
  have hm : x * exp (x / 2) ≤ p := by
    nlinarith [mul_le_mul_of_nonneg_left hE (exp_pos (x / 2)).le, mul_pos (mul_pos hx0 hx0) (exp_pos (x / 2)), mul_pos hx0 (exp_pos (x / 2)), exp_pos (x / 2)]
  have h : (L * D : ℝ) < p := by
    linarith [mul_le_mul hL hD (Nat.cast_nonneg _) (by positivity), mul_pos hx0 (exp_pos (x / 2))]
  replace h : L * D < p := by exact_mod_cast h
  have ht : Erdos294.t N ≤ p := Nat.sInf_le ⟨hp.pos, fun ⟨s, hps, hs, hsum⟩ => by
    set J := s.filter (p ∣ ·)
    set R := s.filter (¬p ∣ ·)
    set E := ∏ n ∈ R, n
    have hJm : ∀ n ∈ J, n / p ∈ Icc 1 L := fun n hn => mem_Icc.2
      ⟨(Nat.one_le_div_iff hp.pos).2 (hs n (mem_filter.1 hn).1).1, Nat.div_le_div_right (hs n (mem_filter.1 hn).1).2⟩
    have hnat : p * (D * E) = E * ∑ n ∈ J, D / (n / p) + ∑ n ∈ R, p * (D * (E / n)) := by
      apply Nat.cast_injective (R := ℚ)
      rw [← mul_one ((p * (D * E) : ℕ) : ℚ), ← hsum, mul_sum, ← sum_filter_add_sum_filter_not s (p ∣ ·)]
      push_cast [mul_sum]
      congr 1 <;> refine sum_congr rfl fun n hn => ?_
      · rw [Nat.cast_div_charZero (show n / p ∣ D from dvd_lcm (hJm n hn)),
          Nat.cast_div_charZero (mem_filter.1 hn).2, div_div_eq_mul_div]
        ring
      · rw [Nat.cast_div_charZero (dvd_prod_of_mem _ hn : n ∣ E)]
        ring
    set A := ∑ n ∈ J, D / (n / p)
    have hdvd : p ∣ E * A := by
      have := dvd_mul_right p (D * E)
      rw [hnat] at this
      exact (Nat.dvd_add_left (dvd_sum fun n _ => dvd_mul_right _ _)).1 this
    have hApos : D / (p / p) ≤ A := single_le_sum (f := fun n => D / (n / p))
      (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨hps, dvd_rfl⟩)
    rw [Nat.div_self hp.pos, Nat.div_one] at hApos
    have hAle : A ≤ L * D :=
      (sum_le_card_nsmul _ _ _ fun n _ => Nat.div_le_self _ _).trans (Nat.mul_le_mul_right _
        ((card_le_card_of_injOn _ hJm fun a ha b hb e =>
          (Nat.div_left_inj (mem_filter.1 ha).2 (mem_filter.1 hb).2).1 e).trans (by simp)))
    exact not_lt.2 (Nat.le_of_dvd ((Nat.lcmUpto_pos L).trans_le hApos) ((Nat.Coprime.prod_right fun n hn =>
      hp.coprime_iff_not_dvd.2 (mem_filter.1 hn).2).dvd_of_dvd_mul_left hdvd)) (hAle.trans_lt h)⟩
  have := Nat.floor_le (zero_le_one.trans hq1)
  rify at ht hle
  rw [Real.norm_natCast]
  linarith [le_norm_self ((N : ℝ) / x)]
