import OMAStatements.S_oeis_a335435

namespace OMA.A335435Aux

open OMA.S_oeis_a335435
open Polynomial in
theorem T_eq (c k j q P : ℕ) (hP : 0 < P) (hjk : j < k + 1)
    (h : ∀ t ≤ k, prime (c + t) = q + P * t ^ j) : T (c + k) c = j := by
  set Q : Polynomial ℚ := C (P:ℚ) * (X - C (c:ℚ)) ^ j + C (q:ℚ) with hQ
  have hQdeg : Q.natDegree = j := by
    rw [hQ, natDegree_add_C, natDegree_C_mul (by exact_mod_cast hP.ne'), natDegree_pow,
      natDegree_X_sub_C, mul_one]
  have hQev : ∀ t ≤ k, Q.eval ((c + t : ℕ) : ℚ) = (prime (c + t) : ℚ) := by
    intro t ht; rw [h t ht]; simp [hQ]; ring
  have hmem : j ∈ {d : ℕ | ∃ P : Polynomial ℚ, P.natDegree ≤ d ∧
      ∀ i ∈ Finset.Icc c (c + k), P.eval (i : ℚ) = (prime i : ℚ)} := by
    refine ⟨Q, hQdeg.le, fun i hi => ?_⟩
    rw [Finset.mem_Icc] at hi
    obtain ⟨t, rfl⟩ : ∃ t, i = c + t := ⟨i - c, by omega⟩
    exact hQev t (by omega)
  unfold T
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨j, hmem⟩
  rintro d ⟨R, hR, hRev⟩
  by_contra hd
  push Not at hd
  have hinj : Function.Injective (fun t : Fin (k + 1) => ((c + t.val : ℕ) : ℚ)) := by
    intro a b hab; simp only [Nat.cast_inj, Nat.add_left_cancel_iff] at hab; exact Fin.ext hab
  have hEq : Q = R := by
    apply eq_of_natDegree_lt_card_of_eval_eq Q R hinj
    · intro t
      rw [hQev t.val (by omega), hRev _ (by simp [Finset.mem_Icc]; omega)]
    · simp; omega
  rw [← hEq] at hR
  omega
theorem key_ineq (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (K : ℕ) :
    1 - K * x ≤ (1 - x) ^ K ∧ (1 - x) ^ K ≤ 1 - K * x + K ^ 2 * x ^ 2 := by
  constructor
  · have := one_add_mul_le_pow (a := -x) (by linarith) K
    simpa [sub_eq_add_neg, mul_neg] using this
  · induction K with
    | zero => simp
    | succ K ih =>
      push_cast
      rw [pow_succ]
      have h1 : 0 ≤ 1 - x := by linarith
      have hK : (0:ℝ) ≤ K := Nat.cast_nonneg K
      nlinarith [mul_le_mul_of_nonneg_right ih h1, sq_nonneg x,
        mul_nonneg (mul_nonneg (sq_nonneg (K:ℝ)) (sq_nonneg x)) hx0, mul_nonneg hK (sq_nonneg x)]

theorem nu_lt (h : Finset ℕ) (hadm : Admissible h) (p : ℕ) (hp : p.Prime) : nu p h < p := by
  obtain ⟨r, hr⟩ := hadm p hp
  unfold nu
  have hsub : h.image (· % p) ⊆ Finset.range p := by
    intro y hy
    simp only [Finset.mem_image] at hy
    obtain ⟨d, _, rfl⟩ := hy
    exact Finset.mem_range.2 (Nat.mod_lt _ hp.pos)
  have hne : (p - r % p) % p ∉ h.image (· % p) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro d hd hdeq
    apply hr d hd
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hdeq]
    have hrp := Nat.mod_lt r hp.pos
    rcases Nat.eq_zero_or_pos (r % p) with h0 | h0
    · simp [h0]
    · rw [Nat.mod_eq_of_lt (show p - r % p < p by omega), show r % p + (p - r % p) = p by omega,
        Nat.mod_self]
  calc (h.image (· % p)).card < (Finset.range p).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
          ⟨hsub, fun heq => hne (heq ▸ Finset.mem_range.2 (Nat.mod_lt _ hp.pos))⟩)
    _ = p := Finset.card_range p

theorem nu_large (h : Finset ℕ) (p : ℕ) (hp : ∀ d ∈ h, d < p) : nu p h = h.card := by
  unfold nu
  rw [Finset.card_image_of_injOn]
  intro a ha b hb hab
  simp only at hab
  rwa [Nat.mod_eq_of_lt (hp a ha), Nat.mod_eq_of_lt (hp b hb)] at hab

/-- the factor of the singular series -/
theorem factor_bound (K M nu : ℕ) (p : ℕ) (hp2 : 2 ≤ p) (hnu : nu < p)
    (hlarge : M ≤ p → nu = K) :
    0 < (1 - (nu : ℝ) / p) / (1 - 1 / (p : ℝ)) ^ K ∧
    |(1 - (nu : ℝ) / p) / (1 - 1 / (p : ℝ)) ^ K - 1| ≤
      (2 ^ K * K ^ 2 + (2 ^ K + 1) * M ^ 2) * (1 / (p : ℝ) ^ 2) := by
  have hp : (2:ℝ) ≤ p := by exact_mod_cast hp2
  have hp0 : (0:ℝ) < p := by linarith
  set x : ℝ := 1 / p with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 2 := by rw [hx]; exact one_div_le_one_div_of_le (by norm_num) hp
  have hnux : (nu : ℝ) / p = nu * x := by rw [hx]; ring
  have hx2 : 1 / (p:ℝ) ^ 2 = x ^ 2 := by rw [hx]; ring
  rw [hnux, hx2]
  have hnu1 : (nu : ℝ) * x < 1 := by
    rw [hx, mul_one_div, div_lt_one hp0]; exact_mod_cast hnu
  have hD : (1 / 2 : ℝ) ^ K ≤ (1 - x) ^ K := pow_le_pow_left₀ (by norm_num) (by linarith) K
  have hDpos : 0 < (1 - x) ^ K := lt_of_lt_of_le (by positivity) hD
  have hDinv : 1 / (1 - x) ^ K ≤ 2 ^ K := by
    rw [div_le_iff₀ hDpos]
    calc (1:ℝ) = 2 ^ K * (1 / 2) ^ K := by rw [← mul_pow]; norm_num
      _ ≤ 2 ^ K * (1 - x) ^ K := by gcongr
  have hD1 : (1 - x) ^ K ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  refine ⟨div_pos (by linarith) hDpos, ?_⟩
  have h2K : (0:ℝ) ≤ 2 ^ K := by positivity
  have h21 : (2:ℝ) ^ K * (1 / 2) ^ K = 1 := by rw [← mul_pow]; norm_num
  have hKsq : (0:ℝ) ≤ (K:ℝ) ^ 2 := by positivity
  have hM : (0:ℝ) ≤ (M:ℝ) ^ 2 := by positivity
  rw [div_sub_one hDpos.ne', abs_div, abs_of_pos hDpos, div_le_iff₀ hDpos]
  by_cases hMp : M ≤ p
  · rw [hlarge hMp]
    obtain ⟨l, u⟩ := key_ineq x hx0.le (by linarith) K
    have : |1 - (K:ℝ) * x - (1 - x) ^ K| ≤ K ^ 2 * x ^ 2 := by
      rw [abs_le]; constructor <;> linarith
    calc |1 - (K:ℝ) * x - (1 - x) ^ K| ≤ K ^ 2 * x ^ 2 := this
      _ = 2 ^ K * K ^ 2 * x ^ 2 * (1 / 2) ^ K := by
          rw [show (2:ℝ) ^ K * K ^ 2 * x ^ 2 * (1 / 2) ^ K = K ^ 2 * x ^ 2 * (2 ^ K * (1 / 2) ^ K) by
            ring, h21, mul_one]
      _ ≤ 2 ^ K * K ^ 2 * x ^ 2 * (1 - x) ^ K := by gcongr
      _ ≤ (2 ^ K * K ^ 2 + (2 ^ K + 1) * M ^ 2) * x ^ 2 * (1 - x) ^ K := by
          gcongr; nlinarith
  · push Not at hMp
    have hMx : 1 ≤ (M:ℝ) * x := by
      rw [hx, mul_one_div, le_div_iff₀ hp0, one_mul]; exact_mod_cast hMp.le
    have hMx2 : 1 ≤ (M:ℝ) ^ 2 * x ^ 2 := by nlinarith
    have hnu0 : (0:ℝ) ≤ nu * x := by positivity
    have : |1 - (nu:ℝ) * x - (1 - x) ^ K| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith
    calc |1 - (nu:ℝ) * x - (1 - x) ^ K| ≤ 1 := this
      _ = 2 ^ K * (1 / 2) ^ K := h21.symm
      _ ≤ 2 ^ K * (1 - x) ^ K := by gcongr
      _ ≤ ((2 ^ K + 1) * (M ^ 2 * x ^ 2)) * (1 - x) ^ K := by
          gcongr; nlinarith
      _ ≤ (2 ^ K * K ^ 2 + (2 ^ K + 1) * M ^ 2) * x ^ 2 * (1 - x) ^ K := by
          gcongr ?_ * _; nlinarith [mul_nonneg h2K hKsq, sq_nonneg x]

theorem singSeries_pos (h : Finset ℕ) (hadm : Admissible h) : 0 < singSeries h := by
  set K := h.card
  set M := h.sup id + 1
  set C : ℝ := 2 ^ K * K ^ 2 + (2 ^ K + 1) * M ^ 2
  set F : Nat.Primes → ℝ := fun p =>
    (1 - (nu (p : ℕ) h : ℝ) / ((p : ℕ) : ℝ)) / (1 - 1 / ((p : ℕ) : ℝ)) ^ K with hF
  have hb : ∀ p : Nat.Primes, 0 < F p ∧ |F p - 1| ≤ C * (1 / ((p:ℕ):ℝ) ^ 2) := by
    intro p
    apply factor_bound K M (nu p h) p p.2.two_le (nu_lt h hadm p p.2)
    intro hMp
    apply nu_large
    intro d hd
    have : d ≤ h.sup id := Finset.le_sup (f := id) hd
    omega
  have hs : Summable (fun p : Nat.Primes => F p - 1) := by
    have h1 : Summable (fun n : ℕ => C * (1 / (n:ℝ) ^ 2)) :=
      (Real.summable_one_div_nat_pow.2 (by norm_num)).mul_left C
    have h2 := h1.comp_injective (i := (Subtype.val : Nat.Primes → ℕ)) Subtype.val_injective
    refine Summable.of_norm_bounded h2 (fun p => ?_)
    rw [Real.norm_eq_abs]; exact (hb p).2
  have hlog : Summable (fun p : Nat.Primes => Real.log (F p)) := by
    have := Real.summable_log_one_add_of_summable hs
    simpa using this
  have := Real.rexp_tsum_eq_tprod (fun p => (hb p).1) hlog
  unfold singSeries
  rw [← hF, ← this]
  exact Real.exp_pos _
theorem consec (q k : ℕ) (f : ℕ → ℕ) (hf : StrictMono f)
    (hpr : ∀ t ≤ k, (q + f t).Prime)
    (hno : ∀ e ≤ f k, (∀ t ≤ k, e ≠ f t) → ¬ (q + e).Prime) :
    ∀ t ≤ k, Nat.nth Nat.Prime (Nat.count Nat.Prime q + t) = q + f t := by
  intro t ht
  have hc : Nat.count Nat.Prime (q + f t) = Nat.count Nat.Prime q + t := by
    rw [Nat.count_add]
    congr 1
    rw [Nat.count_eq_card_filter_range]
    have : (Finset.range (f t)).filter (fun i => (q + i).Prime) = (Finset.range t).image f := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hi, hip⟩
        by_contra hne
        push Not at hne
        apply hno i (hi.le.trans (hf.monotone ht)) _ hip
        intro s hs his
        subst his
        have : s < t := hf.lt_iff_lt.1 hi
        exact hne s this rfl
      · rintro ⟨s, hs, rfl⟩
        exact ⟨hf hs, hpr s (by omega)⟩
    rw [this, Finset.card_image_of_injective _ hf.injective, Finset.card_range]
  rw [← hc]
  exact Nat.nth_count (hpr t ht)
open Filter Asymptotics in
theorem g_top (K : ℕ) : Tendsto (fun x : ℕ => (x : ℝ) / Real.log x ^ K) atTop atTop := by
  have h0 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 K one_ne_zero
  have h1 : Tendsto (fun x : ℝ => Real.log x ^ K / (1 * x + 0)) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨h0, ?_⟩
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    have := Real.log_pos hx
    simp only [Set.mem_Ioi]; positivity
  have h2 := h1.inv_tendsto_nhdsGT_zero
  have h3 : Tendsto (fun x : ℝ => x / Real.log x ^ K) atTop atTop := by
    refine h2.congr (fun x => ?_)
    simp [inv_div]
  exact h3.comp tendsto_natCast_atTop_atTop

open Filter Asymptotics in
theorem infinite_runs (HL : PrimeTuplesConjecture) (h : Finset ℕ) (hne : h.Nonempty)
    (hadm : Admissible h) (hS : 0 < singSeries h) (L : ℕ) :
    Set.Infinite {q : ℕ | (∀ d ∈ h, (q + d).Prime) ∧ ∀ e ≤ L, e ∉ h → ¬ (q + e).Prime} := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨B, hB⟩ := hfin.bddAbove
  set K := h.card
  set g : ℕ → ℝ := fun x => (x : ℝ) / Real.log x ^ K with hgdef
  have hg_top : Tendsto g atTop atTop := g_top K
  have hsmall : ∀ e, e ∉ h → (fun x => (count (insert e h) x : ℝ)) =o[atTop] g := by
    intro e he
    by_cases hA : Admissible (insert e h)
    · have hE := HL (insert e h) (Finset.insert_nonempty _ _) hA
      rw [Finset.card_insert_of_notMem he] at hE
      refine hE.isBigO.trans_isLittleO ?_
      have h1 : (fun x : ℕ => singSeries (insert e h) / Real.log x) =o[atTop]
          (fun _ => (1:ℝ)) := by
        rw [isLittleO_one_iff]
        exact tendsto_const_nhds.div_atTop
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      have h2 := (isBigO_refl g atTop).mul_isLittleO h1
      simp only [mul_one] at h2
      refine h2.congr' (Eventually.of_forall fun x => ?_) (EventuallyEq.refl _ _)
      simp only [hgdef]
      rcases eq_or_ne (Real.log x) 0 with h0 | h0
      · simp [h0]
      · field_simp
        ring
    · unfold Admissible at hA
      push Not at hA
      obtain ⟨p, hp, hr⟩ := hA
      have hbd : ∀ x, count (insert e h) x ≤ p + 1 := by
        intro x
        unfold count
        calc _ ≤ (Finset.range (p + 1)).card := Finset.card_le_card (fun n hn => by
                simp only [Finset.mem_filter] at hn
                obtain ⟨d, hd, hdv⟩ := hr n
                have := (Nat.prime_dvd_prime_iff_eq hp (hn.2 d hd)).1 hdv
                simp only [Finset.mem_range]; omega)
          _ = p + 1 := Finset.card_range _
      have hc : (fun _ : ℕ => ((p + 1 : ℕ) : ℝ)) =o[atTop] g :=
        isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp hg_top))
      refine IsBigO.trans_isLittleO ?_ hc
      exact isBigO_of_le _ (fun x => by
        simp only [Real.norm_eq_abs, Nat.abs_cast]; exact_mod_cast hbd x)
  set E := (Finset.range (L + 1)).filter (· ∉ h)
  have hcount : ∀ x, count h x ≤ (B + 1) + ∑ e ∈ E, count (insert e h) x := by
    intro x
    unfold count
    calc _ ≤ (Finset.range (B + 1) ∪ E.biUnion (fun e => (Finset.range (x + 1)).filter
            (fun n => ∀ d ∈ insert e h, (n + d).Prime))).card := by
          apply Finset.card_le_card
          intro n hn
          simp only [Finset.mem_filter, Finset.mem_range] at hn
          by_cases hG : n ∈ {q : ℕ | (∀ d ∈ h, (q + d).Prime) ∧ ∀ e ≤ L, e ∉ h → ¬ (q + e).Prime}
          · exact Finset.mem_union_left _ (Finset.mem_range.2 (Nat.lt_succ_of_le (hB hG)))
          · simp only [Set.mem_ofPred_eq, not_and, not_forall, not_not] at hG
            obtain ⟨e, heL, heh, hep⟩ := hG hn.2
            apply Finset.mem_union_right
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, E,
              Finset.mem_insert, forall_eq_or_imp]
            exact ⟨e, ⟨by omega, heh⟩, by omega, hep, hn.2⟩
      _ ≤ _ := by
          refine (Finset.card_union_le _ _).trans ?_
          rw [Finset.card_range]
          exact Nat.add_le_add_left Finset.card_biUnion_le _
  have hu : (fun x => (count h x : ℝ)) =o[atTop] g := by
    have h1 : (fun x => ((B + 1 : ℕ) : ℝ) + ∑ e ∈ E, (count (insert e h) x : ℝ)) =o[atTop] g :=
      (isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp hg_top))).add
        (IsLittleO.fun_sum fun e he => hsmall e (Finset.mem_filter.1 he).2)
    refine IsBigO.trans_isLittleO ?_ h1
    refine isBigO_of_le _ (fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)]
    exact_mod_cast hcount x
  have hE := HL h hne hadm
  have h2 := hE.symm.isBigO.trans_isLittleO hu
  have h3 : (fun x : ℕ => singSeries h * g x) =o[atTop] g := by
    refine h2.congr' (Eventually.of_forall fun x => ?_) (EventuallyEq.refl _ _)
    simp only [hgdef]; ring
  rw [isLittleO_const_mul_left_iff hS.ne'] at h3
  have h4 := h3.bound (show (0:ℝ) < 1 / 2 by norm_num)
  obtain ⟨x, hx1, hx2⟩ := (h4.and (hg_top.eventually_gt_atTop 0)).exists
  rw [Real.norm_eq_abs, abs_of_pos hx2] at hx1
  linarith

theorem main_aux :
    PrimeTuplesConjecture →
      ∀ k : ℕ, 2 ≤ k → ∀ j : ℕ, 1 ≤ j → j ≤ k - 1 →
        Set.Infinite {n : ℕ | k < n ∧ T n (n - k) = j} := by
  intro HL k hk j hj1 hjk
  set P := (k + 1).factorial with hPdef
  have hP : 0 < P := Nat.factorial_pos _
  set f : ℕ → ℕ := fun t => P * t ^ j with hfdef
  have hf : StrictMono f := fun a b hab =>
    Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hab (by omega)) hP
  have hf0 : f 0 = 0 := by simp [hfdef]; omega
  set h := (Finset.range (k + 1)).image f with hhdef
  have hne : h.Nonempty := ⟨f 0, Finset.mem_image_of_mem f (by simp)⟩
  have hadm : Admissible h := by
    intro p hp
    by_cases hpk : p ≤ k + 1
    · refine ⟨1, fun d hd hdiv => ?_⟩
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hd
      have h1 : p ∣ P * t ^ j := dvd_mul_of_dvd_left (Nat.dvd_factorial hp.pos hpk) _
      have h2 : p ∣ 1 := (Nat.dvd_add_left h1).1 hdiv
      exact hp.one_lt.ne' (Nat.dvd_one.1 h2)
    · push Not at hpk
      have hcard : (h.image (fun d => (p - d % p) % p)).card < (Finset.range p).card := by
        rw [Finset.card_range]
        calc _ ≤ h.card := Finset.card_image_le
          _ ≤ (Finset.range (k + 1)).card := Finset.card_image_le
          _ = k + 1 := Finset.card_range _
          _ < p := hpk
      obtain ⟨r, hr, hrn⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      refine ⟨r, fun d hd hdiv => hrn (Finset.mem_image.2 ⟨d, hd, ?_⟩)⟩
      have ha := Nat.mod_lt d hp.pos
      have hr' := Finset.mem_range.1 hr
      have hdv : p ∣ r + d % p := by
        have := Nat.mod_add_div d p
        rw [← this, ← add_assoc] at hdiv
        exact (Nat.dvd_add_left (dvd_mul_right p _)).1 hdiv
      obtain ⟨c, hc⟩ := hdv
      have hc2 : c < 2 := by
        by_contra hcon
        push Not at hcon
        nlinarith
      interval_cases c
      · have e1 : r = 0 := by omega
        have e2 : d % p = 0 := by omega
        simp [e1, e2]
      · rw [Nat.mod_eq_of_lt (by omega)]
        omega
  have hS := singSeries_pos h hadm
  have hG := infinite_runs HL h hne hadm hS (f k)
  have hmemh : ∀ d, d ∈ h ↔ ∃ t ≤ k, f t = d := by
    intro d
    simp only [hhdef, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨t, ht, e⟩; exact ⟨t, by omega, e⟩
    · rintro ⟨t, ht, e⟩; exact ⟨t, by omega, e⟩
  have hcons : ∀ q ∈ {q : ℕ | (∀ d ∈ h, (q + d).Prime) ∧ ∀ e ≤ f k, e ∉ h → ¬ (q + e).Prime},
      ∀ t ≤ k, Nat.nth Nat.Prime (Nat.count Nat.Prime q + t) = q + f t := by
    intro q hq
    apply consec q k f hf
    · intro t ht; exact hq.1 _ ((hmemh _).2 ⟨t, ht, rfl⟩)
    · intro e he hne'
      apply hq.2 e he
      rw [hmemh]
      rintro ⟨t, ht, rfl⟩
      exact hne' t ht rfl
  have hqprime : ∀ q ∈ {q : ℕ | (∀ d ∈ h, (q + d).Prime) ∧ ∀ e ≤ f k, e ∉ h → ¬ (q + e).Prime},
      q.Prime := by
    intro q hq
    have := hq.1 (f 0) ((hmemh _).2 ⟨0, by omega, rfl⟩)
    rwa [hf0, add_zero] at this
  refine Set.Infinite.mono ?_ (hG.image (f := fun q => Nat.count Nat.Prime q + k + 1) ?_)
  · rintro n ⟨q, hq, rfl⟩
    show k < Nat.count Nat.Prime q + k + 1 ∧
      T (Nat.count Nat.Prime q + k + 1) (Nat.count Nat.Prime q + k + 1 - k) = j
    refine ⟨by omega, ?_⟩
    rw [show Nat.count Nat.Prime q + k + 1 - k = Nat.count Nat.Prime q + 1 by omega,
      show Nat.count Nat.Prime q + k + 1 = (Nat.count Nat.Prime q + 1) + k by omega]
    apply T_eq _ k j q P hP (by omega)
    intro t ht
    unfold prime
    rw [show Nat.count Nat.Prime q + 1 + t - 1 = Nat.count Nat.Prime q + t by omega]
    exact hcons q hq t ht
  · intro a ha b hb hab
    simp only at hab
    have hab' : Nat.count Nat.Prime a = Nat.count Nat.Prime b := by omega
    rcases lt_trichotomy a b with hlt | heq | hgt
    · have := Nat.count_strict_mono (hqprime a ha) hlt; omega
    · exact heq
    · have := Nat.count_strict_mono (hqprime b hb) hgt; omega

end OMA.A335435Aux

open OMA.S_oeis_a335435 in
theorem OMA.solution : type_of% @OMA.S_oeis_a335435.main :=
  OMA.A335435Aux.main_aux

-- The statement statements/oeis-a335435.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
