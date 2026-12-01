import OMAStatements.S_opg_criterion_for_boundedness_of_power_series

/-!
# A finite coefficient criterion for bounded real power series
Original proof: @TaifengYi
Shorter proof: @AlfredMelson
Source: https://www.openproblemgarden.org/op/criterion_for_boundedness_of_power_series
-/

open Filter Set Topology Polynomial MeasureTheory
open OMA.S_opg_criterion_for_boundedness_of_power_series

namespace RudingerProof
noncomputable section

variable {a : ℕ → ℝ}

abbrev Series (a : ℕ → ℝ) (x : ℝ) := ∑' k, a k * x^k
abbrev Entire (a : ℕ → ℝ) := ∀ x : ℝ, Summable (fun k => a k * x^k)

theorem eval_section (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    (sectionPoly a n).eval x = ∑ k ∈ Finset.range (n+1), a k * x^k := by
  simp [sectionPoly, Polynomial.eval_finsetSum, Polynomial.eval_monomial]

theorem moment_integral (a : ℕ → ℝ) (n : ℕ) :
    moment a n = (∫ x in -(radius a n)..(radius a n), ((sectionPoly a n).eval x)^(2*n)) /
      (2*radius a n) := by
  let p := sectionPoly a n ^ (2*n)
  have h (r : ℝ) : (∫ x in -r..r, p.eval x) =
      p.sum fun k c => c * ((r^(k+1)-(-r)^(k+1))/((k : ℝ)+1)) := by
    simp only [Polynomial.eval_eq_sum, Polynomial.sum]
    rw [intervalIntegral.integral_finsetSum (f := fun i x => p.coeff i * x^i)
      (fun i _ => (show Continuous (fun x : ℝ => p.coeff i * x^i) by fun_prop).intervalIntegrable ..)]
    simp only [intervalIntegral.integral_const_mul, integral_pow]
  dsimp only [moment]
  simpa only [p, Polynomial.eval_pow] using
    congrArg (fun v : ℝ => v / (2*radius a n)) (h (radius a n)).symm

theorem scale_pos {n : ℕ} (hn : 0 < n) : 0 < scale a n :=
  lt_of_lt_of_le (by positivity : 0 < 1/(n:ℝ)) (le_max_left ..)

theorem radius_pos {n : ℕ} (hn : 0 < n) : 0 < radius a n := inv_pos.mpr (scale_pos hn)

theorem radius_le {n : ℕ} (hn : 0 < n) : radius a n ≤ n := by
  unfold radius
  rw [inv_le_comm₀ (scale_pos hn) (by exact_mod_cast hn)]
  simpa [one_div, scale] using (le_max_left ((n:ℝ)⁻¹) (2*|a n|^(1/(n:ℝ))))

theorem scale_zero (ha : Entire a) : Tendsto (scale a) atTop (𝓝 0) := by
  have hroot : Tendsto (fun n : ℕ => |a n| ^ (1/(n:ℝ))) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro u hu
      exact Eventually.of_forall fun n => hu.trans_le (Real.rpow_nonneg (abs_nonneg _) _)
    · intro u hu
      have ht := ((ha u⁻¹).abs.tendsto_atTop_zero).eventually_lt_const (by norm_num : (0:ℝ) < 1)
      filter_upwards [ht, eventually_gt_atTop 0] with n h hn
      rw [one_div, Real.rpow_inv_lt_iff_of_pos (abs_nonneg _) hu.le (by exact_mod_cast hn),
        Real.rpow_natCast]
      have hh : |a n| * (u^n)⁻¹ < 1 := by
        simpa only [abs_mul, abs_pow, abs_inv, abs_of_pos hu, inv_pow] using h
      rwa [← div_eq_mul_inv, div_lt_one (pow_pos hu n)] at hh
  unfold scale
  simpa using
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).max (tendsto_const_nhds.mul hroot :
      Tendsto (fun n : ℕ => (2:ℝ)*|a n|^(1/(n:ℝ))) atTop (𝓝 (2*0)))

theorem radius_top (ha : Entire a) : Tendsto (radius a) atTop atTop := by
  apply Tendsto.inv_tendsto_nhdsGT_zero (f := scale a)
  exact tendsto_nhdsWithin_iff.mpr ⟨scale_zero ha,
    (eventually_gt_atTop 0).mono fun _ hn => scale_pos hn⟩

theorem tail_records (ha : Entire a) (N : ℕ) :
    ∃ n > N, ∀ k ≥ n, scale a k ≤ scale a n := by
  have hp : 0 < scale a (N+1) := scale_pos (by omega)
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((scale_zero ha).eventually_lt_const hp)
  let s := Finset.Icc (N+1) (max (N+1) K)
  have hs : N+1 ∈ s := Finset.mem_Icc.mpr ⟨le_rfl, le_max_left ..⟩
  obtain ⟨n, hn, hm⟩ := s.exists_max_image (scale a) ⟨_,hs⟩
  have hn' := Finset.mem_Icc.mp hn
  refine ⟨n, by omega, fun k hk => ?_⟩
  by_cases h : k ≤ max (N+1) K
  · exact hm k (Finset.mem_Icc.mpr ⟨by omega, h⟩)
  · exact (hK k (by omega)).le.trans (hm _ hs)

theorem section_error (ha : Entire a) {n : ℕ} (hn : 0 < n)
    (hr : ∀ k ≥ n, scale a k ≤ scale a n) {x : ℝ} (hx : |x| ≤ radius a n) :
    |Series a x - (sectionPoly a n).eval x| ≤ (1/2:ℝ)^n := by
  have H (k : ℕ) (hk : n ≤ k) : |a k*x^k| ≤ (1/2:ℝ)^k := by
    have hs : 2 * |a k|^(1/(k:ℝ)) ≤ scale a n := (le_max_right ..).trans (hr k hk)
    have hd : 0 ≤ scale a n / 2 := by have := scale_pos (a := a) hn; positivity
    have hh := (Real.rpow_inv_le_iff_of_pos (abs_nonneg (a k)) hd
      (show 0 < (k : ℝ) by exact_mod_cast (show 0 < k by omega))).mp
      (show |a k|^((k:ℝ)⁻¹) ≤ scale a n/2 by rw [← one_div]; linarith)
    rw [Real.rpow_natCast] at hh
    have hx' : scale a n / 2 * |x| ≤ 1/2 := by
      have hprod : |x| * scale a n ≤ 1 := by
        exact (le_div_iff₀ (scale_pos hn)).mp (by simpa [radius, one_div] using hx)
      linarith [mul_comm (scale a n) |x|]
    rw [abs_mul, abs_pow]
    exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans
      (by simpa [mul_pow] using pow_le_pow_left₀ (mul_nonneg hd (abs_nonneg x)) hx' k)
  have splitting := (ha x).sum_add_tsum_nat_add (n+1)
  rw [eval_section, show Series a x - (∑ k ∈ Finset.range (n+1), a k*x^k) =
    ∑' j, a (j+(n+1))*x^(j+(n+1)) by dsimp [Series]; linarith]
  have hg := (summable_nat_add_iff (n+1)).2 summable_geometric_two
  have hc : Summable (fun j : ℕ => ‖a (j+(n+1))*x^(j+(n+1))‖) :=
    hg.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => by
      simpa only [Real.norm_eq_abs] using H (j+(n+1)) (by omega))
  calc
    _ ≤ ∑' j, ‖a (j+(n+1))*x^(j+(n+1))‖ := norm_tsum_le_tsum_norm hc
    _ ≤ ∑' j : ℕ, (1/2:ℝ)^(j+(n+1)) :=
      hc.tsum_le_tsum (fun j => by simpa only [Real.norm_eq_abs] using H (j+(n+1)) (by omega)) hg
    _ = _ := by simp only [pow_add, tsum_mul_right, tsum_geometric_two, pow_succ]; ring

theorem moment_upper {n : ℕ} (hn : 0 < n) {U : ℝ}
    (hp : ∀ x ∈ Icc (-(radius a n)) (radius a n), |(sectionPoly a n).eval x| ≤ U) :
    moment a n ≤ U^(2*n) := by
  have hr := radius_pos (a := a) hn
  rw [moment_integral, div_le_iff₀ (by positivity)]
  have h := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -radius a n ≤ radius a n)
    (((sectionPoly a n).continuous.pow (2*n)).intervalIntegrable ..)
    (continuous_const.intervalIntegrable ..)
    (fun x hx => ((even_two_mul n).pow_abs ((sectionPoly a n).eval x)).symm.trans_le
      (pow_le_pow_left₀ (abs_nonneg _) (hp x hx) (2*n)))
  exact h.trans_eq (by simp; ring)

theorem frequent_upper (ha : Entire a) {S U : ℝ} (hb : ∀ x, |Series a x| ≤ S)
    (hu : S < U) (N : ℕ) : ∃ n > N, moment a n ≤ U^(2*n) := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)).eventually_lt_const
      (sub_pos.mpr hu))
  obtain ⟨n, hn, hr⟩ := tail_records ha (max N K)
  refine ⟨n, by omega, moment_upper (by omega) fun x hx => ?_⟩
  have he := section_error ha (by omega : 0 < n) hr (abs_le.mpr hx)
  have ht := abs_sub_abs_le_abs_sub ((sectionPoly a n).eval x) (Series a x)
  rw [abs_sub_comm] at he
  linarith [hb x, hK n (by omega)]

/-- If the sum exceeds t at x, then all sufficiently long Taylor sections
exceed t throughout one fixed interval of positive length. -/
theorem local_interval (ha : Entire a) {x t : ℝ} (ht : t < |Series a x|) :
    ∃ l u : ℝ, l < u ∧ ∀ᶠ n : ℕ in atTop,
      ∀ y ∈ Icc l u, t ≤ |(sectionPoly a n).eval y| := by
  let R := |x|+2
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let s := Icc (-R) R
  have hu : Summable (fun k => |a k| * R^k) := by
    simpa only [abs_mul,abs_pow,abs_of_nonneg hR] using (ha R).abs
  have hdom (k : ℕ) (y : ℝ) (hy : y ∈ s) : ‖a k*y^k‖ ≤ |a k| * R^k := by
    simp only [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) (abs_le.mpr hy) k) (abs_nonneg _)
  have hcont : ContinuousOn (Series a) s :=
    continuousOn_tsum (fun k => by fun_prop) hu hdom
  have hmem : s ∈ 𝓝 x := Icc_mem_nhds
    (by dsimp [R]; linarith [neg_abs_le x]) (by dsimp [R]; linarith [le_abs_self x])
  let e := (|Series a x|-t)/3
  have he : 0 < e := by dsimp [e]; linarith
  have near : {y | t+e < |Series a y|} ∈ 𝓝 x :=
    (hcont.continuousAt hmem).abs (Ioi_mem_nhds (by dsimp [e]; linarith : t+e < |Series a x|))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem near hmem)
  refine ⟨x-δ/2,x+δ/2,by linarith,?_⟩
  have hc := Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_tsum_nat hu hdom) e he
  obtain ⟨K,hK⟩ := eventually_atTop.mp hc
  filter_upwards [eventually_ge_atTop K] with n hn y hy
  have hm : y ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1,hy.2]
  obtain ⟨hy', hys⟩ := hball hm
  have hh := hK (n+1) (by omega) y hys
  rw [Real.dist_eq, ← eval_section] at hh
  have hd := abs_sub_abs_le_abs_sub (Series a y) ((sectionPoly a n).eval y)
  change t+e < |Series a y| at hy'
  linarith

theorem moment_lower {n : ℕ} (hn : 0 < n) {l u t : ℝ}
    (ht : 0 ≤ t) (hl : -radius a n ≤ l) (hu : u ≤ radius a n) (hlu : l ≤ u)
    (hcut : ∀ x ∈ Icc l u, t ≤ |(sectionPoly a n).eval x|) :
    (u-l)*t^(2*n) ≤ moment a n * (2*radius a n) := by
  let p := sectionPoly a n
  have hc : Continuous (fun x => (p.eval x)^(2*n)) := p.continuous.pow _
  have h₁ := intervalIntegral.integral_mono_on (μ := volume) hlu (continuous_const.intervalIntegrable ..)
    (hc.intervalIntegrable ..) (fun x hx =>
      (pow_le_pow_left₀ ht (hcut x hx) (2*n)).trans_eq ((even_two_mul n).pow_abs _))
  have h₂ := intervalIntegral.integral_mono_interval hl hlu hu
    (Filter.Eventually.of_forall fun x => (even_two_mul n).pow_nonneg (p.eval x))
    (hc.intervalIntegrable (μ := volume) ..)
  rw [moment_integral, div_mul_cancel₀ _ (ne_of_gt (by have := radius_pos (a := a) hn; positivity))]
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using h₁.trans h₂

/-- Each threshold occurring arbitrarily far along the coefficient test is
an upper bound for the sum on the entire real line. -/
theorem bound_of_frequent (ha : Entire a) {B : ℝ} (hB : 0 ≤ B)
    (hfreq : ∀ N : ℕ, ∃ n > N, moment a n ≤ B^(2*n)) (x : ℝ) :
    |Series a x| ≤ B := by
  by_contra! hab
  obtain ⟨t,hBt,htx⟩ := exists_between hab
  have ht := hB.trans_lt hBt
  obtain ⟨l,u,hlu,hI⟩ := local_interval ha htx
  let q := (B/t)^2
  have hq : 0 ≤ q := sq_nonneg _
  have hq' : q < 1 := by
    have h : B/t < 1 := (div_lt_one ht).mpr hBt
    dsimp [q]
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 1+B/t by positivity)]
  have decay := (tendsto_self_mul_const_pow_of_lt_one hq hq').eventually_lt_const
    (show 0 < (u-l)/2 by linarith)
  have big := (radius_top ha).eventually_ge_atTop (max (-l) u)
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hI.and (big.and decay))
  obtain ⟨n,hn,hm⟩ := hfreq K
  obtain ⟨hcut,hR,hsmall⟩ := hK n hn.le
  have hL := moment_lower (a := a) (n := n) (by omega) ht.le
    (by linarith [(le_max_left (-l) u).trans hR]) ((le_max_right (-l) u).trans hR) hlu.le hcut
  have hr := radius_pos (a := a) (show 0 < n by omega)
  have hup := hL.trans ((mul_le_mul_of_nonneg_right hm (by positivity)).trans
    (mul_le_mul_of_nonneg_left (show 2*radius a n ≤ 2*n by linarith [radius_le (a := a) (show 0 < n by omega)]) (by positivity)))
  have hs : (u-l) ≤ (2*(n:ℝ)) * (B^(2*n)/t^(2*n)) := by
    rw [← mul_div_assoc, le_div_iff₀ (pow_pos ht _)]
    linarith only [hup, mul_comm (B^(2*n)) (2*(n:ℝ))]
  rw [← div_pow, pow_mul] at hs
  change (n:ℝ)*q^n < (u-l)/2 at hsmall
  change u-l ≤ 2*(n:ℝ)*q^n at hs
  linarith


end
end RudingerProof

theorem OMA.solution : type_of% @OMA.S_opg_criterion_for_boundedness_of_power_series.main := by
  intro a ha
  constructor
  · rintro ⟨S,hS⟩
    obtain ⟨B,hB⟩ := exists_nat_gt (max S 0)
    have hpos : 0 < (B:ℝ) := (le_max_right S 0).trans_lt hB
    exact ⟨B, by exact_mod_cast hpos, RudingerProof.frequent_upper ha hS
      ((le_max_left S 0).trans_lt hB)⟩
  · rintro ⟨B,_,hB⟩
    exact ⟨B, RudingerProof.bound_of_frequent ha (Nat.cast_nonneg B) hB⟩
