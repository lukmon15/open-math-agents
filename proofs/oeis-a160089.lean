import OMAStatements.S_oeis_a160089

/-!
# Exponential growth of the largest Euler-product coefficient

Sudler's sine-product analysis and Goswami–Pantangi, Theorem 4.6, give
the growth rate. Here damped log-sine Fourier averages control arbitrary
maximizing phases. The surviving modes at a finite-order phase give a
rescaled log-sine integral. Rational Taylor bounds certify the interval
containing its exponential maximum. Parseval gives the comparison with
the registered sine-product integral.
-/

namespace EulerProductGrowth

open Polynomial
open OMA.S_oeis_a160089
open scoped BigOperators

noncomputable def eulerPolynomial (n : ℕ) : ℤ[X] :=
  ∏ j ∈ Finset.range n, (1 - X^(j+1))

theorem eulerPolynomial_succ (n : ℕ) :
    eulerPolynomial (n+1) = eulerPolynomial n * (1 - X^(n+1)) := by
  simp only [eulerPolynomial, Finset.prod_range_succ]

private theorem coeffs_succ (n : ℕ) : coeffs (n+1) = step (n+1) (coeffs n) := by
  unfold OMA.S_oeis_a160089.coeffs
  rw [List.range_succ, List.foldl_append]
  rfl

private theorem step_length (i : ℕ) (l : List ℤ) : (step i l).length = l.length + i := by
  simp [step]

private theorem step_getD (i : ℕ) (l : List ℤ) (k : ℕ) :
    (step i l).getD k 0 = l.getD k 0 - (if i ≤ k then l.getD (k-i) 0 else 0) := by
  by_cases hk : k < l.length + i
  · have hlt : k < (step i l).length := by rw [step_length]; exact hk
    rw [List.getD_eq_getElem _ _ hlt]
    unfold step
    simp
  · have hlen : l.length + i ≤ k := Nat.le_of_not_gt hk
    have hki : i ≤ k := by omega
    rw [List.getD_eq_default _ _ (by rw [step_length]; exact hlen),
      if_pos hki, List.getD_eq_default l 0 (by omega : l.length ≤ k),
      List.getD_eq_default l 0 (by omega : l.length ≤ k-i), sub_self]

theorem registered_coeff_eq (n k : ℕ) :
    (coeffs n).getD k 0 = (eulerPolynomial n).coeff k := by
  induction n generalizing k with
  | zero =>
    simp only [OMA.S_oeis_a160089.coeffs, List.range_zero, List.foldl_nil, eulerPolynomial,
      Finset.range_zero,
      Finset.prod_empty]
    cases k <;> simp [Polynomial.coeff_one]
  | succ n ih =>
    rw [coeffs_succ, step_getD, eulerPolynomial_succ, mul_sub, mul_one, coeff_sub,
      coeff_mul_X_pow', ih, ih]

theorem coeffs_length_positive (n : ℕ) : 0 < (coeffs n).length := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [coeffs_succ, step_length]
    omega

theorem coeffs_length_le_square (n : ℕ) : (coeffs n).length ≤ (n+1)^2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [coeffs_succ, step_length]
    nlinarith

theorem eulerPolynomial_coeff_zero (n : ℕ) : (eulerPolynomial n).coeff 0 = 1 := by
  induction n with
  | zero => simp [eulerPolynomial]
  | succ n ih => simp [eulerPolynomial_succ, mul_sub, ih]


end EulerProductGrowth

namespace EulerProductGrowth

theorem norm_sub_circle_exp_sq (t : ℝ) :
    ‖(1 : ℂ) - Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
      4 * Real.sin t ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.exp_mul_I]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero, sub_zero]
  linear_combination Real.sin_sq_add_cos_sq (2*t) - 2 * Real.cos_two_mul_eq_one_sub t


theorem norm_euler_product_sq (n : ℕ) (x : ℝ) :
    ‖∏ j ∈ Finset.Icc 1 n,
      ((1 : ℂ) - Complex.exp (((2 * (Real.pi * j * x) : ℝ) : ℂ) * Complex.I))‖ ^ 2 =
      ∏ j ∈ Finset.Icc 1 n, 4 * Real.sin (Real.pi * j * x) ^ 2 := by
  rw [Complex.norm_prod, ← Finset.prod_pow]
  exact Finset.prod_congr rfl (fun j _ => norm_sub_circle_exp_sq (Real.pi * j * x))


end EulerProductGrowth

namespace EulerProductGrowth

open Polynomial
open OMA.S_oeis_a160089
open scoped BigOperators Interval

noncomputable def complexEulerPolynomial (n : ℕ) : ℂ[X] :=
  (eulerPolynomial n).map (Int.castRingHom ℂ)

theorem complexEulerPolynomial_eval (n : ℕ) (z : ℂ) :
    (complexEulerPolynomial n).eval z = ∏ j ∈ Finset.Icc 1 n, (1 - z^j) := by
  have hs : Finset.Icc 1 n = Finset.Ico 1 (n+1) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hs, Finset.prod_Ico_eq_prod_range]
  simp [complexEulerPolynomial, eulerPolynomial, Polynomial.map_prod, Polynomial.eval_prod,
    Nat.add_comm]

private theorem circleMap_pow (x : ℝ) (j : ℕ) :
    circleMap 0 1 (2 * Real.pi * x) ^ j =
      Complex.exp (((2 * (Real.pi * j * x) : ℝ) : ℂ) * Complex.I) := by
  rw [circleMap]
  simp only [Complex.ofReal_one, one_mul, zero_add, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem eulerCircleAverage_eq_b (n : ℕ) :
    Real.circleAverage (fun z => ‖(complexEulerPolynomial n).eval z‖ ^ 2) 0 1 = b n := by
  let F (θ : ℝ) : ℝ := ‖(complexEulerPolynomial n).eval (circleMap 0 1 θ)‖ ^ 2
  have hscale := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := (1 : ℝ))
    F Real.two_pi_pos.ne'
  change (2 * Real.pi)⁻¹ • (∫ θ in 0..2 * Real.pi, F θ) = _
  rw [← (by simpa only [mul_zero, mul_one] using hscale :
    (∫ x in (0 : ℝ)..1, F ((2 * Real.pi) * x)) =
      (2 * Real.pi)⁻¹ • ∫ θ in 0..2 * Real.pi, F θ)]
  unfold b
  apply intervalIntegral.integral_congr
  intro x _
  simp only [F, complexEulerPolynomial_eval, circleMap_pow]
  exact norm_euler_product_sq n x

theorem complexEulerPolynomial_coeff (n k : ℕ) :
    (complexEulerPolynomial n).coeff k = ((coeffs n).getD k 0 : ℂ) := by
  rw [complexEulerPolynomial, coeff_map, ← registered_coeff_eq]
  rfl

theorem complexEulerPolynomial_support_subset (n : ℕ) :
    (complexEulerPolynomial n).support ⊆ Finset.range (coeffs n).length := by
  intro k hk
  apply Finset.mem_range.mpr
  by_contra! h
  have hz : (complexEulerPolynomial n).coeff k = 0 := by
    rw [complexEulerPolynomial_coeff, List.getD_eq_default _ _ h]
    norm_num
  exact (Polynomial.mem_support_iff.mp hk) hz

theorem b_eq_coeff_square_sum (n : ℕ) :
    b n = ∑ k ∈ Finset.range (coeffs n).length, ((coeffs n).getD k 0 : ℝ)^2 := by
  let p := complexEulerPolynomial n
  calc
    b n = ∑ k ∈ p.support, ‖p.coeff k‖^2 := by
      rw [Polynomial.sum_sq_norm_coeff_eq_circleAverage, eulerCircleAverage_eq_b]
    _ = ∑ k ∈ Finset.range (OMA.S_oeis_a160089.coeffs n).length, ‖p.coeff k‖^2 := by
      apply Finset.sum_subset (complexEulerPolynomial_support_subset n)
      intro k _ hk
      have hz : p.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
      simp [hz]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      dsimp only [p]
      rw [complexEulerPolynomial_coeff, Complex.norm_intCast, sq_abs]


end EulerProductGrowth

namespace EulerProductGrowth

open Filter Asymptotics
open scoped Topology

private theorem sqrt_rpow_of_sq {x : ℝ} (hx : 0 ≤ x) (r : ℝ) :
    Real.sqrt ((x^2)^r) = x^r := by
  rw [← Real.rpow_natCast_mul hx 2 r, mul_comm ((2 : ℕ) : ℝ),
    Real.rpow_mul_natCast hx, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hx _)]

theorem tendsto_degree_root :
    Tendsto (fun n : ℕ => ((n : ℝ)+1) ^ ((1:ℝ) / n)) atTop (𝓝 1) := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hSource := Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
  have hLog : Tendsto (fun n : ℕ => Real.log ((n : ℝ)+1) * ((1:ℝ) / n)) atTop (𝓝 0) := by
    simpa [Function.comp_def, div_eq_mul_inv, ← sub_eq_add_neg] using hSource.comp hcast
  have h := (Real.continuous_exp.continuousAt : ContinuousAt Real.exp 0).tendsto.comp hLog
  simp only [Real.exp_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  exact (Real.rpow_def_of_pos (by positivity : 0 < (n : ℝ)+1) _).symm

theorem roots_isEquivalent_of_square_bounds {A B : ℕ → ℝ}
    (hA : ∀ n, 0 < A n) (hlower : ∀ n, (A n)^2 ≤ B n)
    (hupper : ∀ n, B n ≤ ((n : ℝ)+1)^2 * (A n)^2) :
    IsEquivalent atTop (fun n : ℕ => (A n)^((1:ℝ) / n))
      (fun n : ℕ => Real.sqrt ((B n)^((1:ℝ) / n))) := by
  let X (n : ℕ) := (A n)^((1:ℝ) / n)
  let Y (n : ℕ) := Real.sqrt ((B n)^((1:ℝ) / n))
  let R (n : ℕ) := ((n : ℝ)+1)^((1:ℝ) / n)
  have hB (n : ℕ) : 0 < B n := (sq_pos_of_pos (hA n)).trans_le (hlower n)
  have hY (n : ℕ) : 0 < Y n := Real.sqrt_pos.2 (Real.rpow_pos_of_pos (hB n) _)
  have hR (n : ℕ) : 0 < R n := Real.rpow_pos_of_pos (by positivity) _
  have hXY (n : ℕ) : X n ≤ Y n := by
    have h := Real.sqrt_le_sqrt (Real.rpow_le_rpow (sq_nonneg (A n)) (hlower n)
      (show 0 ≤ (1 : ℝ)/(n : ℝ) by positivity))
    rwa [sqrt_rpow_of_sq (hA n).le] at h
  have hYX (n : ℕ) : Y n ≤ R n * X n := by
    have h := Real.sqrt_le_sqrt (Real.rpow_le_rpow (hB n).le (hupper n)
      (show 0 ≤ (1 : ℝ)/(n : ℝ) by positivity))
    have hp : 0 ≤ (n : ℝ)+1 := by positivity
    rw [← mul_pow, sqrt_rpow_of_sq (mul_nonneg hp (hA n).le), Real.mul_rpow hp (hA n).le] at h
    exact h
  change IsEquivalent atTop X Y
  rw [isEquivalent_iff_tendsto_one (Eventually.of_forall fun n => (hY n).ne')]
  have hRinv : Tendsto (fun n => (R n)⁻¹) atTop (𝓝 1) := by
    simpa [R] using tendsto_degree_root.inv₀ one_ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hRinv tendsto_const_nhds
    (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
  · change (R n)⁻¹ ≤ X n / Y n
    apply (le_div_iff₀ (hY n)).2
    rw [inv_mul_eq_div]
    exact (div_le_iff₀ (hR n)).2 (by simpa only [mul_comm] using hYX n)
  · exact (div_le_one (hY n)).2 (hXY n)


end EulerProductGrowth

namespace EulerProductGrowth

open OMA.S_oeis_a160089
open Filter Asymptotics
open scoped BigOperators

private theorem registered_max_spec (n : ℕ) :
    (∀ k < (coeffs n).length, ((coeffs n).getD k 0).natAbs ≤ a n) ∧
    (∃ k < (coeffs n).length, ((coeffs n).getD k 0).natAbs = a n) := by
  let l := coeffs n
  have hn : l ≠ [] := List.ne_nil_of_length_pos (coeffs_length_positive n)
  have hmap : l.map Int.natAbs ≠ [] := by simpa using hn
  have ha : a n = (l.map Int.natAbs).max hmap := by
    unfold a
    change l.foldl (fun m c => max m c.natAbs) 0 = (l.map Int.natAbs).max hmap
    rw [← (List.foldl_map (l := l) (f := Int.natAbs) (g := max) (init := 0)),
      List.foldl_max_eq_max hmap, Nat.zero_max]
  constructor
  · intro k hk
    change k < l.length at hk
    have hmem : (l.getD k 0).natAbs ∈ l.map Int.natAbs := by
      rw [List.getD_eq_getElem _ _ hk]
      exact List.mem_map.mpr ⟨l[k], List.getElem_mem hk, rfl⟩
    rw [ha]
    exact List.le_max_of_mem hmem
  · have hm : a n ∈ l.map Int.natAbs := ha ▸ List.max_mem hmap
    obtain ⟨c, hc, hca⟩ := List.mem_map.mp hm
    obtain ⟨k, hk, hkc⟩ := List.mem_iff_getElem.mp hc
    exact ⟨k, hk, by rw [List.getD_eq_getElem _ _ hk, hkc, hca]⟩

theorem a_positive (n : ℕ) : 0 < a n := by
  have h := (registered_max_spec n).1 0 (coeffs_length_positive n)
  rw [registered_coeff_eq, eulerPolynomial_coeff_zero] at h
  exact h

theorem registered_coeff_natAbs_le_a (n k : ℕ) :
    ((coeffs n).getD k 0).natAbs ≤ a n := by
  by_cases hk : k < (coeffs n).length
  · exact (registered_max_spec n).1 k hk
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hk)]
    exact Nat.zero_le _

private theorem cast_int_sq_eq_natAbs_sq (c : ℤ) :
    (c : ℝ)^2 = (c.natAbs : ℝ)^2 := by
  rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]

theorem a_sq_le_b (n : ℕ) : (a n : ℝ)^2 ≤ b n := by
  obtain ⟨k, hk, hka⟩ := (registered_max_spec n).2
  rw [b_eq_coeff_square_sum]
  calc
    (a n : ℝ)^2 = ((coeffs n).getD k 0 : ℝ)^2 := by
      rw [cast_int_sq_eq_natAbs_sq, hka]
    _ ≤ _ := Finset.single_le_sum (f := fun j => ((coeffs n).getD j 0 : ℝ)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr hk)

theorem b_le_square_mul (n : ℕ) :
    b n ≤ ((n : ℝ)+1)^2 * (a n : ℝ)^2 := by
  rw [b_eq_coeff_square_sum]
  calc
    (∑ k ∈ Finset.range (coeffs n).length, ((coeffs n).getD k 0 : ℝ)^2) ≤
        ∑ _k ∈ Finset.range (coeffs n).length, (a n : ℝ)^2 := by
      apply Finset.sum_le_sum
      intro k hk
      rw [cast_int_sq_eq_natAbs_sq]
      gcongr
      exact registered_coeff_natAbs_le_a n k
    _ = ((coeffs n).length : ℝ) * (a n : ℝ)^2 := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast coeffs_length_le_square n


theorem registered_roots_isEquivalent :
    IsEquivalent atTop (fun n : ℕ => (a n : ℝ)^((1:ℝ) / n))
      (fun n : ℕ => Real.sqrt ((b n)^((1:ℝ) / n))) :=
  roots_isEquivalent_of_square_bounds (fun n => by exact_mod_cast a_positive n)
    a_sq_le_b b_le_square_mul


end EulerProductGrowth

namespace EulerProductGrowth

open Filter Polynomial Set
open OMA.S_oeis_a160089
open scoped BigOperators Interval Topology

/-- Maximum modulus of the Euler polynomial on the unit circle. -/
noncomputable def unitCircleMaximum (n : ℕ) : ℝ :=
  sSup ((fun θ : ℝ => ‖(complexEulerPolynomial n).eval (circleMap 0 1 θ)‖) ''
    Icc 0 (2 * Real.pi))

private theorem continuous_euler_eval_norm (n : ℕ) :
    Continuous (fun θ : ℝ => ‖(complexEulerPolynomial n).eval (circleMap 0 1 θ)‖) := by
  unfold circleMap
  fun_prop

theorem eval_norm_le_circleMaximum (n : ℕ) {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * Real.pi)) :
    ‖(complexEulerPolynomial n).eval (circleMap 0 1 θ)‖ ≤ unitCircleMaximum n :=
  le_csSup (isCompact_Icc.bddAbove_image (continuous_euler_eval_norm n).continuousOn)
    ⟨θ, hθ, rfl⟩

private theorem circleMaximum_nonneg (n : ℕ) : 0 ≤ unitCircleMaximum n :=
  (norm_nonneg _).trans (eval_norm_le_circleMaximum n ⟨le_rfl, Real.two_pi_pos.le⟩)

theorem a_le_circleMaximum (n : ℕ) : (a n : ℝ) ≤ unitCircleMaximum n := by
  let p := complexEulerPolynomial n
  let M := unitCircleMaximum n
  have hF : Continuous (fun θ : ℝ => ‖p.eval (circleMap 0 1 θ)‖ ^ 2) :=
    (continuous_euler_eval_norm n).pow 2
  have hb : b n ≤ M^2 := by
    rw [← eulerCircleAverage_eq_b, Real.circleAverage_def, smul_eq_mul]
    have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) Real.two_pi_pos.le
      (hF.intervalIntegrable 0 (2 * Real.pi)) intervalIntegrable_const (g := fun _ => M^2)
      (fun x hx => (sq_le_sq₀ (norm_nonneg _) (circleMaximum_nonneg n)).2
        (eval_norm_le_circleMaximum n hx))
    calc
      _ ≤ (2 * Real.pi)⁻¹ * ∫ _ in (0:ℝ)..2 * Real.pi, M^2 :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr Real.two_pi_pos.le)
      _ = _ := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]
  exact (sq_le_sq₀ (Nat.cast_nonneg _) (circleMaximum_nonneg n)).1 ((a_sq_le_b n).trans hb)

private theorem complex_coeff_norm_le_a (n k : ℕ) :
    ‖(complexEulerPolynomial n).coeff k‖ ≤ (a n : ℝ) := by
  rw [complexEulerPolynomial_coeff, Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs]
  exact_mod_cast registered_coeff_natAbs_le_a n k

private theorem norm_eval_le_length_mul (n : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(complexEulerPolynomial n).eval z‖ ≤
      ((OMA.S_oeis_a160089.coeffs n).length : ℝ) * (a n : ℝ) := by
  let p := complexEulerPolynomial n
  have hp : p.eval z = ∑ k ∈ p.support, p.coeff k * z^k := by
    have h := congrArg (fun q : ℂ[X] => q.eval z) p.as_sum_support_C_mul_X_pow
    simpa only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] using h
  rw [hp]
  calc
    ‖∑ k ∈ p.support, p.coeff k * z^k‖ ≤ ∑ k ∈ p.support, ‖p.coeff k * z^k‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _k ∈ p.support, (a n : ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      rw [Complex.norm_mul, Complex.norm_pow, hz, one_pow, mul_one]
      exact complex_coeff_norm_le_a n k
    _ = (p.support.card : ℝ) * (a n : ℝ) := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      have h := Finset.card_le_card (complexEulerPolynomial_support_subset n)
      rw [Finset.card_range] at h
      exact_mod_cast h

theorem circleMaximum_le_square_mul (n : ℕ) :
    unitCircleMaximum n ≤ ((n : ℝ)+1)^2 * (a n : ℝ) := by
  apply csSup_le
  · exact ⟨_, ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩, rfl⟩⟩
  · rintro _ ⟨x, _, rfl⟩
    refine (norm_eval_le_length_mul n (by rw [norm_circleMap_zero, abs_one])).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast coeffs_length_le_square n

theorem tendsto_coeff_roots_of_circleMaximum {L : ℝ}
    (h : Tendsto (fun n : ℕ => (unitCircleMaximum n)^((1:ℝ) / n)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (a n : ℝ)^((1:ℝ) / n)) atTop (𝓝 L) := by
  let R (n : ℕ) := (((n : ℝ)+1)^((1:ℝ) / n))^2
  have hR : Tendsto R atTop (𝓝 1) := by
    simpa only [one_pow] using tendsto_degree_root.pow 2
  have hlow := (hR.inv₀ one_ne_zero).mul h
  simp only [inv_one, one_mul] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow h
    (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
  · let r : ℝ := (1 : ℝ)/n
    have hnonneg : 0 ≤ r := by positivity
    have hn : 0 ≤ (n : ℝ)+1 := by positivity
    have hRpos : 0 < R n := by dsimp [R]; positivity
    have h' := Real.rpow_le_rpow (circleMaximum_nonneg n) (circleMaximum_le_square_mul n) hnonneg
    rw [Real.mul_rpow (sq_nonneg _) (Nat.cast_nonneg _), ← Real.rpow_natCast_mul hn,
      mul_comm ((2 : ℕ) : ℝ), Real.rpow_mul_natCast hn] at h'
    rw [inv_mul_eq_div]
    exact (div_le_iff₀ hRpos).2 (by simpa only [mul_comm] using h')
  · exact Real.rpow_le_rpow (Nat.cast_nonneg _) (a_le_circleMaximum n) (by positivity)


end EulerProductGrowth

namespace EulerProductGrowth

open Filter
open scoped BigOperators Topology

noncomputable def modeAverage (n : ℕ) (w : ℂ) : ℂ :=
  (∑ j ∈ Finset.range n, w^j) / n

theorem norm_modeAverage_le (n : ℕ) {w : ℂ} (hw : ‖w‖ = 1) (hw' : w ≠ 1) :
    ‖modeAverage n w‖ ≤ 2 / ((n : ℝ) * ‖w - 1‖) := by
  rw [modeAverage, geom_sum_eq hw', Complex.norm_div, Complex.norm_div, Complex.norm_natCast, div_div,
    mul_comm ‖w - 1‖]
  apply div_le_div_of_nonneg_right _ (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
  calc
    ‖w^n - 1‖ ≤ ‖w^n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by
      have hone : ‖(1 : ℂ)‖ = 1 := by simpa only [Nat.cast_one] using Complex.norm_natCast 1
      simp only [Complex.norm_pow, hw, one_pow, hone, one_add_one_eq_two]

theorem modeAverage_tendsto_zero_of_denominator {N : ℕ → ℕ} {w : ℕ → ℂ}
    (hw : ∀ n, ‖w n‖ = 1)
    (h : Tendsto (fun n => (N n : ℝ) * ‖w n - 1‖) atTop atTop) :
    Tendsto (fun n => modeAverage (N n) (w n)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hconst : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ (hconst.div_atTop h)
  filter_upwards [h.eventually_gt_atTop (0 : ℝ)] with n hn
  have hne : w n ≠ 1 := by
    intro he
    simp [he] at hn
  exact norm_modeAverage_le (N n) (hw n) hne

theorem modeAverage_tendsto_zero {w : ℕ → ℂ} (hw : ∀ n, ‖w n‖ = 1)
    (h : Tendsto (fun n : ℕ => (n : ℝ) * ‖w n - 1‖) atTop atTop) :
    Tendsto (fun n : ℕ => modeAverage n (w n)) atTop (𝓝 0) :=
  modeAverage_tendsto_zero_of_denominator (N := id) hw h


end EulerProductGrowth

namespace EulerProductGrowth

open Filter
open scoped Topology

noncomputable def unitPhase (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (((2 * Real.pi * t) : ℝ) : ℂ))

theorem unitPhase_norm (t : ℝ) : ‖unitPhase t‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

theorem unitPhase_add (s t : ℝ) : unitPhase (s+t) = unitPhase s * unitPhase t := by
  unfold unitPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem unitPhase_pow (t : ℝ) (k : ℕ) : unitPhase t ^ k = unitPhase ((k : ℝ) * t) := by
  unfold unitPhase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem norm_unitPhase_sub_one (t : ℝ) :
    ‖unitPhase t - 1‖ = 2 * |Real.sin (Real.pi*t)| := by
  unfold unitPhase
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg zero_le_two, show (2 * Real.pi * t) / 2 = Real.pi*t by ring]

theorem lower_norm_unitPhase_sub_one {t : ℝ} (ht : |t| ≤ 1/2) :
    4 * |t| ≤ ‖unitPhase t - 1‖ := by
  have hh : |Real.pi*t| ≤ Real.pi/2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    calc
      Real.pi * |t| ≤ Real.pi * (1/2) := mul_le_mul_of_nonneg_left ht Real.pi_pos.le
      _ = _ := by ring
  have hs := Real.mul_abs_le_abs_sin hh
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc,
    div_mul_cancel₀ _ Real.pi_ne_zero] at hs
  rw [norm_unitPhase_sub_one, show (4 : ℝ) = 2 * 2 by norm_num, mul_assoc]
  exact mul_le_mul_of_nonneg_left hs zero_le_two

theorem nonresonant_modeAverage_along {N : ℕ → ℕ} {t : ℕ → ℝ} {s : ℝ}
    (hN : Tendsto N atTop atTop) (ht : Tendsto t atTop (𝓝 s)) (hs : unitPhase s ≠ 1) :
    Tendsto (fun n => modeAverage (N n) (unitPhase (t n))) atTop (𝓝 0) := by
  apply modeAverage_tendsto_zero_of_denominator (fun n => unitPhase_norm (t n))
  have hcont : Continuous (fun u : ℝ => ‖unitPhase u - 1‖) := by
    unfold unitPhase
    fun_prop
  have hnorm := (hcont.tendsto s).comp ht
  exact ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hN).atTop_mul_pos
    (norm_pos_iff.mpr (sub_ne_zero.mpr hs)) hnorm

theorem diverging_scaled_modeAverage_along {N : ℕ → ℕ} {t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 0)) (hscaled : Tendsto (fun n => (N n : ℝ) * |t n|) atTop atTop) :
    Tendsto (fun n => modeAverage (N n) (unitPhase (t n))) atTop (𝓝 0) := by
  apply modeAverage_tendsto_zero_of_denominator (fun n => unitPhase_norm (t n))
  have habs : Tendsto (fun n => |t n|) atTop (𝓝 0) := by
    simpa only [Function.comp_def, abs_zero] using (continuous_abs.tendsto (0 : ℝ)).comp ht
  refine tendsto_atTop_mono' _ ?_ (hscaled.atTop_mul_const (by norm_num : (0 : ℝ) < 4))
  filter_upwards [(tendsto_order.1 habs).2 (1/2) (by norm_num)] with n hn
  change (N n : ℝ) * |t n| * 4 ≤ (N n : ℝ) * ‖unitPhase (t n) - 1‖
  rw [mul_assoc, mul_comm |t n| 4]
  exact mul_le_mul_of_nonneg_left (lower_norm_unitPhase_sub_one hn.le) (Nat.cast_nonneg _)

theorem nonresonant_modeAverage {t : ℕ → ℝ} {s : ℝ}
    (ht : Tendsto t atTop (𝓝 s)) (hs : unitPhase s ≠ 1) :
    Tendsto (fun n => modeAverage n (unitPhase (t n))) atTop (𝓝 0) :=
  nonresonant_modeAverage_along (N := id) tendsto_id ht hs

theorem diverging_scaled_modeAverage {t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 0)) (hscaled : Tendsto (fun n : ℕ => (n : ℝ) * |t n|) atTop atTop) :
    Tendsto (fun n => modeAverage n (unitPhase (t n))) atTop (𝓝 0) :=
  diverging_scaled_modeAverage_along (N := id) ht hscaled

theorem modes_tendsto_zero_of_nonresonance {N : ℕ → ℕ} {t : ℕ → ℝ} {s : ℝ}
    (hN : Tendsto N atTop atTop) (ht : Tendsto t atTop (𝓝 s))
    (hs : ∀ k : ℕ, unitPhase ((k + 1 : ℕ) * s) ≠ 1) (k : ℕ) :
    Tendsto (fun n => modeAverage (N n) (unitPhase (t n) ^ (k + 1))) atTop (𝓝 0) := by
  simpa only [unitPhase_pow] using nonresonant_modeAverage_along hN
    (tendsto_const_nhds.mul ht : Tendsto (fun n => ((k + 1 : ℕ) : ℝ) * t n) atTop
      (𝓝 (((k + 1 : ℕ) : ℝ) * s))) (hs k)

theorem modes_tendsto_zero_of_diverging_deviation {N : ℕ → ℕ} {t : ℕ → ℝ} {s : ℝ}
    (hN : Tendsto N atTop atTop) (ht : Tendsto t atTop (𝓝 s))
    (hscaled : Tendsto (fun n => (N n : ℝ) * |t n - s|) atTop atTop) (k : ℕ) :
    Tendsto (fun n => modeAverage (N n) (unitPhase (t n) ^ (k + 1))) atTop (𝓝 0) := by
  let c : ℝ := (k + 1 : ℕ)
  have hc : 0 < c := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hct : Tendsto (fun n => c * t n) atTop (𝓝 (c*s)) := tendsto_const_nhds.mul ht
  simp only [unitPhase_pow]
  change Tendsto (fun n => modeAverage (N n) (unitPhase (c * t n))) atTop (𝓝 0)
  by_cases hres : unitPhase (c*s) = 1
  · have heq (n : ℕ) : unitPhase (c * t n) = unitPhase (c * (t n - s)) := by
      rw [show c * t n = c*s + c*(t n - s) by ring, unitPhase_add, hres, one_mul]
    simp only [heq]
    apply diverging_scaled_modeAverage_along
    · simpa only [sub_self, mul_zero] using
        (tendsto_const_nhds (x := c)).mul (ht.sub (tendsto_const_nhds (x := s)))
    · simpa only [abs_mul, abs_of_pos hc, mul_left_comm _ c] using hscaled.const_mul_atTop hc
  · exact nonresonant_modeAverage_along hN hct hres


end EulerProductGrowth

namespace EulerProductGrowth

open Filter MeasureTheory
open scoped Interval

noncomputable def logSine (x : ℝ) : ℝ := Real.log (2 * Real.sin (Real.pi * x))

private theorem angularLog_eq {a b : ℝ} :
    (fun x => Real.log (2 * Real.sin x)) =ᶠ[codiscreteWithin (Set.uIoc a b)]
      (fun x => Real.log 2 + Real.log (Real.sin x)) := by
  apply Filter.codiscreteWithin_mono (Set.subset_univ _)
  have hsin : Real.sin ⁻¹' ({0} : Set ℝ)ᶜ ∈ Filter.codiscrete ℝ := by
    apply Real.analyticOnNhd_sin.preimage_zero_mem_codiscrete (x := Real.pi / 2)
    simp
  filter_upwards [hsin] with x hx
  exact Real.log_mul two_ne_zero (by simpa using hx)

private theorem angularLog_integrable (a b : ℝ) :
    IntervalIntegrable (fun x => Real.log (2 * Real.sin x)) volume a b := by
  apply IntervalIntegrable.congr_codiscreteWithin angularLog_eq.symm
  exact intervalIntegrable_const.add intervalIntegrable_log_sin

theorem logSine_integrable (a b : ℝ) : IntervalIntegrable logSine volume a b := by
  change IntervalIntegrable (fun x => Real.log (2 * Real.sin (Real.pi * x))) volume a b
  simpa only [mul_div_cancel_left₀ _ Real.pi_ne_zero] using
    (angularLog_integrable (Real.pi*a) (Real.pi*b)).comp_mul_left (c := Real.pi)

theorem logSine_periodic : Function.Periodic logSine 1 := by
  intro x
  unfold logSine
  rw [mul_add, mul_one, Real.sin_add_pi, mul_neg, Real.log_neg_eq_log]

theorem logSine_reflect (x : ℝ) : logSine (1-x) = logSine x := by
  simp [logSine, mul_sub, Real.sin_pi_sub]

private theorem integral_angularLog (s : ℝ) :
    (∫ x in (0:ℝ)..s, Real.log (2 * Real.sin x)) =
      s * Real.log 2 + ∫ x in (0:ℝ)..s, Real.log (Real.sin x) := by
  rw [intervalIntegral.integral_congr_codiscreteWithin angularLog_eq]
  have hs : IntervalIntegrable (fun x => Real.log (Real.sin x)) volume 0 s :=
    intervalIntegrable_log_sin
  rw [intervalIntegral.integral_add (f := fun _ => Real.log 2) intervalIntegrable_const hs,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]

theorem integral_logSine_half : ∫ x in (0:ℝ)..(1/2), logSine x = 0 := by
  have horiz : Real.pi * (1/2 : ℝ) = Real.pi / 2 := by ring
  unfold logSine
  have hscale := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := (1/2 : ℝ))
    (fun x => Real.log (2 * Real.sin x)) Real.pi_ne_zero
  rw [mul_zero, horiz] at hscale
  rw [hscale]
  have hang : (∫ x in (0:ℝ)..(Real.pi/2), Real.log (2 * Real.sin x)) = 0 := by
    rw [integral_angularLog, integral_log_sin_zero_pi_div_two]
    ring
  rw [hang, smul_zero]

theorem integral_logSine_period : ∫ x in (0:ℝ)..1, logSine x = 0 := by
  unfold logSine
  have hscale := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := (1 : ℝ))
    (fun x => Real.log (2 * Real.sin x)) Real.pi_ne_zero
  rw [mul_zero, mul_one] at hscale
  rw [hscale]
  have hang : (∫ x in (0:ℝ)..Real.pi, Real.log (2 * Real.sin x)) = 0 := by
    rw [integral_angularLog, integral_log_sin_zero_pi]
    ring
  rw [hang, smul_zero]


end EulerProductGrowth

namespace EulerProductGrowth

open Filter MeasureTheory Set
open scoped BigOperators Interval Topology

/-- Sampling at the same relative point in each uniform cell approximates the integral. -/
theorem uniform_cell_average_tendsto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : ℝ → E) (hf : ContinuousOn f (Icc 0 1))
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, f (((j : ℝ)+θ)/n))
      atTop (𝓝 (∫ x in (0 : ℝ)..1, f x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hc⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) (ε/2) (by linarith)
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat
  filter_upwards [eventually_ge_atTop (1 : ℕ), (tendsto_order.1 hinv).2 δ hδ] with n hn hmesh
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let t (j : ℕ) : ℝ := (j : ℝ)/n
  have htmem (j : ℕ) (hj : j ≤ n) : t j ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by dsimp [t]; positivity, (div_le_one hnR).2 (by exact_mod_cast hj)⟩
  have hΔ (j : ℕ) : t (j+1) - t j = (n : ℝ)⁻¹ := by
    simp only [t, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
    ring
  have ht_le (j : ℕ) : t j ≤ t (j+1) := by
    have h := hΔ j
    have hnonneg : 0 ≤ (n : ℝ)⁻¹ := by positivity
    linarith
  have hcontain (j : ℕ) (hj : j < n) : Icc (t j) (t (j+1)) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (htmem j hj.le).1 (htmem (j+1) hj).2
  have hint (j : ℕ) (hj : j < n) : IntervalIntegrable f volume (t j) (t (j+1)) :=
    (hf.mono (hcontain j hj)).intervalIntegrable_of_Icc (ht_le j)
  have hsplit : (∑ j ∈ Finset.range n, ∫ x in t j..t (j+1), f x) =
      ∫ x in (0 : ℝ)..1, f x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals hint]
    simp [t, hnR.ne']
  let sample (j : ℕ) : ℝ := ((j : ℝ)+θ)/n
  have hsample (j : ℕ) : sample j ∈ Icc (t j) (t (j+1)) := by
    dsimp [sample, t]
    rw [Nat.cast_add, Nat.cast_one]
    exact ⟨div_le_div_of_nonneg_right (le_add_of_nonneg_right hθ.1) hnR.le,
      div_le_div_of_nonneg_right (add_le_add_right hθ.2 _) hnR.le⟩
  have hterm (j : ℕ) (hj : j < n) :
      ‖(n : ℝ)⁻¹ • f (sample j) - ∫ x in t j..t (j+1), f x‖ ≤ ε/2 * (n : ℝ)⁻¹ := by
    have hconst : (∫ _ in t j..t (j+1), f (sample j)) = (n : ℝ)⁻¹ • f (sample j) := by
      rw [intervalIntegral.integral_const, hΔ]
    rw [← hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hint j hj)]
    have hbound : ∀ x ∈ uIoc (t j) (t (j+1)), ‖f (sample j) - f x‖ ≤ ε/2 := by
      intro x hx
      rw [uIoc_of_le (ht_le j)] at hx
      have hdist : dist (sample j) x ≤ δ := by
        rw [Real.dist_eq, abs_le]
        have hspan : t (j+1) - t j ≤ δ := by rw [hΔ]; exact hmesh.le
        obtain ⟨hlo, hhi⟩ := hsample j
        exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
      simpa only [dist_eq_norm] using
        hc (sample j) (hcontain j hj (hsample j)) x (hcontain j hj ⟨hx.1.le, hx.2⟩) hdist
    simpa only [hΔ, abs_of_nonneg (inv_nonneg.mpr hnR.le)] using
      intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [dist_eq_norm]
  change ‖(n : ℝ)⁻¹ • (∑ j ∈ Finset.range n, f (sample j)) -
    (∫ x in (0 : ℝ)..1, f x)‖ < ε
  rw [Finset.smul_sum, ← hsplit, ← Finset.sum_sub_distrib]
  apply lt_of_le_of_lt (norm_sum_le _ _)
  calc
    _ ≤ ∑ _j ∈ Finset.range n, ε/2 * (n : ℝ)⁻¹ :=
      Finset.sum_le_sum (fun j hj => hterm j (Finset.mem_range.mp hj))
    _ = ε/2 := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
    _ < ε := by linarith

/-- Right-endpoint averages on the uniform grid approximate the integral on the unit interval. -/
theorem right_endpoint_average_tendsto (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, f (((j : ℝ)+1)/n))
      atTop (𝓝 (∫ x in (0 : ℝ)..1, f x)) := by
  simpa only [smul_eq_mul] using uniform_cell_average_tendsto f hf (θ := 1) (by simp)


end EulerProductGrowth

namespace EulerProductGrowth

open MeasureTheory Set
open scoped Interval BigOperators

/-- The logarithmic part of the right-endpoint average bounds its integral from below. -/
theorem integral_log_le_mesh_average (n : ℕ) (hn : 0 < n) :
    -1 ≤ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Real.log (((j : ℝ)+1)/n) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  let t (j : ℕ) : ℝ := (j : ℝ)/n
  have hΔ (j : ℕ) : t (j+1) - t j = (n : ℝ)⁻¹ := by
    simp only [t, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
    ring
  have ht_nonneg (j : ℕ) : 0 ≤ t j := by dsimp [t]; positivity
  have ht_le (j : ℕ) : t j ≤ t (j+1) := by
    exact sub_nonneg.mp (hΔ j ▸ (inv_nonneg.mpr hnR.le))
  have hsplit : (∑ j ∈ Finset.range n, ∫ x in t j..t (j+1), Real.log x) = -1 := by
    rw [intervalIntegral.sum_integral_adjacent_intervals
      (fun _ _ => intervalIntegral.intervalIntegrable_log')]
    simp only [t, Nat.cast_zero, zero_div, div_self hnR.ne', integral_log, Real.log_one,
      Real.log_zero, mul_zero, sub_zero, zero_sub, add_zero]
  rw [Finset.mul_sum, ← hsplit]
  apply Finset.sum_le_sum
  intro j _
  have hupper : (∫ x in t j..t (j+1), Real.log x) ≤
      ∫ _ in t j..t (j+1), Real.log (t (j+1)) :=
    intervalIntegral.integral_mono_on_of_le_Ioo (ht_le j) intervalIntegral.intervalIntegrable_log'
      intervalIntegrable_const fun _ hx =>
        Real.log_le_log ((ht_nonneg j).trans_lt hx.1) hx.2.le
  have hpoint : ((j : ℝ)+1)/n = t (j+1) := by simp only [t, Nat.cast_add, Nat.cast_one]
  simpa only [hpoint, intervalIntegral.integral_const, hΔ, smul_eq_mul] using hupper


end EulerProductGrowth

namespace EulerProductGrowth

open MeasureTheory
open scoped Interval

/-- Subtracting the logarithmic singularity leaves a continuous function at zero. -/
noncomputable def smoothLogSine (t x : ℝ) : ℝ :=
  Real.log (2 * (Real.pi*t) * Real.sinc (Real.pi*t*x))

private theorem sinc_pos_on_scaled_unit {t x : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 < Real.sinc (Real.pi*t*x) := by
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hxp : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    have harg : 0 < Real.pi*t*x := mul_pos (mul_pos Real.pi_pos ht) hxp
    have harg' : Real.pi*t*x < Real.pi := by
      calc
        Real.pi*t*x ≤ Real.pi*t*1 :=
          mul_le_mul_of_nonneg_left hx.2 (mul_pos Real.pi_pos ht).le
        _ = Real.pi*t := mul_one _
        _ < Real.pi := by simpa only [mul_one] using mul_lt_mul_of_pos_left ht' Real.pi_pos
    rw [Real.sinc_of_ne_zero harg.ne']
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi harg harg') harg

theorem smoothLogSine_continuousOn {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ContinuousOn (smoothLogSine t) (Set.Icc (0 : ℝ) 1) := by
  intro x hx
  have harg : 0 < 2 * (Real.pi*t) * Real.sinc (Real.pi*t*x) :=
    mul_pos (mul_pos two_pos (mul_pos Real.pi_pos ht)) (sinc_pos_on_scaled_unit ht ht' hx)
  have hc : Continuous (fun y : ℝ => 2 * (Real.pi*t) * Real.sinc (Real.pi*t*y)) := by
    fun_prop
  have hlog : ContinuousAt (Real.log ∘ fun y : ℝ =>
      2 * (Real.pi*t) * Real.sinc (Real.pi*t*y)) x :=
    ContinuousAt.comp (f := fun y : ℝ => 2 * (Real.pi*t) * Real.sinc (Real.pi*t*y))
      (g := Real.log) (x := x) (Real.continuousAt_log harg.ne') hc.continuousAt
  exact hlog.continuousWithinAt

theorem logSine_eq_log_add_smooth {t x : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hx : 0 < x) (hx' : x ≤ 1) :
    logSine (t*x) = Real.log x + smoothLogSine t x := by
  have harg : 0 < Real.pi*t*x := mul_pos (mul_pos Real.pi_pos ht) hx
  have hs : 0 < 2 * (Real.pi*t) * Real.sinc (Real.pi*t*x) :=
    mul_pos (mul_pos two_pos (mul_pos Real.pi_pos ht))
      (sinc_pos_on_scaled_unit ht ht' ⟨hx.le, hx'⟩)
  unfold logSine smoothLogSine
  rw [← Real.log_mul hx.ne' hs.ne', Real.sinc_of_ne_zero harg.ne', ← mul_assoc Real.pi t]
  congr 1
  field_simp [Real.pi_ne_zero, ht.ne', hx.ne']

theorem scaled_integral_logSine {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    t⁻¹ * (∫ x in (0:ℝ)..t, logSine x) =
      -1 + ∫ x in (0:ℝ)..1, smoothLogSine t x := by
  have hscale := intervalIntegral.integral_comp_mul_left (a := (0:ℝ)) (b := (1:ℝ)) logSine ht.ne'
  rw [mul_zero, mul_one, smul_eq_mul] at hscale
  rw [← hscale]
  have hsplit : (∫ x in (0:ℝ)..1, logSine (t*x)) =
      ∫ x in (0:ℝ)..1, Real.log x + smoothLogSine t x := by
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro x hx
    exact logSine_eq_log_add_smooth ht ht' hx.1 hx.2.le
  rw [hsplit, intervalIntegral.integral_add (f := Real.log) (g := smoothLogSine t)
    intervalIntegral.intervalIntegrable_log'
    ((smoothLogSine_continuousOn ht ht').intervalIntegrable_of_Icc zero_le_one),
    integral_log]
  simp


end EulerProductGrowth

namespace EulerProductGrowth

open Filter
open scoped BigOperators Interval Topology

theorem slope_logSine_average_lower {t ε : ℝ} (ht : 0 < t) (ht' : t < 1) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      t⁻¹ * (∫ x in (0 : ℝ)..t, logSine x) - ε ≤
        (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, logSine (t * (((j : ℝ)+1)/n)) := by
  have hlim := right_endpoint_average_tendsto (smoothLogSine t)
    (smoothLogSine_continuousOn ht ht')
  have hclose := (tendsto_order.1 hlim).1 _ (sub_lt_self _ hε)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hclose] with n hn hnclose
  have hn0 : 0 < n := hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hpoint (j : ℕ) (hj : j ∈ Finset.range n) :
      logSine (t * (((j : ℝ)+1)/n)) =
        Real.log (((j : ℝ)+1)/n) + smoothLogSine t (((j : ℝ)+1)/n) := by
    apply logSine_eq_log_add_smooth ht ht' (by positivity)
    apply (div_le_one hnR).2
    exact_mod_cast (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
  rw [scaled_integral_logSine ht ht',
    Finset.sum_congr rfl hpoint, Finset.sum_add_distrib, mul_add]
  have hlog := integral_log_le_mesh_average n hn0
  linarith


end EulerProductGrowth

namespace EulerProductGrowth

open Filter Polynomial Set
open scoped BigOperators Interval Topology

private theorem circle_power_at_slope (n j : ℕ) (t : ℝ) :
    circleMap 0 1 (2 * Real.pi * (t/n)) ^ j =
      unitPhase (t * ((j : ℝ)/n)) := by
  unfold circleMap unitPhase
  simp only [Complex.ofReal_one, one_mul, zero_add, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem norm_one_sub_phase_eq_exp {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    ‖1 - unitPhase x‖ = Real.exp (logSine x) := by
  have hs : 0 < Real.sin (Real.pi*x) := Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos hx) (by simpa using mul_lt_mul_of_pos_left hx' Real.pi_pos)
  rw [norm_sub_rev, norm_unitPhase_sub_one, abs_of_pos hs, logSine,
    Real.exp_log (mul_pos two_pos hs)]

private theorem root_eval_at_slope (n : ℕ) (hn : 0 < n) {t : ℝ}
    (ht : 0 < t) (ht' : t < 1) :
    ‖(complexEulerPolynomial n).eval (circleMap 0 1 (2 * Real.pi * (t/n)))‖^((1:ℝ)/n) =
      Real.exp ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, logSine (t * (((j : ℝ)+1)/n))) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : Finset.Icc 1 n = Finset.Ico 1 (n+1) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hprod :
      ‖(complexEulerPolynomial n).eval (circleMap 0 1 (2 * Real.pi * (t/n)))‖ =
        Real.exp (∑ j ∈ Finset.range n, logSine (t * (((j : ℝ)+1)/n))) := by
    rw [complexEulerPolynomial_eval, Complex.norm_prod, hs, Finset.prod_Ico_eq_prod_range,
      Nat.add_sub_cancel, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro j hj
    rw [circle_power_at_slope]
    have hcast : ((1+j : ℕ) : ℝ) = (j : ℝ)+1 := by simp [add_comm]
    rw [hcast]
    apply norm_one_sub_phase_eq_exp (by positivity)
    have h : ((j : ℝ)+1)/n ≤ 1 := (div_le_one hnR).2 (by
      exact_mod_cast (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))
    exact (mul_le_of_le_one_right ht.le h).trans_lt ht'
  rw [hprod, ← Real.exp_mul, one_div, mul_comm]

theorem circleMaximum_eventually_ge_exp_slope {t ε : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      Real.exp (t⁻¹ * (∫ x in (0 : ℝ)..t, logSine x) - ε) ≤
        (unitCircleMaximum n)^((1:ℝ)/n) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), slope_logSine_average_lower ht ht' hε] with n hn h
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hnR' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hθ : 2 * Real.pi * (t/n) ∈ Icc (0 : ℝ) (2 * Real.pi) := by
    refine ⟨by positivity, mul_le_of_le_one_right Real.two_pi_pos.le ?_⟩
    exact (div_le_one hnR).2 (ht'.le.trans hnR')
  refine (Real.exp_le_exp.mpr h).trans ?_
  rw [← root_eval_at_slope n hn ht ht']
  exact Real.rpow_le_rpow (norm_nonneg _) (eval_norm_le_circleMaximum n hθ) (by positivity)


end EulerProductGrowth

namespace EulerProductGrowth

noncomputable def dampedLog (r : ℝ) (u : ℂ) : ℝ :=
  Real.log ‖1 - (r : ℂ) * u‖

private theorem normSq_damped_factor (r : ℝ) {u : ℂ} (hu : ‖u‖ = 1) :
    ‖1 - (r : ℂ)*u‖^2 = (1-r)^2 + r * ‖1-u‖^2 := by
  have hcoord : u.re*u.re + u.im*u.im = 1 := by
    have h : ‖u‖^2 = 1 := by rw [hu, one_pow]
    rwa [Complex.sq_norm, Complex.normSq_apply] at h
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  linear_combination (r^2-r) * hcoord

/-- The regularized logarithm bounds the undamped one up to a scalar correction. -/
theorem log_norm_one_sub_le_damped {r : ℝ} (hr : 0 < r) {u : ℂ}
    (hu : ‖u‖ = 1) (hu' : u ≠ 1) :
    Real.log ‖1-u‖ ≤ dampedLog r u - Real.log r / 2 := by
  have hu0 : 0 < ‖1-u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu'.symm)
  have hle : r * ‖1-u‖^2 ≤ ‖1 - (r : ℂ)*u‖^2 := by
    rw [normSq_damped_factor r hu]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have h := Real.log_le_log (mul_pos hr (sq_pos_of_pos hu0)) hle
  rw [Real.log_mul hr.ne' (pow_ne_zero 2 hu0.ne'), Real.log_pow, Real.log_pow] at h
  norm_num at h
  unfold dampedLog
  linarith

theorem dampedLog_hasSum {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) {u : ℂ} (hu : ‖u‖ = 1) :
    HasSum (fun k : ℕ => -(((r : ℂ)*u)^(k+1) / (k+1)).re) (dampedLog r u) := by
  have hnorm : ‖(r : ℂ)*u‖ < 1 := by
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, hu, mul_one]
    exact hr'
  have h := (Complex.hasSum_taylorSeries_neg_log' hnorm).neg
  simpa only [dampedLog, Complex.reCLM_apply, Complex.neg_re, neg_neg, Complex.log_re] using
    Complex.reCLM.hasSum h


end EulerProductGrowth

namespace EulerProductGrowth

open Filter
open scoped BigOperators Topology

noncomputable def dampedAverage (r : ℝ) (n : ℕ) (w : ℂ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, dampedLog r (w^j)

noncomputable def modeWeight (r : ℝ) (k : ℕ) : ℝ :=
  r^(k+1) / ((k : ℝ)+1)

theorem dampedLog_weighted_series {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    {u : ℂ} (hu : ‖u‖ = 1) :
    HasSum (fun k : ℕ => -(modeWeight r k) * (u^(k+1)).re) (dampedLog r u) := by
  refine (dampedLog_hasSum hr hr' hu).congr_fun fun k => ?_
  have hcast : (k : ℂ) + 1 = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [mul_pow, ← Complex.ofReal_pow, hcast, Complex.div_ofReal_re, Complex.mul_re]
  simp only [modeWeight, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

theorem dampedAverage_hasSum {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (n : ℕ) {w : ℂ} (hw : ‖w‖ = 1) :
    HasSum (fun k : ℕ => -(modeWeight r k) * (modeAverage n (w^(k+1))).re)
      (dampedAverage r n w) := by
  have hrows (j : ℕ) := dampedLog_weighted_series hr hr' (u := w^j)
    (by simp only [Complex.norm_pow, hw, one_pow])
  have hsum := hasSum_sum (s := Finset.range n) (fun j _ => hrows j)
  refine (hsum.mul_left ((n : ℝ)⁻¹)).congr_fun fun k => ?_
  have hpow (j : ℕ) : (w^j)^(k+1) = (w^(k+1))^j := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm j]
  have hre : (∑ j ∈ Finset.range n, (w^(k+1))^j).re =
      ∑ j ∈ Finset.range n, ((w^(k+1))^j).re :=
    map_sum Complex.reAddGroupHom _ _
  simp only [hpow]
  rw [modeAverage, ← Complex.ofReal_natCast, Complex.div_ofReal_re, hre, ← Finset.mul_sum]
  ring

theorem norm_modeAverage_le_one {w : ℂ} (hw : ‖w‖ = 1) (n : ℕ) : ‖modeAverage n w‖ ≤ 1 := by
  by_cases hn : n = 0
  · subst n
    simp [modeAverage]
  rw [modeAverage, Complex.norm_div, Complex.norm_natCast]
  apply (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).2
  calc
    ‖∑ j ∈ Finset.range n, w^j‖ ≤ ∑ j ∈ Finset.range n, ‖w^j‖ := norm_sum_le _ _
    _ = n := by simp [hw]

theorem dampedAverage_tendsto_of_modes {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    {N : ℕ → ℕ} {w : ℕ → ℂ} (hw : ∀ n, ‖w n‖ = 1) {v : ℕ → ℂ}
    (hm : ∀ k : ℕ, Tendsto (fun n => modeAverage (N n) ((w n)^(k+1))) atTop (𝓝 (v k))) :
    Tendsto (fun n => dampedAverage r (N n) (w n)) atTop
      (𝓝 (∑' k : ℕ, -(modeWeight r k) * (v k).re)) := by
  have hgeom : Summable (fun k : ℕ => r^(k+1)) := by
    simpa only [pow_succ] using (summable_geometric_of_lt_one hr hr').mul_right r
  let f (n k : ℕ) := -(modeWeight r k) * (modeAverage (N n) ((w n)^(k+1))).re
  have hlim (k : ℕ) : Tendsto (fun n => f n k) atTop (𝓝 (-(modeWeight r k) * (v k).re)) :=
    tendsto_const_nhds.mul ((Complex.continuous_re.tendsto _).comp (hm k))
  have hbound (n k : ℕ) : ‖f n k‖ ≤ r^(k+1) := by
    have hcoef : 0 ≤ modeWeight r k := div_nonneg (pow_nonneg hr _) (by positivity)
    have hnorm := norm_modeAverage_le_one
      (by simp only [Complex.norm_pow, hw n, one_pow] : ‖(w n)^(k+1)‖ = 1) (N n)
    have hre := (Complex.abs_re_le_norm (modeAverage (N n) ((w n)^(k+1)))).trans hnorm
    calc
      ‖f n k‖ = modeWeight r k * |(modeAverage (N n) ((w n)^(k+1))).re| := by
        simp only [f, norm_neg, norm_mul, Real.norm_eq_abs, abs_of_nonneg hcoef]
      _ ≤ modeWeight r k := mul_le_of_le_one_right hcoef hre
      _ ≤ r^(k+1) := div_le_self (pow_nonneg hr _)
        (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have h := tendsto_tsum_of_dominated_convergence hgeom hlim
    (Eventually.of_forall hbound)
  exact h.congr' (Eventually.of_forall fun n => (dampedAverage_hasSum hr hr' (N n) (hw n)).tsum_eq)

theorem dampedAverage_tendsto_zero_of_modes {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    {N : ℕ → ℕ} {w : ℕ → ℂ} (hw : ∀ n, ‖w n‖ = 1)
    (hm : ∀ k : ℕ, Tendsto (fun n => modeAverage (N n) ((w n)^(k+1))) atTop (𝓝 0)) :
    Tendsto (fun n => dampedAverage r (N n) (w n)) atTop (𝓝 0) := by
  simpa using dampedAverage_tendsto_of_modes hr hr' hw (v := fun _ => 0) hm


noncomputable def dampedAverageFromOne (r : ℝ) (n : ℕ) (w : ℂ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, dampedLog r (w^(j+1))

private theorem norm_dampedLog_le {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    {u : ℂ} (hu : ‖u‖ = 1) : ‖dampedLog r u‖ ≤ max (-Real.log (1-r)) (Real.log 2) := by
  have h1 : ‖(1 : ℂ)‖ = 1 := by simpa only [Nat.cast_one] using Complex.norm_natCast 1
  have hu' : ‖(r : ℂ)*u‖ = r := by
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, hu, mul_one]
  have hlo : 1-r ≤ ‖1 - (r : ℂ)*u‖ := by
    simpa only [h1, hu'] using norm_sub_norm_le (1 : ℂ) ((r : ℂ)*u)
  have hhi : ‖1 - (r : ℂ)*u‖ ≤ 2 := by
    have h := norm_sub_le (1 : ℂ) ((r : ℂ)*u)
    rw [h1, hu'] at h
    exact h.trans (by linarith)
  rw [Real.norm_eq_abs, abs_le]
  have hloglo : Real.log (1-r) ≤ dampedLog r u := Real.log_le_log (sub_pos.mpr hr') hlo
  have hloghi : dampedLog r u ≤ Real.log 2 :=
    Real.log_le_log ((sub_pos.mpr hr').trans_le hlo) hhi
  have hsmall : -max (-Real.log (1-r)) (Real.log 2) ≤ Real.log (1-r) := by
    simpa only [neg_neg] using (neg_le_neg (le_max_left (-Real.log (1-r)) (Real.log 2)))
  exact ⟨hsmall.trans hloglo, hloghi.trans (le_max_right _ _)⟩

private theorem dampedAverageFromOne_eq (r : ℝ) (n : ℕ) (w : ℂ) :
    dampedAverageFromOne r n w =
      dampedAverage r n w + (n : ℝ)⁻¹ * (dampedLog r (w^n) - dampedLog r 1) := by
  let f (j : ℕ) := dampedLog r (w^j)
  have h : (∑ j ∈ Finset.range n, f (j+1)) + f 0 = (∑ j ∈ Finset.range n, f j) + f n := by
    rw [← Finset.sum_range_succ', Finset.sum_range_succ]
  have hs : (∑ j ∈ Finset.range n, f (j+1)) = (∑ j ∈ Finset.range n, f j) + f n - f 0 := by
    rw [← h, add_sub_cancel_right]
  unfold dampedAverage dampedAverageFromOne
  change (n : ℝ)⁻¹ * (∑ j ∈ Finset.range n, f (j+1)) =
    (n : ℝ)⁻¹ * (∑ j ∈ Finset.range n, f j) + (n : ℝ)⁻¹ * (f n - dampedLog r 1)
  rw [hs, show f 0 = dampedLog r 1 by simp [f]]
  ring

theorem dampedAverageFromOne_tendsto {r L : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {w : ℕ → ℂ} (hw : ∀ n, ‖w n‖ = 1)
    (h : Tendsto (fun n => dampedAverage r (N n) (w n)) atTop (𝓝 L)) :
    Tendsto (fun n => dampedAverageFromOne r (N n) (w n)) atTop (𝓝 L) := by
  let C := max (-Real.log (1-r)) (Real.log 2)
  have hinv : Tendsto (fun n => ((N n : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.comp hN
  have h1 : ‖(1 : ℂ)‖ = 1 := by simpa only [Nat.cast_one] using Complex.norm_natCast 1
  have hrem : Tendsto
      (fun n => (N n : ℝ)⁻¹ * (dampedLog r ((w n)^(N n)) - dampedLog r 1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun n => (N n : ℝ)⁻¹ * (C+C))
      (fun _ => norm_nonneg _) (fun n => ?_) ?_
    · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
      exact (norm_sub_le _ _).trans (add_le_add
        (norm_dampedLog_le hr hr' (by simp only [Complex.norm_pow, hw n, one_pow]))
        (norm_dampedLog_le hr hr' h1))
    · simpa only [zero_mul] using hinv.mul_const (C+C)
  simpa only [dampedAverageFromOne_eq, add_zero] using h.add hrem


theorem normalized_log_product_le_damped {r : ℝ} (hr : 0 < r)
    {n : ℕ} (hn : 0 < n) {w : ℂ} (hw : ‖w‖ = 1)
    (hpos : ∀ j ∈ Finset.range n, w^(j+1) ≠ 1) :
    (n : ℝ)⁻¹ * Real.log ‖∏ j ∈ Finset.range n, (1-w^(j+1))‖ ≤
      dampedAverageFromOne r n w - Real.log r / 2 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hzero (j : ℕ) (hj : j ∈ Finset.range n) : ‖1-w^(j+1)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hpos j hj).symm)
  rw [Complex.norm_prod, Real.log_prod hzero]
  calc
    _ ≤ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (dampedLog r (w^(j+1)) - Real.log r / 2) := by
      apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (by positivity)
      exact log_norm_one_sub_le_damped hr (by simp only [Complex.norm_pow, hw, one_pow]) (hpos j hj)
    _ = _ := by
      rw [dampedAverageFromOne, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hnR, one_mul]


end EulerProductGrowth

namespace EulerProductGrowth

open Filter
open scoped BigOperators Topology

theorem normalized_log_product_eventually_le_of_damped {r L ε : ℝ} (hr : 0 < r)
    (hr' : r < 1) (hε : 0 < ε) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {w : ℕ → ℂ} (hw : ∀ n, ‖w n‖ = 1)
    (hpos : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (N n), (w n)^(j+1) ≠ 1)
    (hlim : Tendsto (fun n => dampedAverage r (N n) (w n)) atTop (𝓝 L)) :
    ∀ᶠ n in atTop,
      (N n : ℝ)⁻¹ * Real.log ‖∏ j ∈ Finset.range (N n), (1-(w n)^(j+1))‖ ≤
        L - Real.log r / 2 + ε := by
  have hshift := dampedAverageFromOne_tendsto hr.le hr' hN hw hlim
  filter_upwards [hpos, hN.eventually_gt_atTop 0,
    (tendsto_order.mp hshift).2 (L+ε) (lt_add_of_pos_right L hε)] with n hn hNn ha
  exact (normalized_log_product_le_damped hr hNn (hw n) hn).trans (by linarith)

theorem normalized_log_product_eventually_le_of_zero_modes {ε : ℝ} (hε : 0 < ε)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {w : ℕ → ℂ} (hw : ∀ n, ‖w n‖ = 1)
    (hpos : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (N n), (w n)^(j+1) ≠ 1)
    (hm : ∀ k : ℕ, Tendsto (fun n => modeAverage (N n) ((w n)^(k+1))) atTop (𝓝 0)) :
    ∀ᶠ n in atTop,
      (N n : ℝ)⁻¹ * Real.log ‖∏ j ∈ Finset.range (N n), (1-(w n)^(j+1))‖ ≤ ε := by
  let r := Real.exp (-ε)
  have hr : 0 < r := Real.exp_pos _
  have hr' : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hε)
  have hlim := dampedAverage_tendsto_zero_of_modes hr.le hr' hw hm
  convert normalized_log_product_eventually_le_of_damped hr hr' (half_pos hε) hN hw hpos hlim using 3
  dsimp only [r]
  rw [Real.log_exp]
  ring

theorem normalized_log_product_eventually_le_of_diverging_deviation {ε : ℝ} (hε : 0 < ε)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {t : ℕ → ℝ} {s : ℝ}
    (ht : Tendsto t atTop (𝓝 s))
    (hscaled : Tendsto (fun n => (N n : ℝ) * |t n - s|) atTop atTop)
    (hpos : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (N n), (unitPhase (t n))^(j+1) ≠ 1) :
    ∀ᶠ n in atTop,
      (N n : ℝ)⁻¹ * Real.log ‖∏ j ∈ Finset.range (N n), (1-(unitPhase (t n))^(j+1))‖ ≤ ε :=
  normalized_log_product_eventually_le_of_zero_modes hε hN (fun n => unitPhase_norm (t n)) hpos
    (modes_tendsto_zero_of_diverging_deviation hN ht hscaled)

theorem normalized_log_product_eventually_le_of_nonresonance {ε : ℝ} (hε : 0 < ε)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {t : ℕ → ℝ} {s : ℝ}
    (ht : Tendsto t atTop (𝓝 s)) (hs : ∀ k : ℕ, unitPhase ((k + 1 : ℕ) * s) ≠ 1)
    (hpos : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (N n), (unitPhase (t n))^(j+1) ≠ 1) :
    ∀ᶠ n in atTop,
      (N n : ℝ)⁻¹ * Real.log ‖∏ j ∈ Finset.range (N n), (1-(unitPhase (t n))^(j+1))‖ ≤ ε :=
  normalized_log_product_eventually_le_of_zero_modes hε hN (fun n => unitPhase_norm (t n)) hpos
    (modes_tendsto_zero_of_nonresonance hN ht hs)


end EulerProductGrowth

namespace EulerProductGrowth

open Filter Set
open scoped BigOperators Interval Topology

private theorem norm_unitPhase_sub_le (x y : ℝ) :
    ‖unitPhase x - unitPhase y‖ ≤ (2 * Real.pi) * |x-y| := by
  have h : unitPhase x - unitPhase y = unitPhase y * (unitPhase (x-y)-1) := by
    conv_lhs => rw [show x = y + (x-y) by ring, unitPhase_add]
    ring
  rw [h, Complex.norm_mul, unitPhase_norm, one_mul]
  unfold unitPhase
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
  rw [norm_mul, Real.norm_of_nonneg Real.two_pi_pos.le, Real.norm_eq_abs]

theorem modeAverage_tendsto_of_scaled_phase {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {t : ℕ → ℝ} {u : ℝ} (ht : Tendsto (fun n => (N n : ℝ) * t n) atTop (𝓝 u)) :
    Tendsto (fun n => modeAverage (N n) (unitPhase (t n))) atTop
      (𝓝 (∫ x in (0 : ℝ)..1, unitPhase (u*x))) := by
  let grid (n : ℕ) : ℂ :=
    (N n : ℝ)⁻¹ • ∑ j ∈ Finset.range (N n), unitPhase (u * ((j : ℝ)/(N n)))
  have hg : Tendsto grid atTop (𝓝 (∫ x in (0 : ℝ)..1, unitPhase (u*x))) := by
    have hc : Continuous (fun x : ℝ => unitPhase (u*x)) := by unfold unitPhase; fun_prop
    simpa only [grid, Function.comp_def, add_zero] using
      (uniform_cell_average_tendsto _ hc.continuousOn (θ := 0) (by simp)).comp hN
  have hb : Tendsto (fun n => (2*Real.pi) * |(N n : ℝ) * t n - u|) atTop (𝓝 0) := by
    have hz : Tendsto (fun n => (N n : ℝ) * t n - u) atTop (𝓝 0) := by
      simpa only [sub_self] using ht.sub (tendsto_const_nhds (x := u))
    simpa only [Function.comp_def, abs_zero, mul_zero] using
      ((continuous_abs.tendsto (0 : ℝ)).comp hz).const_mul (2 * Real.pi)
  have he : Tendsto (fun n => modeAverage (N n) (unitPhase (t n)) - grid n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
    filter_upwards [hN.eventually_gt_atTop 0] with n hn
    have hnR : 0 < (N n : ℝ) := Nat.cast_pos.mpr hn
    have heq : modeAverage (N n) (unitPhase (t n)) =
        (N n : ℝ)⁻¹ • ∑ j ∈ Finset.range (N n),
          unitPhase (((N n : ℝ) * t n) * ((j : ℝ)/(N n))) := by
      unfold modeAverage
      rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
        div_eq_mul_inv, mul_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [unitPhase_pow]
      congr 1
      field_simp
    rw [heq]
    dsimp only [grid]
    rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hnR.le)]
    calc
      _ ≤ (N n : ℝ)⁻¹ * ∑ j ∈ Finset.range (N n),
          ‖unitPhase (((N n : ℝ) * t n) * ((j : ℝ)/(N n))) -
            unitPhase (u * ((j : ℝ)/(N n)))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hnR.le)
      _ ≤ (N n : ℝ)⁻¹ * ∑ _j ∈ Finset.range (N n), (2 * Real.pi) * |(N n : ℝ) * t n-u| := by
        apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (inv_nonneg.mpr hnR.le)
        have hj₀ : 0 ≤ (j : ℝ) / (N n) := by positivity
        have hj₁ : (j : ℝ) / (N n) ≤ 1 :=
          (div_le_one hnR).2 (Nat.cast_le.mpr (Finset.mem_range.mp hj).le)
        refine (norm_unitPhase_sub_le _ _).trans ?_
        rw [← sub_mul, abs_mul, abs_of_nonneg hj₀]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (abs_nonneg _) hj₁) Real.two_pi_pos.le
      _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hnR.ne', one_mul]
  simpa only [sub_add_cancel, zero_add] using he.add hg

theorem modeAverage_tendsto_of_scaled_resonance {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {t : ℕ → ℝ} {s u : ℝ}
    (ht : Tendsto (fun n => (N n : ℝ) * (t n-s)) atTop (𝓝 u))
    (k : ℕ) (hres : unitPhase ((k : ℝ)*s) = 1) :
    Tendsto (fun n => modeAverage (N n) (unitPhase (t n)^k)) atTop
      (𝓝 (∫ x in (0 : ℝ)..1, unitPhase (((k : ℝ)*u)*x))) := by
  have heq (n : ℕ) : unitPhase (t n)^k = unitPhase ((k : ℝ)*(t n-s)) := by
    rw [unitPhase_pow, show (k : ℝ)*t n = (k : ℝ)*s+(k : ℝ)*(t n-s) by ring,
      unitPhase_add, hres, one_mul]
  simp only [heq]
  apply modeAverage_tendsto_of_scaled_phase hN
  convert ht.const_mul (k : ℝ) using 1
  funext n
  ring


open Classical in
theorem modeAverage_tendsto_of_finite_deviation {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {t : ℕ → ℝ} {s u : ℝ} (ht : Tendsto t atTop (𝓝 s))
    (hscaled : Tendsto (fun n => (N n : ℝ) * (t n-s)) atTop (𝓝 u))
    (k : ℕ) :
    Tendsto (fun n => modeAverage (N n) (unitPhase (t n)^k)) atTop
      (𝓝 (if orderOf (unitPhase s) ∣ k then ∫ x in (0 : ℝ)..1, unitPhase (((k : ℝ)*u)*x)
        else 0)) := by
  split_ifs with hd
  · apply modeAverage_tendsto_of_scaled_resonance hN hscaled k
    exact (unitPhase_pow s k).symm.trans (orderOf_dvd_iff_pow_eq_one.mp hd)
  · have hres : unitPhase ((k : ℝ)*s) ≠ 1 := by
      rw [← unitPhase_pow]
      exact fun h => hd (orderOf_dvd_iff_pow_eq_one.mpr h)
    simpa only [unitPhase_pow] using nonresonant_modeAverage_along hN
      (ht.const_mul (k : ℝ)) hres


end EulerProductGrowth

namespace EulerProductGrowth

open MeasureTheory
open scoped Interval

theorem integral_dampedLog_hasSum {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (u : ℝ) :
    HasSum (fun k : ℕ => -(modeWeight r k) *
      (∫ x in (0 : ℝ)..1, unitPhase ((((k+1 : ℕ) : ℝ)*u)*x)).re)
      (∫ x in (0 : ℝ)..1, dampedLog r (unitPhase (u*x))) := by
  let term (k : ℕ) (x : ℝ) : ℝ := -(modeWeight r k) * (unitPhase (u*x)^(k+1)).re
  have hterm (k : ℕ) : Continuous (term k) := by
    unfold term unitPhase
    fun_prop
  have hgeom : Summable (fun k : ℕ => r^(k+1)) := by
    simpa only [pow_succ] using (summable_geometric_of_lt_one hr hr').mul_right r
  have hbound (k : ℕ) (x : ℝ) : ‖term k x‖ ≤ r^(k+1) := by
    have hweight : 0 ≤ modeWeight r k := div_nonneg (pow_nonneg hr _) (by positivity)
    have hnorm : ‖unitPhase (u*x)^(k+1)‖ = 1 := by
      rw [Complex.norm_pow, unitPhase_norm, one_pow]
    have hre := (Complex.abs_re_le_norm (unitPhase (u*x)^(k+1))).trans_eq hnorm
    calc
      _ = modeWeight r k * |(unitPhase (u*x)^(k+1)).re| := by
        simp only [term, norm_neg, norm_mul, Real.norm_eq_abs, abs_of_nonneg hweight]
      _ ≤ modeWeight r k := mul_le_of_le_one_right hweight hre
      _ ≤ r^(k+1) := div_le_self (pow_nonneg hr _) (le_add_of_nonneg_left (Nat.cast_nonneg _))
  refine (intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (F := term) (fun k _ => r^(k+1)) (fun k => (hterm k).aestronglyMeasurable)
    (fun k => .of_forall fun x _ => hbound k x) (.of_forall fun _ _ => hgeom)
    intervalIntegrable_const (.of_forall fun x _ =>
      dampedLog_weighted_series hr hr' (unitPhase_norm (u*x)))).congr_fun fun k => ?_
  have hh : (fun x : ℝ => unitPhase (u*x)^(k+1)) =
      fun x => unitPhase ((((k + 1 : ℕ) : ℝ) * u) * x) := by
    funext x
    rw [unitPhase_pow, mul_assoc]
  have hc : Continuous (fun x : ℝ => unitPhase (u*x)^(k+1)) := by
    unfold unitPhase
    fun_prop
  have hint := hc.intervalIntegrable (μ := volume) (0 : ℝ) 1
  unfold term
  rw [intervalIntegral.integral_const_mul]
  congr 1
  rw [← hh]
  exact (Complex.reCLM.intervalIntegral_comp_comm hint).symm


end EulerProductGrowth

namespace EulerProductGrowth

open Set

theorem tsum_positive_multiples {q : ℕ} (hq : 0 < q) (f : ℕ → ℝ) :
    (∑' k : ℕ, if q ∣ k+1 then f (k+1) else 0) = ∑' k : ℕ, f (q*(k+1)) := by
  let S : Set ℕ := {k | q ∣ k+1}
  let e (k : ℕ) : S := ⟨q*(k+1)-1, by
    change q ∣ q*(k+1)-1+1
    rw [Nat.sub_add_cancel (Nat.mul_pos hq (Nat.succ_pos k))]
    exact dvd_mul_right _ _⟩
  have heq (k : ℕ) : (e k : ℕ)+1 = q*(k+1) :=
    Nat.sub_add_cancel (Nat.mul_pos hq (Nat.succ_pos k))
  have hei : Function.Injective e := by
    intro k l h
    have hm : q*(k+1) = q*(l+1) := by rw [← heq k, ← heq l, h]
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hq hm)
  have hes : Function.Surjective e := by
    rintro ⟨k, hk⟩
    obtain ⟨m, hm⟩ := hk
    have hmp : 0 < m := by
      by_contra! hn
      have hz : m = 0 := Nat.eq_zero_of_le_zero hn
      simp [hz] at hm
    refine ⟨m-1, Subtype.ext ?_⟩
    change q*(m-1+1)-1 = k
    rw [Nat.sub_add_cancel hmp, ← hm]
    omega
  let E := Equiv.ofBijective e ⟨hei, hes⟩
  calc
    _ = ∑' k : ℕ, S.indicator (fun k => f (k+1)) k := by
      apply tsum_congr
      intro k
      by_cases hk : q ∣ k+1 <;> simp [Set.indicator, S, hk]
    _ = ∑' k : S, f ((k : ℕ)+1) := (tsum_subtype S _).symm
    _ = _ := ((E.tsum_eq (fun k : S => f ((k : ℕ)+1))).symm).trans
      (tsum_congr fun k => congrArg f (heq k))


end EulerProductGrowth

namespace EulerProductGrowth

open Filter
open scoped Interval Topology

open Classical in
theorem dampedAverage_tendsto_of_finite_order_phase {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {t : ℕ → ℝ} {s u : ℝ} (ht : Tendsto t atTop (𝓝 s))
    (hscaled : Tendsto (fun n => (N n : ℝ) * (t n-s)) atTop (𝓝 u))
    (hfinite : IsOfFinOrder (unitPhase s)) :
    let q := orderOf (unitPhase s)
    Tendsto (fun n => dampedAverage r (N n) (unitPhase (t n))) atTop
      (𝓝 ((q : ℝ)⁻¹ * ∫ x in (0 : ℝ)..1, dampedLog (r^q) (unitPhase (((q : ℝ)*u)*x)))) := by
  dsimp only
  let q := orderOf (unitPhase s)
  have hq : 0 < q := hfinite.orderOf_pos
  let J (m : ℕ) := ∫ x in (0 : ℝ)..1, unitPhase ((((m : ℕ) : ℝ)*u)*x)
  let v (k : ℕ) := if q ∣ k+1 then J (k+1) else 0
  have hlim := dampedAverage_tendsto_of_modes hr hr' (fun n => unitPhase_norm (t n))
    (v := v) (fun k => modeAverage_tendsto_of_finite_deviation hN ht hscaled (k+1))
  let f (m : ℕ) := -(r^m / (m : ℝ)) * (J m).re
  have hterm (k : ℕ) : -(modeWeight r k) * (v k).re =
      if q ∣ k+1 then f (k+1) else 0 := by
    by_cases hk : q ∣ k+1 <;> simp [v, hk, f, modeWeight]
  have hrq : r^q < 1 := pow_lt_one₀ hr hr' (Nat.ne_of_gt hq)
  have hs := (integral_dampedLog_hasSum (pow_nonneg hr q) hrq ((q : ℝ)*u)).mul_left ((q : ℝ)⁻¹)
  have hsum : (∑' k : ℕ, f (q*(k+1))) =
      (q : ℝ)⁻¹ * ∫ x in (0 : ℝ)..1, dampedLog (r^q) (unitPhase (((q : ℝ)*u)*x)) := by
    refine (hs.congr_fun fun k => ?_).tsum_eq
    have heq : J (q*(k+1)) =
        ∫ x in (0 : ℝ)..1, unitPhase ((((k+1 : ℕ) : ℝ)*((q : ℝ)*u))*x) := by
      unfold J
      have hh (x : ℝ) :
          unitPhase ((((q*(k+1) : ℕ) : ℝ)*u)*x) =
            unitPhase ((((k+1 : ℕ) : ℝ)*((q : ℝ)*u))*x) := by
        congr 1
        push_cast
        ring
      simp only [hh]
    have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hkR : ((k : ℝ)+1) ≠ 0 := by positivity
    simp only [f, modeWeight, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_mul, heq]
    field_simp
  rwa [tsum_congr hterm, tsum_positive_multiples hq f, hsum] at hlim


end EulerProductGrowth

namespace EulerProductGrowth

open Filter MeasureTheory Set
open scoped Interval Topology

private theorem log_norm_one_sub_unitPhase (x : ℝ) :
    Real.log ‖1-unitPhase x‖ = logSine x := by
  rw [norm_sub_rev, norm_unitPhase_sub_one, logSine]
  calc
    _ = Real.log |2 * Real.sin (Real.pi*x)| := by
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    _ = _ := Real.log_abs _

private theorem ae_phase_ne_one {c : ℝ} (hc : c ≠ 0) :
    ∀ᵐ x : ℝ ∂volume, unitPhase (c*x) ≠ 1 := by
  have hpoints : ∀ᵐ x : ℝ ∂volume, ∀ m : ℤ, x ≠ (m : ℝ)/c :=
    ae_all_iff.mpr fun m => volume.ae_ne ((m : ℝ)/c)
  filter_upwards [hpoints] with x hx
  intro h
  have hz := norm_unitPhase_sub_one (c*x)
  rw [h, sub_self, norm_zero] at hz
  have hs : Real.sin (Real.pi*(c*x)) = 0 := abs_eq_zero.mp (by linarith)
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hs
  apply hx m
  apply (eq_div_iff hc).mpr
  apply (mul_right_cancel₀ Real.pi_ne_zero)
  linear_combination -hm

theorem dampedLog_integral_tendsto_logSine {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun r => ∫ x in (0 : ℝ)..1, dampedLog r (unitPhase (c*x))) (𝓝[<] (1 : ℝ))
      (𝓝 (∫ x in (0 : ℝ)..1, logSine (c*x))) := by
  have hlog : IntervalIntegrable (fun x => logSine (c*x)) volume 0 1 := by
    simpa [hc] using (logSine_integrable 0 c).comp_mul_left (c := c)
  have hr₀ : ∀ᶠ r : ℝ in 𝓝[<] 1, 1/2 < r :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (1:ℝ)/2 < 1))
  have hr₁ : ∀ᶠ r : ℝ in 𝓝[<] 1, r < 1 := self_mem_nhdsWithin
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun x => |logSine (c*x)| + Real.log 2) ?_ ?_ (hlog.abs.add intervalIntegrable_const) ?_
  · apply Eventually.of_forall
    intro r
    have hcont : Continuous (fun x : ℝ => ‖1-(r : ℂ)*unitPhase (c*x)‖) := by
      unfold unitPhase
      fun_prop
    exact (Real.measurable_log.comp hcont.measurable).aestronglyMeasurable
  · filter_upwards [hr₀, hr₁] with r hr hr'
    filter_upwards [ae_phase_ne_one hc] with x hx _
    have hp : 0 < r := by linarith
    have hnorm : ‖(r : ℂ) * unitPhase (c*x)‖ = r := by
      rw [Complex.norm_mul, unitPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hp]
    have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
    have hlow : 1-r ≤ ‖1-(r : ℂ)*unitPhase (c*x)‖ := by
      simpa only [h1, hnorm] using norm_sub_norm_le (1 : ℂ) ((r : ℂ)*unitPhase (c*x))
    have hhigh : ‖1-(r : ℂ)*unitPhase (c*x)‖ ≤ 2 := by
      have H := norm_sub_le (1 : ℂ) ((r : ℂ)*unitPhase (c*x))
      rw [h1, hnorm] at H
      linarith
    have hupper : dampedLog r (unitPhase (c*x)) ≤ Real.log 2 :=
      Real.log_le_log ((sub_pos.mpr hr').trans_le hlow) hhigh
    have hlower := log_norm_one_sub_le_damped hp (unitPhase_norm (c*x)) hx
    rw [log_norm_one_sub_unitPhase] at hlower
    have hrlog := Real.log_le_log (by norm_num : (0:ℝ) < 1/2) hr.le
    rw [one_div, Real.log_inv] at hrlog
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le (logSine (c*x)), Real.log_nonneg one_le_two],
      hupper.trans (by linarith [abs_nonneg (logSine (c*x))])⟩
  · filter_upwards [ae_phase_ne_one hc] with x hx _
    have hh : Continuous (fun r : ℝ => ‖1-(r : ℂ)*unitPhase (c*x)‖) := by fun_prop
    have hf : ContinuousAt (fun r : ℝ => dampedLog r (unitPhase (c*x))) 1 := by
      apply ContinuousAt.log hh.continuousAt
      simpa only [Complex.ofReal_one, one_mul, norm_ne_zero_iff, sub_ne_zero] using Ne.symm hx
    have hlim : Tendsto (fun r : ℝ => dampedLog r (unitPhase (c*x))) (𝓝[<] (1 : ℝ))
        (𝓝 (dampedLog 1 (unitPhase (c*x)))) := hf.continuousWithinAt
    simpa only [dampedLog, Complex.ofReal_one, one_mul, log_norm_one_sub_unitPhase] using
      hlim


end EulerProductGrowth

namespace EulerProductGrowth

open Filter Set
open scoped BigOperators Interval Topology

private theorem exists_radius_with_log_integral_bound {q : ℕ} (hq : 0 < q) (c : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      (q : ℝ)⁻¹ * (∫ x in (0 : ℝ)..1, dampedLog (r^q) (unitPhase (c*x))) -
        Real.log r / 2 ≤ (q : ℝ)⁻¹ * (∫ x in (0 : ℝ)..1, logSine (c*x)) + δ := by
  by_cases hc : c = 0
  · subst c
    let r := Real.exp (-δ)
    have hr : 0 < r := Real.exp_pos _
    have hr' : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hδ)
    have hrq : 0 < r^q := pow_pos hr _
    have hrq' : r^q < 1 := pow_lt_one₀ hr.le hr' hq.ne'
    have hu : unitPhase 0 = 1 := by simp [unitPhase]
    have hzero : logSine 0 = 0 := by simp [logSine]
    have hd : dampedLog (r^q) (1 : ℂ) = Real.log (1-r^q) := by
      rw [dampedLog, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hrq')]
    have hnonpos : (q : ℝ)⁻¹ * Real.log (1-r^q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (Real.log_nonpos (sub_nonneg.mpr hrq'.le) (by linarith))
    refine ⟨r, hr, hr', ?_⟩
    simp only [zero_mul, hu, hd, hzero, intervalIntegral.integral_const, sub_zero, one_smul,
      mul_zero, zero_add]
    dsimp only [r]
    rw [Real.log_exp]
    linarith
  · let l := 𝓝[<] (1 : ℝ)
    let B := (q : ℝ)⁻¹ * ∫ x in (0 : ℝ)..1, logSine (c*x)
    have hr₀ : ∀ᶠ r : ℝ in l, 0 < r :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)
    have hr₁ : ∀ᶠ r : ℝ in l, r < 1 := self_mem_nhdsWithin
    have hrq : Tendsto (fun r : ℝ => r^q) l l := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h : ContinuousAt (fun r : ℝ => r^q) 1 := (continuous_pow q).continuousAt
        simpa only [one_pow] using (h.continuousWithinAt
          (s := Iio (1 : ℝ))).tendsto
      · filter_upwards [hr₀, hr₁] with r hr hr'
        exact pow_lt_one₀ hr.le hr' hq.ne'
    have hG : Tendsto (fun r : ℝ => (q : ℝ)⁻¹ *
      (∫ x in (0 : ℝ)..1, dampedLog (r^q) (unitPhase (c*x)))) l (𝓝 B) :=
      ((dampedLog_integral_tendsto_logSine hc).comp hrq).const_mul _
    have hlog : Tendsto (fun r : ℝ => Real.log r / 2) l (𝓝 0) := by
      simpa only [Real.log_one, zero_div] using
        ((Real.continuousAt_log one_ne_zero).continuousWithinAt (s := Iio (1 : ℝ))).tendsto.div_const 2
    have hlim := hG.sub hlog
    rw [sub_zero] at hlim
    have hsmall := (tendsto_order.mp hlim).2 (B+δ) (lt_add_of_pos_right B hδ)
    have : l.NeBot := by dsimp [l]; infer_instance
    obtain ⟨r, hr, hr', hbound⟩ := (hr₀.and (hr₁.and hsmall)).exists
    exact ⟨r, hr, hr', hbound.le⟩

theorem normalized_log_product_eventually_le_of_finite_order_phase {ε : ℝ} (hε : 0 < ε)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {t : ℕ → ℝ} {s u : ℝ}
    (ht : Tendsto t atTop (𝓝 s))
    (hscaled : Tendsto (fun n => (N n : ℝ) * (t n-s)) atTop (𝓝 u))
    (hfinite : IsOfFinOrder (unitPhase s))
    (hpos : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (N n), (unitPhase (t n))^(j+1) ≠ 1) :
    let q := orderOf (unitPhase s)
    ∀ᶠ n in atTop,
      (N n : ℝ)⁻¹ * Real.log ‖∏ j ∈ Finset.range (N n), (1-(unitPhase (t n))^(j+1))‖ ≤
        (q : ℝ)⁻¹ * (∫ x in (0 : ℝ)..1, logSine (((q : ℝ)*u)*x)) + ε := by
  dsimp only
  obtain ⟨r, hr, hr', hb⟩ := exists_radius_with_log_integral_bound hfinite.orderOf_pos
    ((orderOf (unitPhase s) : ℝ)*u) (half_pos hε)
  have hlim := dampedAverage_tendsto_of_finite_order_phase hr.le hr' hN ht hscaled hfinite
  filter_upwards [normalized_log_product_eventually_le_of_damped hr hr' (half_pos hε)
    hN (fun n => unitPhase_norm (t n)) hpos hlim] with n hn
  exact hn.trans (by linarith)


end EulerProductGrowth

namespace EulerProductGrowth

open MeasureTheory
open scoped Interval

noncomputable def scaledLogAverage (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, logSine (t*x)

theorem scaledLogAverage_eq {t : ℝ} (ht : t ≠ 0) :
    scaledLogAverage t = t⁻¹ * ∫ x in (0 : ℝ)..t, logSine x := by
  simpa only [scaledLogAverage, mul_zero, mul_one, smul_eq_mul] using
    intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := (1 : ℝ)) logSine ht

theorem scaledLogAverage_neg (t : ℝ) : scaledLogAverage (-t) = scaledLogAverage t := by
  simp only [scaledLogAverage, neg_mul, logSine, mul_neg, Real.sin_neg, Real.log_neg_eq_log]

private theorem logSine_integral_eq_fract (t : ℝ) :
    (∫ x in (0 : ℝ)..t, logSine x) = ∫ x in (0 : ℝ)..Int.fract t, logSine x := by
  let m := (⌊t⌋ : ℤ)
  have hm : (∫ x in (0 : ℝ)..(m : ℝ), logSine x) = 0 := by
    simpa only [zero_add, zsmul_eq_mul, mul_one, integral_logSine_period, mul_zero] using
      logSine_periodic.intervalIntegral_add_zsmul_eq m 0 logSine_integrable
  have hs (x : ℝ) : logSine (x+(m : ℝ)) = logSine x := by
    simpa only [zsmul_eq_mul, mul_one] using (logSine_periodic.zsmul m) x
  have hshift : (∫ x in (m : ℝ)..t, logSine x) = ∫ x in (0 : ℝ)..Int.fract t, logSine x := by
    have ht : Int.fract t + (m : ℝ) = t := by
      rw [add_comm]
      exact Int.floor_add_fract t
    simpa only [hs, zero_add, ht] using
      (intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := Int.fract t) logSine (m : ℝ)).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (logSine_integrable 0 (m : ℝ)) (logSine_integrable (m : ℝ) t), hm, zero_add, hshift]

theorem scaledLogAverage_le_of_unit_interval {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ t : ℝ, 0 < t → t < 1 → scaledLogAverage t ≤ B) (t : ℝ) :
    scaledLogAverage t ≤ B := by
  suffices hpos : ∀ t : ℝ, 0 < t → scaledLogAverage t ≤ B by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [← scaledLogAverage_neg]
      exact hpos (-t) (neg_pos.mpr ht)
    · simpa [scaledLogAverage, logSine]
    · exact hpos t ht
  intro t ht
  rw [scaledLogAverage_eq ht.ne', logSine_integral_eq_fract]
  let v := Int.fract t
  change t⁻¹ * (∫ x in (0 : ℝ)..v, logSine x) ≤ B
  have hvt : v ≤ t := by
    have hm : 0 ≤ (⌊t⌋ : ℝ) := by exact_mod_cast (Int.floor_nonneg.mpr ht.le)
    have hf : (⌊t⌋ : ℝ) + v = t := Int.floor_add_fract t
    linarith
  rcases (Int.fract_nonneg t).eq_or_lt with hv | hv
  · simpa [v, ← hv]
  · change 0 < v at hv
    calc
      _ = (v/t) * scaledLogAverage v := by
        rw [scaledLogAverage_eq hv.ne']
        field_simp
      _ ≤ (v/t) * B := mul_le_mul_of_nonneg_left (h v hv (Int.fract_lt_one t))
        (div_nonneg hv.le ht.le)
      _ ≤ B := mul_le_of_le_one_left hB ((div_le_one ht).mpr hvt)


end EulerProductGrowth

namespace EulerProductGrowth

open Filter Set
open scoped BigOperators Topology

noncomputable def normalizedPhaseLog (n : ℕ) (x : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * Real.log ‖∏ j ∈ Finset.range n, (1-(unitPhase x)^(j+1))‖

private theorem phase_product_small_somewhere {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (hpotential : ∀ t : ℝ, scaledLogAverage t ≤ B)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {x : ℕ → ℝ} {s : ℝ}
    (hx : Tendsto x atTop (𝓝 s))
    (hpos : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (N n), (unitPhase (x n))^(j+1) ≠ 1) :
    ∃ n, normalizedPhaseLog (N n) (x n) ≤ B + ε := by
  have finish (h : ∀ᶠ n in atTop, normalizedPhaseLog (N n) (x n) ≤ ε) :
      ∃ n, normalizedPhaseLog (N n) (x n) ≤ B+ε :=
    (h.mono fun n hn => hn.trans (le_add_of_nonneg_left hB)).exists
  by_cases hs : IsOfFinOrder (unitPhase s)
  · let d (n : ℕ) : ℝ := (N n : ℝ)*(x n-s)
    by_cases hd : Tendsto (fun n => |d n|) atTop atTop
    · have hh : Tendsto (fun n => (N n : ℝ)*|x n-s|) atTop atTop := by
        have he (n : ℕ) : |(N n : ℝ)| = (N n : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
        simpa only [d, abs_mul, he] using hd
      exact finish (normalized_log_product_eventually_le_of_diverging_deviation hε hN hx hh hpos)
    · obtain ⟨C,hC⟩ := not_forall.mp (fun h => hd (tendsto_atTop.mpr h))
      have hfreq : ∃ᶠ n in atTop, d n ∈ Icc (-C) C :=
        (not_eventually.mp hC).mono (fun n hn => abs_le.mp (le_of_lt (lt_of_not_ge hn)))
      obtain ⟨u, _, φ, hφ, hu⟩ := isCompact_Icc.tendsto_subseq' hfreq
      have ht := normalized_log_product_eventually_le_of_finite_order_phase hε
        (hN.comp hφ.tendsto_atTop) (hx.comp hφ.tendsto_atTop) hu hs
        (hφ.tendsto_atTop.eventually hpos)
      let q := orderOf (unitPhase s)
      have hq : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hs.orderOf_pos
      have hinv : 0 ≤ (q : ℝ)⁻¹ := by positivity
      have hmul : (q : ℝ)⁻¹ * scaledLogAverage ((q : ℝ)*u) ≤ B :=
        (mul_le_mul_of_nonneg_left (hpotential _) hinv).trans
          (mul_le_of_le_one_left hB (inv_le_one_of_one_le₀ hq))
      obtain ⟨n, hn⟩ := ht.exists
      exact ⟨φ n, hn.trans (add_le_add_left hmul _)⟩
  · have hnr (k : ℕ) : unitPhase ((k + 1 : ℕ)*s) ≠ 1 := by
      rw [← unitPhase_pow]
      intro h
      exact hs (isOfFinOrder_iff_pow_eq_one.mpr ⟨k+1, Nat.succ_pos k, h⟩)
    exact finish (normalized_log_product_eventually_le_of_nonresonance hε hN hx hnr hpos)

theorem normalizedPhaseLog_eventually_le {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (hpotential : ∀ t : ℝ, 0 < t → t < 1 → scaledLogAverage t ≤ B)
    {x : ℕ → ℝ} (hx : ∀ n, x n ∈ Icc 0 1)
    (hpos : ∀ᶠ n in atTop, ∀ j ∈ Finset.range n, (unitPhase (x n))^(j+1) ≠ 1) :
    ∀ᶠ n in atTop, normalizedPhaseLog n (x n) ≤ B+ε := by
  by_contra h
  obtain ⟨ψ, hψ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  obtain ⟨s, _, φ, hφ, hs⟩ := isCompact_Icc.tendsto_subseq (x := x ∘ ψ) (fun n => hx (ψ n))
  let N := ψ ∘ φ
  have hN : Tendsto N atTop atTop := hψ.tendsto_atTop.comp hφ.tendsto_atTop
  obtain ⟨n, hn⟩ := phase_product_small_somewhere hB hε
    (scaledLogAverage_le_of_unit_interval hB hpotential) hN hs (hN.eventually hpos)
  exact hbad (φ n) hn


end EulerProductGrowth

namespace EulerProductGrowth

open Filter Polynomial Set
open scoped BigOperators Interval Topology

private theorem circleMaximum_attained_phase (n : ℕ) :
    ∃ x ∈ Icc (0 : ℝ) 1, unitCircleMaximum n =
      ‖∏ j ∈ Finset.range n, (1-(unitPhase x)^(j+1))‖ := by
  let f (θ : ℝ) := ‖(complexEulerPolynomial n).eval (circleMap 0 1 θ)‖
  have hc : Continuous f := by unfold f circleMap; fun_prop
  obtain ⟨θ, hθ, hM⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr Real.two_pi_pos.le) hc.continuousOn
  have hmax : unitCircleMaximum n = f θ := by
    apply le_antisymm _ (eval_norm_le_circleMaximum n hθ)
    change sSup (f '' Icc 0 (2 * Real.pi)) ≤ f θ
    apply csSup_le ((nonempty_Icc.mpr Real.two_pi_pos.le).image f)
    rintro y ⟨t, ht, rfl⟩
    exact hM ht
  let x := θ / (2*Real.pi)
  refine ⟨x, ⟨div_nonneg hθ.1 Real.two_pi_pos.le, (div_le_one Real.two_pi_pos).mpr hθ.2⟩, ?_⟩
  have hcirc : circleMap 0 1 θ = unitPhase x := by
    unfold circleMap unitPhase x
    simp only [Complex.ofReal_one, one_mul, zero_add]
    congr 1
    rw [show 2 * Real.pi * (θ / (2 * Real.pi)) = θ by field_simp]
    exact mul_comm _ _
  have hs : Finset.Icc 1 n = Finset.Ico 1 (n+1) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hmax]
  dsimp only [f]
  rw [hcirc, complexEulerPolynomial_eval, hs, Finset.prod_Ico_eq_prod_range,
    Nat.add_sub_cancel]
  simp only [Nat.add_comm 1]

private theorem circleMaximum_pos (n : ℕ) : 0 < unitCircleMaximum n :=
  (Nat.cast_pos.mpr (a_positive n)).trans_le (a_le_circleMaximum n)

theorem circleMaximum_eventually_le_exp_of_bound {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (hpotential : ∀ t : ℝ, 0 < t → t < 1 → scaledLogAverage t ≤ B) :
    ∀ᶠ n : ℕ in atTop, (unitCircleMaximum n)^((1:ℝ)/n) ≤ Real.exp (B+ε) := by
  choose x hx hm using circleMaximum_attained_phase
  have hpos (n j : ℕ) (hj : j ∈ Finset.range n) : (unitPhase (x n))^(j+1) ≠ 1 := by
    intro he
    have hp : (∏ j ∈ Finset.range n, (1-(unitPhase (x n))^(j+1))) = 0 :=
      Finset.prod_eq_zero hj (sub_eq_zero.mpr he.symm)
    have H := hm n
    rw [hp, norm_zero] at H
    exact (circleMaximum_pos n).ne' H
  filter_upwards [normalizedPhaseLog_eventually_le hB hε hpotential hx (Eventually.of_forall hpos)]
    with n hn
  have heq : (unitCircleMaximum n)^((1:ℝ)/n) = Real.exp (normalizedPhaseLog n (x n)) := by
    rw [Real.rpow_def_of_pos (circleMaximum_pos n), normalizedPhaseLog, ← hm n, one_div, mul_comm]
  rw [heq]
  exact Real.exp_le_exp.mpr hn

theorem circleMaximum_tendsto_exp_of_maximizer {t B : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hB : 0 ≤ B) (htB : scaledLogAverage t = B)
    (hpotential : ∀ s : ℝ, 0 < s → s < 1 → scaledLogAverage s ≤ B) :
    Tendsto (fun n : ℕ => (unitCircleMaximum n)^((1:ℝ)/n)) atTop (𝓝 (Real.exp B)) := by
  apply tendsto_order.mpr
  constructor
  · intro y hy
    by_cases hy' : 0 < y
    · have hgap : 0 < B - Real.log y := sub_pos.mpr ((Real.log_lt_iff_lt_exp hy').mpr hy)
      have hlow := circleMaximum_eventually_ge_exp_slope ht ht' (half_pos hgap)
      rw [← scaledLogAverage_eq ht.ne', htB] at hlow
      filter_upwards [hlow] with n hn
      exact ((Real.log_lt_iff_lt_exp hy').mp (by linarith : Real.log y < B-(B-Real.log y)/2)).trans_le hn
    · exact Eventually.of_forall fun n =>
        (le_of_not_gt hy').trans_lt (Real.rpow_pos_of_pos (circleMaximum_pos n) _)
  · intro y hy
    have hy' : 0 < y := (Real.exp_pos B).trans hy
    have hgap : 0 < Real.log y - B := sub_pos.mpr ((Real.lt_log_iff_exp_lt hy').mpr hy)
    filter_upwards [circleMaximum_eventually_le_exp_of_bound hB (half_pos hgap) hpotential] with n hn
    exact hn.trans_lt ((Real.lt_log_iff_exp_lt hy').mp (by linarith : B+(Real.log y-B)/2 < Real.log y))


end EulerProductGrowth

namespace EulerProductGrowth

open MeasureTheory Set
open scoped Interval Topology

private theorem sin_pi_mul_pos {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    0 < Real.sin (Real.pi*t) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht)
    (by simpa using mul_lt_mul_of_pos_left ht' Real.pi_pos)

private theorem logSine_strictMonoOn_half : StrictMonoOn logSine (Ioc 0 (1/2 : ℝ)) := by
  intro x hx y hy hxy
  have hang (t : ℝ) (ht : t ∈ Ioc 0 (1/2 : ℝ)) :
      Real.pi*t ∈ Icc (-(Real.pi/2)) (Real.pi/2) := by
    refine ⟨(by linarith [Real.pi_pos] : -(Real.pi/2) ≤ 0).trans
      (mul_nonneg Real.pi_pos.le ht.1.le), ?_⟩
    simpa only [mul_one_div, mul_one] using mul_le_mul_of_nonneg_left ht.2 Real.pi_pos.le
  have h := Real.strictMonoOn_sin (hang x hx) (hang y hy) (mul_lt_mul_of_pos_left hxy Real.pi_pos)
  exact Real.log_lt_log (mul_pos two_pos (sin_pi_mul_pos hx.1 (hx.2.trans_lt (by norm_num))))
    (mul_lt_mul_of_pos_left h two_pos)

private theorem logSine_strictAntiOn_secondHalf : StrictAntiOn logSine (Ico (1/2 : ℝ) 1) := by
  intro x hx y hy hxy
  rw [← logSine_reflect x, ← logSine_reflect y]
  apply logSine_strictMonoOn_half
  · constructor <;> linarith [hy.1, hy.2]
  · constructor <;> linarith [hx.1, hx.2]
  · linarith

theorem scaledLogAverage_nonpos_of_small {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) :
    scaledLogAverage t ≤ 0 := by
  rw [scaledLogAverage_eq ht.ne']
  apply mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.le)
  by_cases hf : 0 ≤ logSine t
  · have hrem : 0 ≤ ∫ x in t..(1/2), logSine x := by
      have hm := intervalIntegral.integral_mono_on (μ := volume) ht'
        (f := fun _ => 0) intervalIntegrable_const (logSine_integrable t (1/2))
        (fun x hx => hf.trans (logSine_strictMonoOn_half.monotoneOn ⟨ht, ht'⟩
          ⟨ht.trans_le hx.1, hx.2⟩ hx.1))
      simpa using hm
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (logSine_integrable 0 t) (logSine_integrable t (1/2))
    rw [integral_logSine_half] at hadd
    linarith
  · have hm := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) ht.le
      (g := fun _ => 0) (logSine_integrable 0 t) intervalIntegrable_const
      (fun x hx => (logSine_strictMonoOn_half.monotoneOn
        ⟨hx.1, hx.2.le.trans ht'⟩ ⟨ht, ht'⟩ hx.2.le).trans (le_of_not_ge hf))
    simpa using hm

noncomputable def potentialDerivativeNumerator (t : ℝ) : ℝ :=
  t * logSine t - ∫ x in (0 : ℝ)..t, logSine x

theorem potentialDerivativeNumerator_strictAntiOn :
    StrictAntiOn potentialDerivativeNumerator (Ico (1/2 : ℝ) 1) := by
  intro x hx y hy hxy
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hxy.le
    (f := fun _ => logSine y) intervalIntegrable_const (logSine_integrable x y)
    (fun z hz => logSine_strictAntiOn_secondHalf.antitoneOn
      ⟨hx.1.trans hz.1, hz.2.trans_lt hy.2⟩ hy hz.2)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hd := intervalIntegral.integral_add_adjacent_intervals
    (logSine_integrable 0 x) (logSine_integrable x y)
  have hneg := mul_lt_mul_of_pos_left (logSine_strictAntiOn_secondHalf hx hy hxy)
    (by linarith [hx.1] : 0 < x)
  unfold potentialDerivativeNumerator
  linarith

theorem exists_potential_stationary_between {a b : ℝ} (ha : 1/2 ≤ a) (hab : a < b)
    (hb : b < 1)
    (hleft : 0 < potentialDerivativeNumerator a) (hright : potentialDerivativeNumerator b < 0) :
    ∃ t ∈ Ioo a b, potentialDerivativeNumerator t = 0 := by
  have hcont : ContinuousOn potentialDerivativeNumerator (Icc a b) := by
    apply ContinuousOn.sub _ (intervalIntegral.continuous_primitive logSine_integrable 0).continuousOn
    apply continuous_id.continuousOn.mul
    intro t ht
    have hs : 0 < Real.sin (Real.pi*t) := sin_pi_mul_pos
      (by linarith [ht.1]) (ht.2.trans_lt hb)
    have h : Continuous (fun x : ℝ => 2 * Real.sin (Real.pi*x)) := by fun_prop
    exact (h.continuousAt.log (mul_pos two_pos hs).ne').continuousWithinAt
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' hab.le hcont ⟨hright.le, hleft.le⟩
  refine ⟨t, ⟨ht.1.lt_of_ne' ?_, ht.2.lt_of_ne ?_⟩, he⟩
  · rintro rfl
    exact hleft.ne' he
  · rintro rfl
    exact hright.ne he

theorem scaledLogAverage_eq_logSine_of_stationary {t : ℝ} (ht : 0 < t)
    (h : potentialDerivativeNumerator t = 0) : scaledLogAverage t = logSine t := by
  rw [scaledLogAverage_eq ht.ne', ← sub_eq_zero.mp h, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]

theorem scaledLogAverage_le_of_stationary {t : ℝ} (ht : 1/2 ≤ t) (ht' : t < 1)
    (hnonneg : 0 ≤ logSine t) (h : potentialDerivativeNumerator t = 0)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) : scaledLogAverage s ≤ scaledLogAverage t := by
  rw [scaledLogAverage_eq_logSine_of_stationary (by linarith) h]
  by_cases hsmall : s ≤ 1/2
  · exact (scaledLogAverage_nonpos_of_small hs hsmall).trans hnonneg
  have hIt : (∫ x in (0 : ℝ)..t, logSine x) = t * logSine t := (sub_eq_zero.mp h).symm
  rw [scaledLogAverage_eq hs.ne', inv_mul_eq_div, div_le_iff₀ hs]
  by_cases hst : s ≤ t
  · have hmono := intervalIntegral.integral_mono_on (μ := volume) hst
      (f := fun _ => logSine t) intervalIntegrable_const (logSine_integrable s t)
      (fun x hx => logSine_strictAntiOn_secondHalf.antitoneOn
        ⟨(le_of_not_ge hsmall).trans hx.1, hx.2.trans_lt ht'⟩ ⟨ht, ht'⟩ hx.2)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (logSine_integrable 0 s) (logSine_integrable s t)
    rw [hIt] at hadd
    linarith
  · have hts := le_of_not_ge hst
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hts
      (g := fun _ => logSine t) (logSine_integrable t s) intervalIntegrable_const
      (fun x hx => logSine_strictAntiOn_secondHalf.antitoneOn
        ⟨ht, ht'⟩ ⟨ht.trans hx.1, hx.2.trans_lt hs'⟩ hx.1)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (logSine_integrable 0 t) (logSine_integrable t s)
    rw [hIt] at hadd
    linarith


end EulerProductGrowth

namespace EulerProductGrowth

open MeasureTheory
open scoped BigOperators Interval

theorem potentialDerivativeNumerator_eq_smooth {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    let u := 1-t
    potentialDerivativeNumerator t =
      t * smoothLogSine u 1 - u + u * ∫ x in (0 : ℝ)..1, smoothLogSine u x := by
  dsimp only
  let u := 1-t
  have hu : 0 < u := sub_pos.mpr ht'
  have hu' : u < 1 := sub_lt_self _ ht
  have hreflect : (∫ x in t..(1 : ℝ), logSine x) = (∫ x in (0 : ℝ)..u, logSine x) := by
    simpa only [logSine_reflect, sub_zero, u, sub_sub_cancel] using
      (intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := u) logSine 1).symm
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (logSine_integrable 0 t) (logSine_integrable t 1)
  rw [integral_logSine_period, hreflect] at hadd
  have hscale := scaled_integral_logSine hu hu'
  have hI : (∫ x in (0 : ℝ)..u, logSine x) =
      u * (-1 + ∫ x in (0 : ℝ)..1, smoothLogSine u x) := by
    simpa only [← mul_assoc, mul_inv_cancel₀ hu.ne', one_mul] using
      congrArg (u * ·) hscale
  have hfun : logSine t = smoothLogSine u 1 := by
    simpa only [mul_one, Real.log_one, zero_add, u, logSine_reflect] using
      logSine_eq_log_add_smooth hu hu' (x := 1) zero_lt_one le_rfl
  change potentialDerivativeNumerator t =
    t * smoothLogSine u 1 - u + u * ∫ x in (0 : ℝ)..1, smoothLogSine u x
  rw [potentialDerivativeNumerator, hfun]
  linarith


theorem log_atanh_bounds {a : ℝ} (ha : 1 ≤ a) (n : ℕ) :
    let z := (a-1)/(a+1)
    let s := 2 * ∑ j ∈ Finset.range n, z^(2*j+1) / (2*(j:ℝ)+1)
    s ≤ Real.log a ∧ Real.log a ≤ s + 2*z^(2*n+1)/(1-z^2) := by
  let z := (a-1)/(a+1)
  have hp : 0 < a+1 := by linarith
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr ha) hp.le
  have hz' : z < 1 := (div_lt_one hp).mpr (by linarith)
  have he : (1+z)/(1-z) = a := by
    apply (div_eq_iff (sub_pos.mpr hz').ne').mpr
    change 1 + (a-1)/(a+1) = a * (1 - (a-1)/(a+1))
    field_simp [hp.ne'] <;> ring
  have hlo := Real.sum_range_le_log_div hz hz' n
  have hhi := Real.log_div_le_sum_range_add hz hz' n
  rw [he] at hlo hhi
  let s := 2 * ∑ j ∈ Finset.range n, z^(2*j+1) / (2*(j:ℝ)+1)
  change s ≤ Real.log a ∧ Real.log a ≤ s + 2*z^(2*n+1)/(1-z^2)
  dsimp only [s]
  constructor
  · linarith only [hlo]
  · rw [mul_div_assoc]
    linarith only [hhi]


noncomputable def logDeficitPolynomial (d : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 5, d^(j+1) / ((j : ℝ)+1)

theorem logDeficitPolynomial_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    logDeficitPolynomial a ≤ logDeficitPolynomial b := by
  apply Finset.sum_le_sum
  intro k _
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ ha hab _) (by positivity)

theorem log_one_sub_deficit_bounds {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1/12) :
    -logDeficitPolynomial d - 1/2000000 ≤ Real.log (1-d) ∧
      Real.log (1-d) ≤ -logDeficitPolynomial d + 1/2000000 := by
  have h : |d| < 1 := by rw [abs_of_nonneg hd]; linarith
  have hb := Real.abs_log_sub_add_sum_range_le h 5
  rw [abs_of_nonneg hd] at hb
  change |logDeficitPolynomial d + Real.log (1-d)| ≤ d^6/(1-d) at hb
  have hcalc : d^6/(1-d) ≤ 1/2000000 := by
    calc
      _ ≤ ((1/12 : ℝ)^6)/(1-1/12) := by
        exact div_le_div₀ (by positivity) (pow_le_pow_left₀ hd hd' 6) (by norm_num) (by linarith)
      _ ≤ _ := by norm_num
  obtain ⟨hlo,hhi⟩ := abs_le.mp (hb.trans hcalc)
  exact ⟨by linarith, by linarith⟩


end EulerProductGrowth

namespace EulerProductGrowth

open scoped BigOperators

private theorem sinc_partial_bounds {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) (m : ℕ) :
    let f (k : ℕ) : ℝ := x^(2*k) / ((2*k+1).factorial : ℝ)
    (∑ k ∈ Finset.range (2*m), (-1)^k * f k) ≤ Real.sinc x ∧
      Real.sinc x ≤ ∑ k ∈ Finset.range (2*m+1), (-1)^k * f k := by
  let f (k : ℕ) : ℝ := x^(2*k) / ((2*k+1).factorial : ℝ)
  have ha : Antitone f := by
    intro k l hkl
    unfold f
    have hexp : 2*k ≤ 2*l := Nat.mul_le_mul_left 2 hkl
    have hpow : x^(2*l) ≤ x^(2*k) := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hexp
      rw [hd, pow_add]
      exact mul_le_of_le_one_right (pow_nonneg hx.le _) (pow_le_one₀ hx.le hx')
    have hfac : (((2*k+1).factorial : ℕ) : ℝ) ≤ ((2*l+1).factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (Nat.add_le_add_right hexp 1))
    gcongr
  have hsum : HasSum (fun k : ℕ => (-1)^k * f k) (Real.sinc x) := by
    rw [Real.sinc_of_ne_zero hx.ne']
    refine ((Real.hasSum_sin x).div_const x).congr_fun fun k => ?_
    simp only [f, pow_succ x]
    field_simp
  exact ⟨ha.alternating_series_le_tendsto hsum.tendsto_sum_nat m,
    ha.tendsto_le_alternating_series hsum.tendsto_sum_nat m⟩

theorem sinc_bounds {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    1-x^2/6 ≤ Real.sinc x ∧ Real.sinc x ≤ 1 ∧
    1-x^2/6+x^4/120-x^6/5040 ≤ Real.sinc x ∧
    Real.sinc x ≤ 1-x^2/6+x^4/120-x^6/5040+x^8/362880 := by
  rcases hx.eq_or_lt with rfl | hx
  · norm_num
  have h0 := (sinc_partial_bounds hx hx' 0).2
  have h1 := (sinc_partial_bounds hx hx' 1).1
  have h2 := sinc_partial_bounds hx hx' 2
  norm_num [Finset.sum_range_succ, Nat.factorial, add_comm, add_left_comm, add_assoc] at h0 h1 h2
  exact ⟨by linarith, by linarith, by linarith [h2.1], by linarith [h2.2]⟩


end EulerProductGrowth

namespace EulerProductGrowth

open Set

noncomputable def sincDeficitLower (a b x : ℝ) : ℝ :=
  a^2/6*x^2 - b^4/120*x^4 + a^6/5040*x^6 - b^8/362880*x^8

noncomputable def sincDeficitUpper (a b x : ℝ) : ℝ :=
  b^2/6*x^2 - a^4/120*x^4 + b^6/5040*x^6

theorem sinc_deficit_bracket {a A b x : ℝ} (ha : 0 ≤ a) (haA : a ≤ A) (hAb : A ≤ b)
    (hb : b ≤ 1) (hx : x ∈ Icc 0 1) :
    sincDeficitLower a b x ≤ 1-Real.sinc (A*x) ∧
      1-Real.sinc (A*x) ≤ sincDeficitUpper a b x := by
  have hax : 0 ≤ a*x := mul_nonneg ha hx.1
  have hAx : 0 ≤ A*x := mul_nonneg (ha.trans haA) hx.1
  have hall : a*x ≤ A*x := mul_le_mul_of_nonneg_right haA hx.1
  have hahu : A*x ≤ b*x := mul_le_mul_of_nonneg_right hAb hx.1
  obtain ⟨_, _, hl, hh⟩ := sinc_bounds hAx
    (hahu.trans ((mul_le_of_le_one_right (ha.trans (haA.trans hAb)) hx.2).trans hb))
  have l2 := pow_le_pow_left₀ hax hall 2
  have l4 := pow_le_pow_left₀ hax hall 4
  have l6 := pow_le_pow_left₀ hax hall 6
  have u2 := pow_le_pow_left₀ hAx hahu 2
  have u4 := pow_le_pow_left₀ hAx hahu 4
  have u6 := pow_le_pow_left₀ hAx hahu 6
  have u8 := pow_le_pow_left₀ hAx hahu 8
  simp only [mul_pow] at hl hh l2 l4 l6 u2 u4 u6 u8
  constructor
  · unfold sincDeficitLower
    nlinarith only [hh, l2, u4, l6, u8]
  · unfold sincDeficitUpper
    nlinarith only [hl, u2, l4, u6]

private theorem sincDeficitLower_nonneg {a b x : ℝ} (hx : x ∈ Icc 0 1)
    (h₂ : b^4/120 ≤ a^2/6) (h₆ : b^8/362880 ≤ a^6/5040) :
    0 ≤ sincDeficitLower a b x := by
  have hx' := pow_le_one₀ hx.1 hx.2 (n := 2)
  have h1 := sub_nonneg.mpr
    ((mul_le_of_le_one_right (by positivity : 0 ≤ b^4/120) hx').trans h₂)
  have h2 := sub_nonneg.mpr
    ((mul_le_of_le_one_right (by positivity : 0 ≤ b^8/362880) hx').trans h₆)
  unfold sincDeficitLower
  calc
    0 ≤ x^2*(a^2/6-b^4/120*x^2) + x^6*(a^6/5040-b^8/362880*x^2) := by positivity
    _ = _ := by ring

theorem smoothLogSine_bracket {u a b l h x : ℝ} (ha : 0 < a)
    (haA : a ≤ Real.pi*u) (hAb : Real.pi*u ≤ b) (hb : b ≤ 7/10)
    (h₂ : b^4/120 ≤ a^2/6) (h₆ : b^8/362880 ≤ a^6/5040)
    (hl : l ≤ Real.log (2*a)) (hh : Real.log (2*b) ≤ h) (hx : x ∈ Icc 0 1) :
    l - logDeficitPolynomial (sincDeficitUpper a b x) - 1/2000000 ≤ smoothLogSine u x ∧
      smoothLogSine u x ≤ h - logDeficitPolynomial (sincDeficitLower a b x) + 1/2000000 := by
  let A := Real.pi*u
  have hA : 0 < A := ha.trans_le haA
  have hz : 0 ≤ A*x := mul_nonneg hA.le hx.1
  have hz' : A*x ≤ 7/10 := (mul_le_of_le_one_right hA.le hx.2).trans (hAb.trans hb)
  let d := 1-Real.sinc (A*x)
  have ⟨hs₀, hs₁, _, _⟩ := sinc_bounds hz (hz'.trans (by norm_num))
  have hd₀ : 0 ≤ d := sub_nonneg.mpr hs₁
  have hd₁ : d ≤ 1/12 := by
    have hz2 := pow_le_pow_left₀ hz hz' 2
    dsimp only [d]
    linarith
  have ⟨hlo, hhi⟩ := sinc_deficit_bracket ha.le haA hAb (hb.trans (by norm_num)) hx
  change sincDeficitLower a b x ≤ d at hlo
  change d ≤ sincDeficitUpper a b x at hhi
  have hlog := log_one_sub_deficit_bounds hd₀ hd₁
  have hTdL := logDeficitPolynomial_mono (sincDeficitLower_nonneg hx h₂ h₆) hlo
  have hTdH := logDeficitPolynomial_mono hd₀ hhi
  have hspos : 0 < Real.sinc (A*x) := by dsimp only [d] at hd₁; linarith
  have heq : smoothLogSine u x = Real.log (2*A) + Real.log (1-d) := by
    change Real.log (2*A*Real.sinc (A*x)) = _
    rw [show 1-d = Real.sinc (A*x) by dsimp only [d]; ring,
      Real.log_mul (mul_pos two_pos hA).ne' hspos.ne']
  have hLa : l ≤ Real.log (2*A) := hl.trans
    (Real.log_le_log (mul_pos two_pos ha) (mul_le_mul_of_nonneg_left haA two_pos.le))
  have hLb : Real.log (2*A) ≤ h :=
    (Real.log_le_log (mul_pos two_pos hA) (mul_le_mul_of_nonneg_left hAb two_pos.le)).trans hh
  rw [heq]
  exact ⟨by linarith [hlog.1], by linarith [hlog.2]⟩


end EulerProductGrowth

namespace EulerProductGrowth

open MeasureTheory Set
open scoped BigOperators Interval

theorem integral_even_power_sum (m : ℕ) (c : ℕ → ℝ) :
    (∫ x in (0 : ℝ)..1, ∑ j ∈ Finset.range m, c j * x^(2*j)) =
      ∑ j ∈ Finset.range m, c j / (2*(j : ℝ)+1) := by
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    ((continuous_pow (2*i)).const_mul (c i)).intervalIntegrable 0 1)]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp [Nat.cast_mul, div_eq_mul_inv]

theorem potentialDerivativeNumerator_lower_of_smooth_bound {t K : ℝ} (ht : 0 < t) (ht' : t < 1)
    {g : ℝ → ℝ} (hg : Continuous g)
    (hbound : ∀ x ∈ Icc (0 : ℝ) 1, g x ≤ smoothLogSine (1-t) x)
    (h : K ≤ t*g 1 - (1-t) + (1-t) * ∫ x in (0 : ℝ)..1, g x) :
    K ≤ potentialDerivativeNumerator t := by
  have hu := sub_pos.mpr ht'
  have hu' : 1-t < 1 := sub_lt_self _ ht
  have hi := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0:ℝ) ≤ 1)
    (hg.intervalIntegrable 0 1)
    ((smoothLogSine_continuousOn hu hu').intervalIntegrable_of_Icc zero_le_one) hbound
  have h₁ := mul_le_mul_of_nonneg_left (hbound 1 ⟨zero_le_one, le_rfl⟩) ht.le
  have h₂ := mul_le_mul_of_nonneg_left hi hu.le
  rw [potentialDerivativeNumerator_eq_smooth ht ht']
  linarith

theorem potentialDerivativeNumerator_upper_of_smooth_bound {t K : ℝ} (ht : 0 < t) (ht' : t < 1)
    {g : ℝ → ℝ} (hg : Continuous g)
    (hbound : ∀ x ∈ Icc (0 : ℝ) 1, smoothLogSine (1-t) x ≤ g x)
    (h : t*g 1 - (1-t) + (1-t) * ∫ x in (0 : ℝ)..1, g x ≤ K) :
    potentialDerivativeNumerator t ≤ K := by
  have hu := sub_pos.mpr ht'
  have hu' : 1-t < 1 := sub_lt_self _ ht
  have hi := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0:ℝ) ≤ 1)
    ((smoothLogSine_continuousOn hu hu').intervalIntegrable_of_Icc zero_le_one)
    (hg.intervalIntegrable 0 1) hbound
  have h₁ := mul_le_mul_of_nonneg_left (hbound 1 ⟨zero_le_one, le_rfl⟩) ht.le
  have h₂ := mul_le_mul_of_nonneg_left hi hu.le
  rw [potentialDerivativeNumerator_eq_smooth ht ht']
  linarith


end EulerProductGrowth

namespace EulerProductGrowth

open scoped BigOperators Interval

noncomputable def upperRoundedDeficit (x : ℝ) : ℝ :=
  (0.07170462660 : ℝ)*x^2 + (-0.00154246407 : ℝ)*x^4 + (0.00001580028 : ℝ)*x^6

/-- Coefficients of the fifth-order log polynomial in the variable `x²`. -/
private noncomputable def upperWeights (j : ℕ) : ℝ :=
  ([0,
    (358523133 / 5000000000),
    (51415633396135689 / 50000000000000000000),
    (3511190899151238187797879 / 125000000000000000000000000000),
    (2501956042413237439575758099504721 / 2500000000000000000000000000000000000000),
    (592365359094928237981953426206493571210893 / 15625000000000000000000000000000000000000000000000),
    (-1324698088968172617069635556780047318787447 / 62500000000000000000000000000000000000000000000000),
    (992756295625249341839323488872908832125293 / 625000000000000000000000000000000000000000000000000),
    (-782943322042658391824817015543410474192607 / 12500000000000000000000000000000000000000000000000000),
    (805074388879058670368983768022599899396093 / 500000000000000000000000000000000000000000000000000000),
    (-1454134769212026484647309869761528347845607 / 50000000000000000000000000000000000000000000000000000000),
    (948639496656644487871670023783834958847 / 2500000000000000000000000000000000000000000000000000000),
    (-1113074440482434573271990380693095287 / 312500000000000000000000000000000000000000000000000000),
    (1815510486452268360356860313187927 / 78125000000000000000000000000000000000000000000000000),
    (-3755209959436091944907605203207 / 39062500000000000000000000000000000000000000000000000),
    (9616653310096048920491991807 / 48828125000000000000000000000000000000000000000000000)] : List ℝ).getD j 0

set_option maxHeartbeats 4000000 in
private theorem upperWeights_spec (x : ℝ) :
    logDeficitPolynomial (upperRoundedDeficit x) =
      ∑ j ∈ Finset.range 16, upperWeights j * x^(2*j) := by
  norm_num [logDeficitPolynomial, upperRoundedDeficit, Finset.sum_range_succ, upperWeights]
  ring

theorem upperRoundedDeficit_endpoint :
    logDeficitPolynomial (upperRoundedDeficit 1) ≤ 0.07276205 := by
  rw [upperWeights_spec]
  norm_num [Finset.sum_range_succ, upperWeights]

theorem upperRoundedDeficit_integral :
    (∫ x in (0 : ℝ)..1, logDeficitPolynomial (upperRoundedDeficit x)) ≤ 0.02411134 := by
  simp_rw [upperWeights_spec]
  rw [integral_even_power_sum]
  norm_num [Finset.sum_range_succ, upperWeights]


noncomputable def lowerRoundedDeficit (x : ℝ) : ℝ :=
  (0.07169496502 : ℝ)*x^2 + (-0.00154205237 : ℝ)*x^4 + (0.00001579389 : ℝ)*x^6 + (-0.00000009437 : ℝ)*x^8

/-- Coefficients of the fifth-order log polynomial in the variable `x²`. -/
private noncomputable def lowerWeights (j : ℕ) : ℝ :=
  ([0,
    (3584748251 / 50000000000),
    (5140158173047559001 / 5000000000000000000000),
    (10529207929925830293654057251 / 375000000000000000000000000000000),
    (22646466923158103254381992204576118001 / 25000000000000000000000000000000000000000000),
    (48623964855879387170043653531199286025454366251 / 1562500000000000000000000000000000000000000000000000000),
    (-40345544102702060237399832981994711620152513711 / 1875000000000000000000000000000000000000000000000000000),
    (122774777880994555656952515202271861003235351 / 78125000000000000000000000000000000000000000000000000),
    (-79064132482477168544262173211803924422462699 / 1250000000000000000000000000000000000000000000000000000),
    (70268295157004050383645591484231013416443 / 40000000000000000000000000000000000000000000000000000),
    (-1839776768656637729366815238840730911755117 / 50000000000000000000000000000000000000000000000000000000),
    (6079580373149278946846579444129212165329 / 10000000000000000000000000000000000000000000000000000000),
    (-48707179540823121926170652581969106641 / 6000000000000000000000000000000000000000000000000000000),
    (110818855369620601471802531312928389 / 1250000000000000000000000000000000000000000000000000000),
    (-1588735851165068288283208251832673 / 2000000000000000000000000000000000000000000000000000000),
    (290533559316943555532991619008419 / 50000000000000000000000000000000000000000000000000000000),
    (-68419643208616329340451192889 / 2000000000000000000000000000000000000000000000000000000),
    (78866611261697179108121213 / 500000000000000000000000000000000000000000000000000000),
    (-5415881167868395271815583 / 10000000000000000000000000000000000000000000000000000000),
    (12526361160580316066829 / 10000000000000000000000000000000000000000000000000000000),
    (-74846203356105710957 / 50000000000000000000000000000000000000000000000000000000)] : List ℝ).getD j 0

set_option maxHeartbeats 4000000 in
private theorem lowerWeights_spec (x : ℝ) :
    logDeficitPolynomial (lowerRoundedDeficit x) =
      ∑ j ∈ Finset.range 21, lowerWeights j * x^(2*j) := by
  norm_num [logDeficitPolynomial, lowerRoundedDeficit, Finset.sum_range_succ, lowerWeights]
  ring

theorem lowerRoundedDeficit_endpoint :
    logDeficitPolynomial (lowerRoundedDeficit 1) ≥ 0.07275199 := by
  rw [lowerWeights_spec]
  norm_num [Finset.sum_range_succ, lowerWeights]

theorem lowerRoundedDeficit_integral :
    (∫ x in (0 : ℝ)..1, logDeficitPolynomial (lowerRoundedDeficit x)) ≥ 0.02410804 := by
  simp_rw [lowerWeights_spec]
  rw [integral_even_power_sum]
  norm_num [Finset.sum_range_succ, lowerWeights]


end EulerProductGrowth

namespace EulerProductGrowth

open MeasureTheory Set
open scoped BigOperators Interval

noncomputable def leftSlope : ℝ := 0.791215
noncomputable def rightSlope : ℝ := 0.791229
private noncomputable def angleLower (t : ℝ) : ℝ := 3.141592*(1-t)
private noncomputable def angleUpper (t : ℝ) : ℝ := 3.141593*(1-t)

private theorem angleLower_le (t : ℝ) (ht : t ≤ 1) : angleLower t ≤ Real.pi*(1-t) :=
  mul_le_mul_of_nonneg_right Real.pi_gt_d6.le (sub_nonneg.mpr ht)

private theorem le_angleUpper (t : ℝ) (ht : t ≤ 1) : Real.pi*(1-t) ≤ angleUpper t :=
  mul_le_mul_of_nonneg_right Real.pi_lt_d6.le (sub_nonneg.mpr ht)

private theorem log_at_left_lower : 0.2714265936 ≤ Real.log (2*angleLower leftSlope) := by
  refine le_trans ?_ (log_atanh_bounds (a := 2*angleLower leftSlope) (by
    norm_num [angleLower, leftSlope]) 5).1
  norm_num [angleLower, leftSlope, Finset.sum_range_succ]

private theorem log_at_right_upper : Real.log (2*angleUpper rightSlope) ≤ 0.2713598557 := by
  refine (log_atanh_bounds (a := 2*angleUpper rightSlope) (by
    norm_num [angleUpper, rightSlope]) 5).2.trans ?_
  norm_num [angleUpper, rightSlope, Finset.sum_range_succ]

private theorem left_upper_rounded {x : ℝ} (hx : x ∈ Icc 0 1) :
    sincDeficitUpper (angleLower leftSlope) (angleUpper leftSlope) x ≤ upperRoundedDeficit x := by
  unfold sincDeficitUpper upperRoundedDeficit
  norm_num [angleLower, angleUpper, leftSlope]
  nlinarith only [pow_nonneg hx.1 2, pow_nonneg hx.1 4, pow_nonneg hx.1 6]

private theorem right_lower_rounded {x : ℝ} (hx : x ∈ Icc 0 1) :
    lowerRoundedDeficit x ≤ sincDeficitLower (angleLower rightSlope) (angleUpper rightSlope) x := by
  unfold sincDeficitLower lowerRoundedDeficit
  norm_num [angleLower, angleUpper, rightSlope]
  nlinarith only [pow_nonneg hx.1 2, pow_nonneg hx.1 4, pow_nonneg hx.1 6, pow_nonneg hx.1 8]

private theorem lowerRoundedDeficit_nonneg {x : ℝ} (hx : x ∈ Icc 0 1) : 0 ≤ lowerRoundedDeficit x := by
  have hx2 := pow_le_one₀ hx.1 hx.2 (n := 2)
  have h₁ : 0 ≤ (0.07169496502 : ℝ) - 0.00154205237*x^2 := by linarith
  have h₂ : 0 ≤ (0.00001579389 : ℝ) - 0.00000009437*x^2 := by linarith
  calc
    0 ≤ x^2*(0.07169496502 - 0.00154205237*x^2) +
        x^6*(0.00001579389 - 0.00000009437*x^2) := by positivity
    _ = _ := by unfold lowerRoundedDeficit; ring

private theorem leftSmooth_lower {x : ℝ} (hx : x ∈ Icc 0 1) :
    0.2714265936 - 1/2000000 - logDeficitPolynomial (upperRoundedDeficit x) ≤
      smoothLogSine (1-leftSlope) x := by
  have ha : 0 < angleLower leftSlope := by norm_num [angleLower, leftSlope]
  have hb : angleUpper leftSlope ≤ 7/10 := by norm_num [angleUpper, leftSlope]
  have ht : leftSlope ≤ 1 := by norm_num [leftSlope]
  have hLa := angleLower_le leftSlope ht
  have hLb := le_angleUpper leftSlope ht
  have hlog : Real.log (2*angleUpper leftSlope) ≤ 1 :=
    (Real.log_le_sub_one_of_pos (by norm_num [angleUpper, leftSlope])).trans
      (by norm_num [angleUpper, leftSlope])
  have hbound := (smoothLogSine_bracket ha hLa hLb hb
    (by norm_num [angleLower, angleUpper, leftSlope])
    (by norm_num [angleLower, angleUpper, leftSlope]) log_at_left_lower hlog hx).1
  have hs := sinc_bounds (mul_nonneg (ha.le.trans hLa) hx.1)
    ((mul_le_of_le_one_right (ha.le.trans hLa) hx.2).trans (hLb.trans (hb.trans (by norm_num))))
  have hU : 0 ≤ sincDeficitUpper (angleLower leftSlope) (angleUpper leftSlope) x :=
    (sub_nonneg.mpr hs.2.1).trans
      (sinc_deficit_bracket ha.le hLa hLb (hb.trans (by norm_num)) hx).2
  have hpoly := logDeficitPolynomial_mono hU (left_upper_rounded hx)
  linarith only [hbound, hpoly]

private theorem rightSmooth_upper {x : ℝ} (hx : x ∈ Icc 0 1) :
    smoothLogSine (1-rightSlope) x ≤
      0.2713598557 + 1/2000000 - logDeficitPolynomial (lowerRoundedDeficit x) := by
  have hlog : 0 ≤ Real.log (2*angleLower rightSlope) := Real.log_nonneg
    (by norm_num [angleLower, rightSlope])
  have hbound := (smoothLogSine_bracket (a := angleLower rightSlope) (b := angleUpper rightSlope)
    (by norm_num [angleLower, rightSlope]) (angleLower_le rightSlope (by norm_num [rightSlope]))
    (le_angleUpper rightSlope (by norm_num [rightSlope])) (by norm_num [angleUpper, rightSlope])
    (by norm_num [angleLower, angleUpper, rightSlope])
    (by norm_num [angleLower, angleUpper, rightSlope]) hlog log_at_right_upper hx).2
  have hpoly := logDeficitPolynomial_mono (lowerRoundedDeficit_nonneg hx) (right_lower_rounded hx)
  linarith only [hbound, hpoly]

theorem stationary_numerator_left_pos : 0 < potentialDerivativeNumerator leftSlope := by
  refine (show (0 : ℝ) < 0.00003 by norm_num).trans_le ?_
  apply potentialDerivativeNumerator_lower_of_smooth_bound
    (by norm_num [leftSlope]) (by norm_num [leftSlope])
    (g := fun x => 0.2714265936 - 1/2000000 - logDeficitPolynomial (upperRoundedDeficit x))
  · unfold logDeficitPolynomial upperRoundedDeficit
    fun_prop
  · exact fun x hx => leftSmooth_lower hx
  · have hcont : Continuous (fun x => logDeficitPolynomial (upperRoundedDeficit x)) := by
      unfold logDeficitPolynomial upperRoundedDeficit
      fun_prop
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable 0 1),
      intervalIntegral.integral_const, sub_zero, one_smul]
    norm_num [leftSlope] at *
    linarith only [upperRoundedDeficit_endpoint, upperRoundedDeficit_integral]

theorem stationary_numerator_right_neg : potentialDerivativeNumerator rightSlope < 0 := by
  refine lt_of_le_of_lt ?_ (show (-0.000005 : ℝ) < 0 by norm_num)
  apply potentialDerivativeNumerator_upper_of_smooth_bound
    (by norm_num [rightSlope]) (by norm_num [rightSlope])
    (g := fun x => 0.2713598557 + 1/2000000 - logDeficitPolynomial (lowerRoundedDeficit x))
  · unfold logDeficitPolynomial lowerRoundedDeficit
    fun_prop
  · exact fun x hx => rightSmooth_upper hx
  · have hcont : Continuous (fun x => logDeficitPolynomial (lowerRoundedDeficit x)) := by
      unfold logDeficitPolynomial lowerRoundedDeficit
      fun_prop
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable 0 1),
      intervalIntegral.integral_const, sub_zero, one_smul]
    norm_num [rightSlope] at *
    linarith only [lowerRoundedDeficit_endpoint, lowerRoundedDeficit_integral]


private theorem sin_bracket {t : ℝ} (ht : 0 < angleLower t) (ht' : t ≤ 1)
    (hb : angleUpper t ≤ 1)
    (hu : 0 ≤ 1-sincDeficitUpper (angleLower t) (angleUpper t) 1) :
    2*angleLower t*(1-sincDeficitUpper (angleLower t) (angleUpper t) 1) ≤
      2*Real.sin (Real.pi*t) ∧ 2*Real.sin (Real.pi*t) ≤
        2*angleUpper t*(1-sincDeficitLower (angleLower t) (angleUpper t) 1) := by
  let A := Real.pi*(1-t)
  have ha : angleLower t ≤ A := angleLower_le t ht'
  have hA : A ≤ angleUpper t := le_angleUpper t ht'
  have hAp : 0 < A := ht.trans_le ha
  obtain ⟨hL,hU⟩ := sinc_deficit_bracket ht.le ha hA hb (x := 1) ⟨zero_le_one, le_rfl⟩
  rw [mul_one] at hL hU
  have hsin : Real.sin (Real.pi*t) = A * Real.sinc A := by
    rw [Real.sinc_of_ne_zero hAp.ne', mul_div_cancel₀]
    · simp [A, mul_sub, Real.sin_pi_sub]
    · exact hAp.ne'
  have hs : 0 ≤ Real.sinc A := hu.trans (by linarith only [hU])
  rw [hsin, ← mul_assoc]
  exact ⟨mul_le_mul (mul_le_mul_of_nonneg_left ha two_pos.le) (by linarith only [hU])
      hu (by positivity),
    mul_le_mul (mul_le_mul_of_nonneg_left hA two_pos.le) (by linarith only [hL])
      hs (by linarith)⟩

private theorem left_sine_upper : 2*Real.sin (Real.pi*leftSlope) < 1.2198 :=
  (sin_bracket (t := leftSlope) (by norm_num [angleLower, leftSlope]) (by norm_num [leftSlope])
    (by norm_num [angleUpper, leftSlope])
    (by norm_num [angleLower, angleUpper, leftSlope, sincDeficitUpper])).2.trans_lt
    (by norm_num [angleLower, angleUpper, leftSlope, sincDeficitLower])

private theorem right_sine_lower : 1.2197 < 2*Real.sin (Real.pi*rightSlope) :=
  (show (1.2197 : ℝ) < 2*angleLower rightSlope*
      (1-sincDeficitUpper (angleLower rightSlope) (angleUpper rightSlope) 1) by
    norm_num [angleLower, angleUpper, rightSlope, sincDeficitUpper]).trans_le
    (sin_bracket (t := rightSlope) (by norm_num [angleLower, rightSlope]) (by norm_num [rightSlope])
      (by norm_num [angleUpper, rightSlope])
      (by norm_num [angleLower, angleUpper, rightSlope, sincDeficitUpper])).1

private theorem sin_pi_mul_antitone : AntitoneOn (fun t : ℝ => Real.sin (Real.pi*t))
    (Icc (1/2 : ℝ) 1) := by
  intro x hx y hy hxy
  have he (t : ℝ) : Real.sin (Real.pi*t) = Real.sin (Real.pi*(1-t)) := by
    simp [mul_sub, Real.sin_pi_sub]
  change Real.sin (Real.pi*y) ≤ Real.sin (Real.pi*x)
  rw [he x, he y]
  have hmem (t : ℝ) (ht : t ∈ Icc (1/2 : ℝ) 1) :
      Real.pi*(1-t) ∈ Icc (-(Real.pi/2)) (Real.pi/2) := by
    have h0 : 0 ≤ 1-t := sub_nonneg.mpr ht.2
    have h1 : 1-t ≤ 1/2 := by linarith [ht.1]
    refine ⟨(by linarith [Real.pi_pos] : -(Real.pi/2) ≤ 0).trans (mul_nonneg Real.pi_pos.le h0), ?_⟩
    simpa only [mul_one_div, mul_one] using mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
  exact Real.monotoneOn_sin (hmem y hy) (hmem x hx)
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hxy 1) Real.pi_pos.le)

theorem exists_decimal_potential_maximum :
    ∃ t ∈ Ioo (0 : ℝ) 1, 0 ≤ scaledLogAverage t ∧
      Real.exp (scaledLogAverage t) ∈ Ico (1.2197 : ℝ) 1.2198 ∧
      ∀ s : ℝ, 0 < s → s < 1 → scaledLogAverage s ≤ scaledLogAverage t := by
  obtain ⟨t, ht, hstation⟩ := exists_potential_stationary_between
    (a := leftSlope) (b := rightSlope) (by norm_num [leftSlope])
    (by norm_num [leftSlope, rightSlope]) (by norm_num [rightSlope])
    stationary_numerator_left_pos stationary_numerator_right_neg
  have ht₀ : 1/2 ≤ t := (by norm_num [leftSlope] : (1:ℝ)/2 ≤ leftSlope).trans ht.1.le
  have ht₁ : t < 1 := ht.2.trans (by norm_num [rightSlope])
  have hpos : 0 < t := by linarith
  have hl := mul_le_mul_of_nonneg_left
    (sin_pi_mul_antitone ⟨ht₀, ht₁.le⟩ (by norm_num [rightSlope]) ht.2.le)
    (by norm_num : (0:ℝ) ≤ 2)
  have hh := mul_le_mul_of_nonneg_left
    (sin_pi_mul_antitone (by norm_num [leftSlope]) ⟨ht₀, ht₁.le⟩ ht.1.le)
    (by norm_num : (0:ℝ) ≤ 2)
  have hL := right_sine_lower.trans_le hl
  have hU := hh.trans_lt left_sine_upper
  have hnonneg : 0 ≤ logSine t := Real.log_nonneg (by linarith)
  have heq := scaledLogAverage_eq_logSine_of_stationary hpos hstation
  have hgrowth : Real.exp (scaledLogAverage t) = 2*Real.sin (Real.pi*t) := by
    rw [heq, logSine, Real.exp_log (by linarith)]
  have hnonnegG : 0 ≤ scaledLogAverage t := by rwa [heq]
  refine ⟨t, ⟨hpos, ht₁⟩, hnonnegG, ?_, fun s hs hs' =>
    scaledLogAverage_le_of_stationary ht₀ ht₁ hnonneg hstation hs hs'⟩
  rw [hgrowth]
  exact ⟨hL.le, hU⟩


end EulerProductGrowth

theorem OMA.solution : type_of% @OMA.S_oeis_a160089.main := by
  obtain ⟨t, ht, hnonneg, hdecimal, hmax⟩ := EulerProductGrowth.exists_decimal_potential_maximum
  have hCircle := EulerProductGrowth.circleMaximum_tendsto_exp_of_maximizer
    ht.1 ht.2 hnonneg rfl hmax
  exact ⟨⟨_, hdecimal, EulerProductGrowth.tendsto_coeff_roots_of_circleMaximum hCircle⟩,
    EulerProductGrowth.registered_roots_isEquivalent⟩
