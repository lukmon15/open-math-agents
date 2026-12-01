import OMAStatements.S_oeis_a258924
import Mathlib

section

open Finset Filter Topology

namespace SNV
open MeasureTheory

noncomputable def omS (b : ℕ → ℝ) : PowerSeries ℝ := 1 - PowerSeries.mk b
noncomputable def sgS (b : ℕ → ℝ) : PowerSeries ℝ := PowerSeries.mk fun n => if n = 0 then 1 else -(b n) / (5 * n + 1)
noncomputable def X0 : ℝ := Real.pi / (5 * Real.sin (Real.pi / 5))

lemma E2 (b : ℕ → ℝ) (h0 : b 0 = 0) :
    omS b = sgS b + 5 * (PowerSeries.X * PowerSeries.derivative ℝ (sgS b)) := by
  ext k
  rw [map_add, show (5 : PowerSeries ℝ) = PowerSeries.C (5:ℝ) from (map_ofNat PowerSeries.C 5).symm, PowerSeries.coeff_C_mul]
  rcases k with _ | k
  · rw [PowerSeries.coeff_zero_X_mul]
    simp [omS, sgS, h0]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    simp only [omS, sgS, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    rw [if_neg (by omega), if_neg (by omega)]
    push_cast
    have : 5 * ((k:ℝ) + 1) + 1 ≠ 0 := by positivity
    field_simp
    ring

theorem e3 (b : ℕ → ℝ) (h0 : b 0 = 0) (h : omS b ^ 5 + PowerSeries.X * sgS b ^ 5 = 1) :
    5 * (omS b ^ 3 * PowerSeries.derivative ℝ (omS b)) = -(sgS b) ^ 4 := by
  have hd := congrArg (PowerSeries.derivative ℝ) h
  rw [map_add, Derivation.leibniz_pow, Derivation.leibniz, Derivation.leibniz_pow,
    Derivation.map_one_eq_zero] at hd
  rw [PowerSeries.derivative_X] at hd
  have e2 := E2 b h0
  have hom : omS b ≠ 0 := by
    intro h0'
    have := congrArg (PowerSeries.coeff 0) h0'
    simp [omS, h0] at this
  have key : omS b * (5 * (omS b ^ 3 * PowerSeries.derivative ℝ (omS b)) + sgS b ^ 4) = 0 := by
    have : omS b * (5 * (omS b ^ 3 * PowerSeries.derivative ℝ (omS b)) + sgS b ^ 4)
        = 5 * omS b ^ 4 * PowerSeries.derivative ℝ (omS b) + sgS b ^ 4 * omS b := by ring
    rw [this]
    simp only [smul_eq_mul, nsmul_eq_mul] at hd
    norm_num at hd
    linear_combination hd + sgS b ^ 4 * e2
  have := (mul_eq_zero.mp key).resolve_left hom
  linear_combination this

/-! ### positivity -/
open PowerSeries in
def NNle (n : ℕ) (f : PowerSeries ℝ) : Prop := ∀ m ≤ n, 0 ≤ PowerSeries.coeff m f

lemma nn_add {n : ℕ} {f g : PowerSeries ℝ} (hf : NNle n f) (hg : NNle n g) : NNle n (f + g) := by
  intro m hm; rw [map_add]; exact add_nonneg (hf m hm) (hg m hm)

lemma nn_mul {n : ℕ} {f g : PowerSeries ℝ} (hf : NNle n f) (hg : NNle n g) : NNle n (f * g) := by
  intro m hm
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_nonneg
  intro p hp
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  exact mul_nonneg (hf _ (by omega)) (hg _ (by omega))

lemma nn_one (n : ℕ) : NNle n (1 : PowerSeries ℝ) := by
  intro m _; rw [PowerSeries.coeff_one]; split_ifs <;> norm_num

lemma nn_mk {n : ℕ} (c : ℕ → ℝ) (h : ∀ m ≤ n, 0 ≤ c m) : NNle n (PowerSeries.mk c) := by
  intro m hm; rw [PowerSeries.coeff_mk]; exact h m hm

lemma nn_inv_aux (b : ℕ → ℝ) (h0 : b 0 = 0) (n : ℕ) (hb : ∀ m ≤ n, 0 ≤ b m) :
    NNle n (1 - PowerSeries.mk b)⁻¹ := by
  set P := (1 - PowerSeries.mk b)⁻¹ with hPdef
  have hc : PowerSeries.constantCoeff (1 - PowerSeries.mk b) ≠ 0 := by
    simp [h0]
  have hP : (1 - PowerSeries.mk b) * P = 1 := PowerSeries.mul_inv_cancel _ hc
  have hP' : P = 1 + PowerSeries.mk b * P := by linear_combination hP
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rw [hP', map_add, PowerSeries.coeff_mul, PowerSeries.coeff_one]
    refine add_nonneg (by split_ifs <;> norm_num) (Finset.sum_nonneg fun p hp => ?_)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [PowerSeries.coeff_mk]
    by_cases hi : p.1 = 0
    · rw [hi, h0]; simp
    · exact mul_nonneg (hb _ (by omega)) (ih p.2 (by omega) (by omega))

noncomputable def Cs (b : ℕ → ℝ) : PowerSeries ℝ := PowerSeries.mk fun n => b n / (5 * n + 1)

lemma sg_eq (b : ℕ → ℝ) (h0 : b 0 = 0) : sgS b = 1 - Cs b := by
  ext n
  simp only [sgS, Cs, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  rcases n with _ | n
  · simp [h0]
  · rw [if_neg (by omega), if_neg (by omega)]; ring

lemma deriv_B (b : ℕ → ℝ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.derivative ℝ (PowerSeries.mk b)) = b (n + 1) * (n + 1) := by
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk]

lemma Bp_eq (b : ℕ → ℝ) (h0 : b 0 = 0) (h : omS b ^ 5 + PowerSeries.X * sgS b ^ 5 = 1) :
    5 * PowerSeries.derivative ℝ (PowerSeries.mk b) = sgS b ^ 4 * (omS b)⁻¹ ^ 3 := by
  have he := e3 b h0 h
  have hc : PowerSeries.constantCoeff (omS b) ≠ 0 := by simp [omS, h0]
  have hP : omS b * (omS b)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hc
  have hd : PowerSeries.derivative ℝ (omS b) = - PowerSeries.derivative ℝ (PowerSeries.mk b) := by
    unfold omS; rw [map_sub, Derivation.map_one_eq_zero]; ring
  rw [hd] at he
  have h3 : (omS b * (omS b)⁻¹) ^ 3 = 1 := by rw [hP]; ring
  linear_combination (-(omS b)⁻¹ ^ 3) * he + (-5 * PowerSeries.derivative ℝ (PowerSeries.mk b)) * h3

lemma nonneg_step (b : ℕ → ℝ) (h0 : b 0 = 0) (h : omS b ^ 5 + PowerSeries.X * sgS b ^ 5 = 1)
    (n : ℕ) (hb : ∀ m ≤ n, 0 ≤ b m) : 0 ≤ b (n + 1) := by
  have hc : PowerSeries.constantCoeff (omS b) ≠ 0 := by simp [omS, h0]
  have hPm : omS b * (omS b)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hc
  set P := (omS b)⁻¹ with hPdef
  have hPn : NNle n P := nn_inv_aux b h0 n hb
  have hP' : P = 1 + PowerSeries.mk b * P := by unfold omS at hPm; linear_combination hPm
  set B := PowerSeries.mk b with hB
  set C := Cs b with hC
  have hsg := sg_eq b h0
  have hCn : NNle n C := nn_mk _ (fun m hm => div_nonneg (hb m hm) (by positivity))
  have hD1 : NNle n (B - C) := by
    have : B - C = PowerSeries.mk (fun m => b m - b m / (5 * m + 1)) := by
      ext m; simp [hB, hC, Cs]
    rw [this]
    refine nn_mk _ (fun m hm => ?_)
    have := hb m hm
    have h1 : b m / (5 * m + 1) ≤ b m := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
    linarith
  have hD2a : NNle n (B - 2 * C) := by
    have : B - 2 * C = PowerSeries.mk (fun m => b m - 2 * (b m / (5 * m + 1))) := by
      ext m
      rw [map_sub, show (2 : PowerSeries ℝ) = PowerSeries.C (2:ℝ) from (map_ofNat PowerSeries.C 2).symm,
        PowerSeries.coeff_C_mul]
      simp [hB, hC, Cs]
    rw [this]
    refine nn_mk _ (fun m hm => ?_)
    have := hb m hm
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp [h0]
    · have h1 : 2 * (b m / (5 * m + 1)) ≤ b m := by
        have : (1:ℝ) ≤ m := by exact_mod_cast hm0
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
      linarith
  have hD2 : NNle n (B - 2 * C + C * C) := nn_add hD2a (nn_mul hCn hCn)
  have hU : NNle n (1 + (B - C) * P) := nn_add (nn_one n) (nn_mul hD1 hPn)
  have hV : NNle n (1 + (B - 2 * C + C * C) * P) := nn_add (nn_one n) (nn_mul hD2 hPn)
  have hW := nn_mul (nn_mul hV hU) hU
  have eU : 1 + (B - C) * P = (1 - C) * P := by linear_combination (-1 : PowerSeries ℝ) * hP'
  have eV : 1 + (B - 2 * C + C * C) * P = (1 - C) ^ 2 * P := by linear_combination (-1 : PowerSeries ℝ) * hP'
  have eW : (1 + (B - 2 * C + C * C) * P) * (1 + (B - C) * P) * (1 + (B - C) * P) =
      sgS b ^ 4 * P ^ 3 := by rw [eU, eV, hsg]; ring
  rw [eW, ← Bp_eq b h0 h] at hW
  have := hW n le_rfl
  rw [show (5 : PowerSeries ℝ) = PowerSeries.C (5:ℝ) from (map_ofNat PowerSeries.C 5).symm,
    PowerSeries.coeff_C_mul, deriv_B] at this
  have hn1 : (0:ℝ) < (n:ℝ) + 1 := by positivity
  by_contra hneg
  push Not at hneg
  nlinarith [mul_pos_of_neg_of_neg hneg (show -(n+1:ℝ) < 0 by linarith)]

theorem v1 (b : ℕ → ℝ) (h0 : b 0 = 0) (h : omS b ^ 5 + PowerSeries.X * sgS b ^ 5 = 1) :
    ∀ n, 0 ≤ b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [h0]
    · exact nonneg_step b h0 h n (fun m hm => ih m (by omega))

/-! ### partial evaluations -/
noncomputable def ev (N : ℕ) (f : PowerSeries ℝ) (y : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (N + 1), PowerSeries.coeff m f * y ^ m

lemma ev_add (N : ℕ) (f g : PowerSeries ℝ) (y : ℝ) : ev N (f + g) y = ev N f y + ev N g y := by
  unfold ev; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_add]; ring

lemma ev_one (N : ℕ) (y : ℝ) : ev N 1 y = 1 := by
  unfold ev
  rw [Finset.sum_eq_single 0]
  · simp
  · intro m _ hm; simp [PowerSeries.coeff_one, hm]
  · intro h; simp at h

lemma ev_mul_le (N : ℕ) (f g : PowerSeries ℝ) (hf : ∀ m, 0 ≤ PowerSeries.coeff m f)
    (hg : ∀ m, 0 ≤ PowerSeries.coeff m g) (y : ℝ) (hy : 0 ≤ y) :
    ev N (f * g) y ≤ ev N f y * ev N g y := by
  unfold ev
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  set s := ((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).filter (fun p : ℕ × ℕ => p.1 + p.2 ≤ N) with hs
  have hH : ∀ p : ℕ × ℕ, 0 ≤ PowerSeries.coeff p.1 f * y ^ p.1 * (PowerSeries.coeff p.2 g * y ^ p.2) :=
    fun p => mul_nonneg (mul_nonneg (hf _) (pow_nonneg hy _)) (mul_nonneg (hg _) (pow_nonneg hy _))
  have h1 : ∑ m ∈ Finset.range (N + 1), PowerSeries.coeff m (f * g) * y ^ m =
      ∑ p ∈ s, PowerSeries.coeff p.1 f * y ^ p.1 * (PowerSeries.coeff p.2 g * y ^ p.2) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := s) (t := Finset.range (N + 1)) (g := fun p => p.1 + p.2)]
    · refine Finset.sum_congr rfl fun m hm => ?_
      rw [PowerSeries.coeff_mul, Finset.sum_mul]
      have : s.filter (fun p => p.1 + p.2 = m) = Finset.HasAntidiagonal.antidiagonal m := by
        ext p
        simp only [hs, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal]
        simp only [Finset.mem_range] at hm
        omega
      rw [this]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have : y ^ m = y ^ p.1 * y ^ p.2 := by rw [← hp, pow_add]
      rw [this]; ring
    · intro p hp
      simp only [hs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
      omega
  rw [h1]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun p _ _ => hH p)

noncomputable def evb (b : ℕ → ℝ) (N : ℕ) (y : ℝ) : ℝ := ∑ m ∈ Finset.range (N + 1), b m * y ^ m

lemma ev_mk (b : ℕ → ℝ) (N : ℕ) (y : ℝ) : ev N (PowerSeries.mk b) y = evb b N y := by
  unfold ev evb; simp [PowerSeries.coeff_mk]

lemma nn_all {f : PowerSeries ℝ} (h : ∀ n, NNle n f) : ∀ m, 0 ≤ PowerSeries.coeff m f :=
  fun m => h m m le_rfl

lemma nn_BC (b : ℕ → ℝ) (hb : ∀ m, 0 ≤ b m) (n : ℕ) : NNle n (PowerSeries.mk b - Cs b) := by
  have : PowerSeries.mk b - Cs b = PowerSeries.mk (fun m => b m - b m / (5 * m + 1)) := by
    ext m; simp [Cs]
  rw [this]
  refine nn_mk _ (fun m hm => ?_)
  have := hb m
  have h1 : b m / (5 * m + 1) ≤ b m := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  linarith

lemma coeff_P3 (b : ℕ → ℝ) (h0 : b 0 = 0) (h : omS b ^ 5 + PowerSeries.X * sgS b ^ 5 = 1)
    (hb : ∀ m, 0 ≤ b m) (m : ℕ) :
    5 * (b (m + 1) * (m + 1)) ≤ PowerSeries.coeff m ((omS b)⁻¹ ^ 3) := by
  have hc : PowerSeries.constantCoeff (omS b) ≠ 0 := by simp [omS, h0]
  have hPm : omS b * (omS b)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hc
  set P := (omS b)⁻¹ with hPdef
  have hPn : ∀ n, NNle n P := fun n => nn_inv_aux b h0 n (fun m _ => hb m)
  have hP' : P = 1 + PowerSeries.mk b * P := by unfold omS at hPm; linear_combination hPm
  have hsg := sg_eq b h0
  set C := Cs b with hC
  set B := PowerSeries.mk b with hB
  have eU : 1 + (B - C) * P = (1 - C) * P := by linear_combination (-1 : PowerSeries ℝ) * hP'
  have hUn : ∀ n, NNle n ((1 - C) * P) := fun n => by
    rw [← eU]; exact nn_add (nn_one n) (nn_mul (nn_BC b hb n) (hPn n))
  have hCn : ∀ n, NNle n C := fun n => nn_mk _ (fun m _ => div_nonneg (hb m) (by positivity))
  have hZ : ∀ n, NNle n (C * (P ^ 3 + ((1 - C) * P) * P ^ 2 + ((1 - C) * P) ^ 2 * P + ((1 - C) * P) ^ 3)) := by
    intro n
    refine nn_mul (hCn n) ?_
    have p2 : NNle n (P ^ 2) := by rw [pow_two]; exact nn_mul (hPn n) (hPn n)
    have p3 : NNle n (P ^ 3) := by rw [pow_succ]; exact nn_mul p2 (hPn n)
    have u2 : NNle n (((1 - C) * P) ^ 2) := by rw [pow_two]; exact nn_mul (hUn n) (hUn n)
    have u3 : NNle n (((1 - C) * P) ^ 3) := by rw [pow_succ]; exact nn_mul u2 (hUn n)
    exact nn_add (nn_add (nn_add p3 (nn_mul (hUn n) p2)) (nn_mul u2 (hPn n))) u3
  have eZ : P ^ 3 - sgS b ^ 4 * P ^ 3 =
      C * (P ^ 3 + ((1 - C) * P) * P ^ 2 + ((1 - C) * P) ^ 2 * P + ((1 - C) * P) ^ 3) := by
    rw [hsg]; ring
  have hcoef := (nn_all hZ) m
  rw [← eZ, map_sub, ← Bp_eq b h0 h] at hcoef
  rw [show (5 : PowerSeries ℝ) = PowerSeries.C (5:ℝ) from (map_ofNat PowerSeries.C 5).symm,
    PowerSeries.coeff_C_mul, deriv_B] at hcoef
  linarith

lemma ev_P (b : ℕ → ℝ) (h0 : b 0 = 0) (hb : ∀ m, 0 ≤ b m) (N : ℕ) (y : ℝ) (hy : 0 ≤ y)
    (hlt : evb b N y < 1) :
    ev N ((omS b)⁻¹) y ≤ (1 - evb b N y)⁻¹ := by
  have hc : PowerSeries.constantCoeff (omS b) ≠ 0 := by simp [omS, h0]
  have hPm : omS b * (omS b)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hc
  set P := (omS b)⁻¹ with hPdef
  have hPn : ∀ m, 0 ≤ PowerSeries.coeff m P := nn_all (fun n => nn_inv_aux b h0 n (fun m _ => hb m))
  have hP' : P = 1 + PowerSeries.mk b * P := by unfold omS at hPm; linear_combination hPm
  have hBn : ∀ m, 0 ≤ PowerSeries.coeff m (PowerSeries.mk b) := fun m => by rw [PowerSeries.coeff_mk]; exact hb m
  have h1 : ev N P y ≤ 1 + evb b N y * ev N P y := by
    conv_lhs => rw [hP']
    rw [ev_add, ev_one, ← ev_mk]
    have := ev_mul_le N (PowerSeries.mk b) P hBn hPn y hy
    linarith
  have hpos : 0 < 1 - evb b N y := by linarith
  rw [← one_div, le_div_iff₀ hpos]
  nlinarith

lemma Dbound (b : ℕ → ℝ) (h0 : b 0 = 0) (h : omS b ^ 5 + PowerSeries.X * sgS b ^ 5 = 1)
    (hb : ∀ m, 0 ≤ b m) (N : ℕ) (y : ℝ) (hy : 0 ≤ y) (hlt : evb b N y < 1) :
    5 * ∑ m ∈ Finset.range (N + 1), b (m + 1) * (m + 1) * y ^ m ≤ ((1 - evb b N y) ^ 3)⁻¹ := by
  have hc : PowerSeries.constantCoeff (omS b) ≠ 0 := by simp [omS, h0]
  have hPn : ∀ m, 0 ≤ PowerSeries.coeff m (omS b)⁻¹ :=
    nn_all (fun n => nn_inv_aux b h0 n (fun m _ => hb m))
  set P := (omS b)⁻¹ with hPdef
  have hP2 : ∀ m, 0 ≤ PowerSeries.coeff m (P * P) := nn_all (fun n => nn_mul (fun m _ => hPn m) (fun m _ => hPn m))
  have hevP0 : 0 ≤ ev N P y := Finset.sum_nonneg fun m _ => mul_nonneg (hPn m) (pow_nonneg hy _)
  have e1 := ev_mul_le N P P hPn hPn y hy
  have e2 := ev_mul_le N (P * P) P hP2 hPn y hy
  have e3 : ev N (P ^ 3) y ≤ ev N P y ^ 3 := by
    rw [show P ^ 3 = P * P * P by ring]
    calc ev N (P * P * P) y ≤ ev N (P * P) y * ev N P y := e2
      _ ≤ (ev N P y * ev N P y) * ev N P y := mul_le_mul_of_nonneg_right e1 hevP0
      _ = ev N P y ^ 3 := by ring
  have hpos : 0 < 1 - evb b N y := by linarith
  have e4 := ev_P b h0 hb N y hy hlt
  have e5 : ev N P y ^ 3 ≤ ((1 - evb b N y)⁻¹) ^ 3 := pow_le_pow_left₀ hevP0 e4 3
  have e6 : 5 * ∑ m ∈ Finset.range (N + 1), b (m + 1) * (m + 1) * y ^ m ≤ ev N (P ^ 3) y := by
    unfold ev
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    have := coeff_P3 b h0 h hb m
    have hym : 0 ≤ y ^ m := pow_nonneg hy m
    nlinarith
  calc _ ≤ ev N (P ^ 3) y := e6
    _ ≤ _ := e3.trans (by rw [inv_pow] at e5; exact e5)

lemma b1_eq (b : ℕ → ℝ) (h0 : b 0 = 0) (h : omS b ^ 5 + PowerSeries.X * sgS b ^ 5 = 1) : b 1 = 1 / 5 := by
  have he := congrArg (PowerSeries.coeff 0) (Bp_eq b h0 h)
  rw [show (5 : PowerSeries ℝ) = PowerSeries.C (5:ℝ) from (map_ofNat PowerSeries.C 5).symm,
    PowerSeries.coeff_C_mul, deriv_B, PowerSeries.coeff_zero_eq_constantCoeff_apply] at he
  have hc : PowerSeries.constantCoeff (omS b) = 1 := by simp [omS, h0]
  have hs : PowerSeries.constantCoeff (sgS b) = 1 := by
    simp [sgS, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [map_mul, map_pow, PowerSeries.constantCoeff_inv, hc, hs] at he
  linarith

lemma evb_mono_y (b : ℕ → ℝ) (hb : ∀ m, 0 ≤ b m) (N : ℕ) {y y' : ℝ} (hy : 0 ≤ y) (hyy : y ≤ y') :
    evb b N y ≤ evb b N y' :=
  Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hyy m) (hb m)

lemma evb_mono_N (b : ℕ → ℝ) (hb : ∀ m, 0 ≤ b m) {y : ℝ} (hy : 0 ≤ y) : Monotone fun N => evb b N y := by
  apply monotone_nat_of_le_succ
  intro N
  unfold evb
  rw [Finset.sum_range_succ _ (N + 1)]
  have := mul_nonneg (hb (N + 1)) (pow_nonneg hy (N + 1))
  linarith

lemma evb_nonneg (b : ℕ → ℝ) (hb : ∀ m, 0 ≤ b m) (N : ℕ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ evb b N y :=
  Finset.sum_nonneg fun m _ => mul_nonneg (hb m) (pow_nonneg hy m)

lemma pow_sub_le (Y y2 : ℝ) (hY : 0 ≤ Y) (hyy : Y ≤ y2) (m : ℕ) :
    y2 ^ (m + 1) - Y ^ (m + 1) ≤ (m + 1) * (y2 - Y) * y2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 0 ≤ y2 - Y := by linarith
    have h2 : Y ^ (m + 1) ≤ y2 ^ (m + 1) := pow_le_pow_left₀ hY hyy _
    have h3 : 0 ≤ Y ^ (m + 1) := pow_nonneg hY _
    have : y2 ^ (m + 1 + 1) - Y ^ (m + 1 + 1) = y2 * (y2 ^ (m + 1) - Y ^ (m + 1)) + Y ^ (m + 1) * (y2 - Y) := by ring
    rw [this]
    have hy2 : 0 ≤ y2 := by linarith
    calc y2 * (y2 ^ (m + 1) - Y ^ (m + 1)) + Y ^ (m + 1) * (y2 - Y)
        ≤ y2 * ((m + 1) * (y2 - Y) * y2 ^ m) + y2 ^ (m + 1) * (y2 - Y) := by
          gcongr
      _ = ((m + 1 : ℕ) + 1) * (y2 - Y) * y2 ^ (m + 1) := by push_cast; ring

lemma cont_lemma (b : ℕ → ℝ) (h0 : b 0 = 0) (h : omS b ^ 5 + PowerSeries.X * sgS b ^ 5 = 1)
    (hb : ∀ m, 0 ≤ b m) (Y δ β : ℝ) (hY : 0 ≤ Y) (hδ : 0 ≤ δ) (hβ1 : β < 1)
    (hβ : ∀ N, evb b N Y ≤ β) (hsmall : δ / 5 * (2 / (1 - β)) ^ 3 ≤ (1 - β) / 2) :
    ∀ N, evb b N (Y + δ) ≤ (1 + β) / 2 := by
  have hβ0 : 0 ≤ β := le_trans (evb_nonneg b hb 0 hY) (hβ 0)
  have hpos : 0 < 1 - β := by linarith
  intro N
  induction N with
  | zero =>
    have : evb b 0 (Y + δ) = 0 := by simp [evb, h0]
    rw [this]; linarith
  | succ N ih =>
    have hy2 : 0 ≤ Y + δ := by linarith
    have hlt : evb b N (Y + δ) < 1 := by linarith
    have hD := Dbound b h0 h hb N (Y + δ) hy2 hlt
    have hsplit : ∀ y, evb b (N + 1) y = ∑ m ∈ Finset.range (N + 1), b (m + 1) * y ^ (m + 1) := by
      intro y
      unfold evb
      rw [Finset.sum_range_succ' _ (N + 1), h0]; simp
    have hdiff : evb b (N + 1) (Y + δ) - evb b (N + 1) Y ≤
        δ * ∑ m ∈ Finset.range (N + 1), b (m + 1) * (m + 1) * (Y + δ) ^ m := by
      rw [hsplit, hsplit, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ => ?_
      have := pow_sub_le Y (Y + δ) hY (by linarith) m
      have hbm := hb (m + 1)
      calc b (m + 1) * (Y + δ) ^ (m + 1) - b (m + 1) * Y ^ (m + 1)
          = b (m + 1) * ((Y + δ) ^ (m + 1) - Y ^ (m + 1)) := by ring
        _ ≤ b (m + 1) * ((m + 1) * (Y + δ - Y) * (Y + δ) ^ m) := mul_le_mul_of_nonneg_left this hbm
        _ = δ * (b (m + 1) * (m + 1) * (Y + δ) ^ m) := by ring
    have hone : 0 < 1 - evb b N (Y + δ) := by linarith
    have hinv : ((1 - evb b N (Y + δ)) ^ 3)⁻¹ ≤ (2 / (1 - β)) ^ 3 := by
      have h1 : (1 - β) / 2 ≤ 1 - evb b N (Y + δ) := by linarith
      have h2 : ((1 - β) / 2) ^ 3 ≤ (1 - evb b N (Y + δ)) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
      have h3 := inv_anti₀ (by positivity) h2
      have e : (((1 - β) / 2) ^ 3)⁻¹ = (2 / (1 - β)) ^ 3 := by rw [← inv_pow, inv_div]
      rw [e] at h3; exact h3
    have hS : ∑ m ∈ Finset.range (N + 1), b (m + 1) * (m + 1) * (Y + δ) ^ m ≤ (2 / (1 - β)) ^ 3 / 5 := by
      linarith
    have := hβ (N + 1)
    have h5 : δ * ∑ m ∈ Finset.range (N + 1), b (m + 1) * (m + 1) * (Y + δ) ^ m ≤ δ * ((2 / (1 - β)) ^ 3 / 5) :=
      mul_le_mul_of_nonneg_left hS hδ
    have h6 : δ * ((2 / (1 - β)) ^ 3 / 5) = δ / 5 * (2 / (1 - β)) ^ 3 := by ring
    linarith

lemma exists_Y (b : ℕ → ℝ) (h0 : b 0 = 0) (h : omS b ^ 5 + PowerSeries.X * sgS b ^ 5 = 1)
    (hb : ∀ m, 0 ≤ b m) :
    ∃ Y : ℝ, 0 < Y ∧ (∀ N, evb b N Y ≤ 1) ∧ ∀ ε > 0, ∃ N, 1 - ε < evb b N Y := by
  set A : Set ℝ := {y | 0 ≤ y ∧ ∀ N, evb b N y ≤ 1} with hA
  have hb1 := b1_eq b h0 h
  have hbdd : BddAbove A := by
    refine ⟨5, fun y hy => ?_⟩
    have := hy.2 1
    have e : evb b 1 y = y / 5 := by
      unfold evb; simp [Finset.sum_range_succ, h0, hb1]; ring
    rw [e] at this; linarith
  have h0A : ∀ N, evb b N 0 = 0 := fun N => by
    unfold evb
    rw [Finset.sum_eq_single 0]
    · simp [h0]
    · intro m _ hm; simp [hm]
    · intro hh; simp at hh
  have hmem : (5 / 16 : ℝ) ∈ A := by
    refine ⟨by norm_num, fun N => ?_⟩
    have := cont_lemma b h0 h hb 0 (5 / 16) 0 le_rfl (by norm_num) (by norm_num)
      (fun N => (h0A N).le) (by norm_num) N
    rw [zero_add] at this
    linarith
  have hne : A.Nonempty := ⟨_, hmem⟩
  set Y := sSup A with hY
  have hY5 : (5 / 16 : ℝ) ≤ Y := le_csSup hbdd hmem
  have hYpos : 0 < Y := by linarith
  have hdown : ∀ y, 0 ≤ y → y < Y → y ∈ A := by
    intro y hy hlt
    obtain ⟨a, haA, hya⟩ := exists_lt_of_lt_csSup hne hlt
    exact ⟨hy, fun N => (evb_mono_y b hb N hy hya.le).trans (haA.2 N)⟩
  have hYA : ∀ N, evb b N Y ≤ 1 := by
    intro N
    by_contra hcon
    push Not at hcon
    have hcont : Continuous fun y : ℝ => evb b N y := by
      unfold evb; fun_prop
    have ht : Filter.Tendsto (fun y : ℝ => evb b N y) (𝓝[<] Y) (𝓝 (evb b N Y)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev := ht.eventually (lt_mem_nhds hcon)
    obtain ⟨y, hy1, hy2⟩ := (hev.and (Ioo_mem_nhdsLT hYpos)).exists
    have hyA := hdown y hy2.1.le hy2.2
    exact absurd (hyA.2 N) (not_le.mpr hy1)
  refine ⟨Y, hYpos, hYA, fun ε hε => ?_⟩
  by_contra hcon
  push Not at hcon
  have hcon' : ∀ N, evb b N Y ≤ 1 - ε := fun N => by have := hcon N; linarith
  set δ := 5 * ε ^ 4 / 16 with hδ
  have hδpos : 0 < δ := by positivity
  have := cont_lemma b h0 h hb Y δ (1 - ε) hYpos.le hδpos.le (by linarith) hcon' (by
    have : δ / 5 * (2 / (1 - (1 - ε))) ^ 3 = (1 - (1 - ε)) / 2 := by
      have hε0 : ε ≠ 0 := hε.ne'
      rw [show 1 - (1 - ε) = ε by ring, hδ]; field_simp; ring
    rw [this])
  have hyA : Y + δ ∈ A := ⟨by linarith, fun N => by have := this N; linarith⟩
  have := le_csSup hbdd hyA
  linarith

/-! ### evaluation of power series -/
noncomputable def Ev (f : PowerSeries ℝ) (y : ℝ) : ℝ := ∑' n, PowerSeries.coeff n f * y ^ n
def Sm (f : PowerSeries ℝ) (y : ℝ) : Prop := Summable fun n => ‖PowerSeries.coeff n f * y ^ n‖

lemma cauchy_eq (f g : PowerSeries ℝ) (y : ℝ) (n : ℕ) :
    ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
      (PowerSeries.coeff kl.1 f * y ^ kl.1) * (PowerSeries.coeff kl.2 g * y ^ kl.2) =
      PowerSeries.coeff n (f * g) * y ^ n := by
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
  have : y ^ n = y ^ kl.1 * y ^ kl.2 := by rw [← hkl, pow_add]
  rw [this]; ring

lemma Sm_mul {f g : PowerSeries ℝ} {y : ℝ} (hf : Sm f y) (hg : Sm g y) : Sm (f * g) y := by
  have := summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg
  unfold Sm
  convert this using 2 with n
  rw [cauchy_eq]

lemma Ev_mul {f g : PowerSeries ℝ} {y : ℝ} (hf : Sm f y) (hg : Sm g y) :
    Ev (f * g) y = Ev f y * Ev g y := by
  have := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg
  unfold Ev
  rw [this]
  refine tsum_congr fun n => ?_
  rw [cauchy_eq]

lemma Sm_add {f g : PowerSeries ℝ} {y : ℝ} (hf : Sm f y) (hg : Sm g y) : Sm (f + g) y := by
  unfold Sm at *
  refine (hf.add hg).of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
  rw [map_add, add_mul]; exact norm_add_le _ _

lemma Ev_add {f g : PowerSeries ℝ} {y : ℝ} (hf : Sm f y) (hg : Sm g y) :
    Ev (f + g) y = Ev f y + Ev g y := by
  unfold Ev
  rw [← Summable.tsum_add hf.of_norm hg.of_norm]
  exact tsum_congr fun n => by rw [map_add, add_mul]

lemma Sm_one (y : ℝ) : Sm 1 y := by
  unfold Sm
  refine summable_of_ne_finset_zero (s := {0}) (fun n hn => ?_)
  simp at hn
  simp [PowerSeries.coeff_one, hn]

lemma Ev_one (y : ℝ) : Ev 1 y = 1 := by
  unfold Ev
  rw [tsum_eq_single 0]
  · simp
  · intro n hn; simp [PowerSeries.coeff_one, hn]

lemma Sm_pow {f : PowerSeries ℝ} {y : ℝ} (hf : Sm f y) : ∀ k : ℕ, Sm (f ^ k) y
  | 0 => by rw [pow_zero]; exact Sm_one y
  | k + 1 => by rw [pow_succ]; exact Sm_mul (Sm_pow hf k) hf

lemma Ev_pow {f : PowerSeries ℝ} {y : ℝ} (hf : Sm f y) : ∀ k : ℕ, Ev (f ^ k) y = Ev f y ^ k
  | 0 => by rw [pow_zero, pow_zero]; exact Ev_one y
  | k + 1 => by rw [pow_succ, pow_succ, Ev_mul (Sm_pow hf k) hf, Ev_pow hf k]

lemma Sm_Xmul {f : PowerSeries ℝ} {y : ℝ} (hf : Sm f y) : Sm (PowerSeries.X * f) y := by
  unfold Sm at *
  rw [← summable_nat_add_iff 1]
  refine (hf.mul_left ‖y‖).congr (fun n => ?_)
  rw [PowerSeries.coeff_succ_X_mul, pow_succ, norm_mul, norm_mul, norm_mul, norm_pow]; ring

lemma Ev_Xmul {f : PowerSeries ℝ} {y : ℝ} (hf : Sm f y) : Ev (PowerSeries.X * f) y = y * Ev f y := by
  unfold Ev
  rw [tsum_eq_zero_add' (by
    refine Summable.of_norm ?_
    have := (Sm_Xmul hf); unfold Sm at this
    exact (summable_nat_add_iff 1).mpr this)]
  simp only [PowerSeries.coeff_zero_X_mul, zero_mul, zero_add, PowerSeries.coeff_succ_X_mul, pow_succ]
  rw [← tsum_mul_left]
  exact tsum_congr fun n => by ring

lemma Sm_of_le {f g : PowerSeries ℝ} {y : ℝ} (hg : Sm g y)
    (hle : ∀ n, ‖PowerSeries.coeff n f‖ ≤ ‖PowerSeries.coeff n g‖) : Sm f y := by
  unfold Sm at *
  refine hg.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
  rw [norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (hle n) (norm_nonneg _)


lemma summable_b (b : ℕ → ℝ) (hb : ∀ m, 0 ≤ b m) (Y : ℝ) (hYA : ∀ N, evb b N Y ≤ 1)
    {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ Y) : Summable fun n => b n * y ^ n := by
  refine summable_of_sum_range_le (c := 1) (fun n => mul_nonneg (hb n) (pow_nonneg hy0 n)) (fun N => ?_)
  have h1 : ∑ n ∈ Finset.range N, b n * y ^ n ≤ evb b N y :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (Nat.le_succ N))
      (fun n _ _ => mul_nonneg (hb n) (pow_nonneg hy0 n))
  exact h1.trans ((evb_mono_y b hb N hy0 hy).trans (hYA N))

lemma hasSum_B (b : ℕ → ℝ) (hb : ∀ m, 0 ≤ b m) (Y : ℝ) (hY0 : 0 < Y) (hYA : ∀ N, evb b N Y ≤ 1)
    (hsup : ∀ ε > 0, ∃ N, 1 - ε < evb b N Y) : HasSum (fun n => b n * Y ^ n) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => mul_nonneg (hb n) (pow_nonneg hY0.le n))]
  rw [← tendsto_add_atTop_iff_nat 1]
  have : Tendsto (fun N => evb b N Y) atTop (𝓝 1) := by
    rw [tendsto_order]
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨N, hN⟩ := hsup (1 - a) (by linarith)
      filter_upwards [eventually_ge_atTop N] with n hn
      have := evb_mono_N b hb hY0.le hn
      linarith
    · exact Eventually.of_forall fun n => lt_of_le_of_lt (hYA n) ha
  convert this using 2 with N
  rfl

noncomputable def Bv (b : ℕ → ℝ) (y : ℝ) : ℝ := ∑' n, b n * y ^ n

lemma Sm_neg {f : PowerSeries ℝ} {y : ℝ} (hf : Sm f y) : Sm (-f) y := by
  unfold Sm at *; simpa using hf

lemma Ev_neg (f : PowerSeries ℝ) (y : ℝ) : Ev (-f) y = - Ev f y := by
  unfold Ev; rw [← tsum_neg]; exact tsum_congr fun n => by simp

lemma Sm_B (b : ℕ → ℝ) (hb : ∀ m, 0 ≤ b m) (Y : ℝ) (hYA : ∀ N, evb b N Y ≤ 1) {y : ℝ} (hy0 : 0 ≤ y)
    (hy : y ≤ Y) : Sm (PowerSeries.mk b) y := by
  unfold Sm
  refine (summable_b b hb Y hYA hy0 hy).congr (fun n => ?_)
  rw [PowerSeries.coeff_mk, norm_mul, Real.norm_of_nonneg (hb n), norm_pow, Real.norm_of_nonneg hy0]

lemma Ev_B (b : ℕ → ℝ) (y : ℝ) : Ev (PowerSeries.mk b) y = Bv b y := by
  unfold Ev Bv; simp [PowerSeries.coeff_mk]

lemma Sm_om (b : ℕ → ℝ) (h0 : b 0 = 0) (hb : ∀ m, 0 ≤ b m) (Y : ℝ) (hYA : ∀ N, evb b N Y ≤ 1)
    {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ Y) : Sm (omS b) y := by
  have := Sm_add (Sm_one y) (Sm_B b hb Y hYA hy0 hy)
  refine Sm_of_le this (fun n => ?_)
  simp only [omS, map_sub, map_add, PowerSeries.coeff_one, PowerSeries.coeff_mk]
  rcases n with _ | n
  · simp [h0]
  · simp only [Nat.succ_ne_zero, if_false]
    rw [zero_sub, norm_neg, zero_add]

lemma Sm_sg (b : ℕ → ℝ) (h0 : b 0 = 0) (hb : ∀ m, 0 ≤ b m) (Y : ℝ) (hYA : ∀ N, evb b N Y ≤ 1)
    {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ Y) : Sm (sgS b) y := by
  have := Sm_add (Sm_one y) (Sm_B b hb Y hYA hy0 hy)
  refine Sm_of_le this (fun n => ?_)
  simp only [sgS, map_add, PowerSeries.coeff_one, PowerSeries.coeff_mk]
  rcases n with _ | n
  · simp [h0]
  · simp only [Nat.succ_ne_zero, if_false, zero_add]
    rw [norm_div, norm_neg, Real.norm_of_nonneg (hb _)]
    have : (1 : ℝ) ≤ ‖(5 * ((n + 1 : ℕ) : ℝ) + 1)‖ := by
      rw [Real.norm_of_nonneg (by positivity)]
      have : (0:ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    exact div_le_self (hb _) this

lemma Ev_om (b : ℕ → ℝ) (h0 : b 0 = 0) (hb : ∀ m, 0 ≤ b m) (Y : ℝ) (hYA : ∀ N, evb b N Y ≤ 1)
    {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ Y) : Ev (omS b) y = 1 - Bv b y := by
  unfold omS
  rw [sub_eq_add_neg, Ev_add (Sm_one y) (Sm_neg (Sm_B b hb Y hYA hy0 hy)), Ev_one, Ev_neg, Ev_B]
  ring

lemma EVAL (b : ℕ → ℝ) (h0 : b 0 = 0) (h : omS b ^ 5 + PowerSeries.X * sgS b ^ 5 = 1)
    (hb : ∀ m, 0 ≤ b m) (Y : ℝ) (hYA : ∀ N, evb b N Y ≤ 1) {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ Y) :
    (1 - Bv b y) ^ 5 + y * Ev (sgS b) y ^ 5 = 1 := by
  have hom := Sm_om b h0 hb Y hYA hy0 hy
  have hsg := Sm_sg b h0 hb Y hYA hy0 hy
  have := congrArg (fun f => Ev f y) h
  rw [Ev_add (Sm_pow hom 5) (Sm_Xmul (Sm_pow hsg 5)), Ev_pow hom, Ev_Xmul (Sm_pow hsg 5), Ev_pow hsg,
    Ev_om b h0 hb Y hYA hy0 hy, Ev_one] at this
  exact this

noncomputable def gb (v : ℝ) : ℝ := v ^ (-(4 / 5 : ℝ)) * (1 - v) ^ (-(1 / 5 : ℝ))

lemma gb_cplx (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ((gb x : ℝ) : ℂ) = (x : ℂ) ^ ((1 / 5 : ℂ) - 1) * (1 - (x : ℂ)) ^ ((4 / 5 : ℂ) - 1) := by
  unfold gb
  push_cast
  rw [Complex.ofReal_cpow hx0, Complex.ofReal_cpow (by linarith : 0 ≤ 1 - x)]
  push_cast
  norm_num

lemma gb_int : IntervalIntegrable gb volume 0 1 := by
  have h := Complex.betaIntegral_convergent (u := 1 / 5) (v := 4 / 5) (by norm_num) (by norm_num)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h ⊢
  have h1 : IntegrableOn (fun x : ℝ => (((x : ℂ) ^ ((1 / 5 : ℂ) - 1) * (1 - (x : ℂ)) ^ ((4 / 5 : ℂ) - 1)).re))
      (Set.Ioc 0 1) volume := h.re
  refine h1.congr_fun (fun x hx => ?_) measurableSet_Ioc
  have := gb_cplx x hx.1.le hx.2
  show (((x : ℂ) ^ ((1 / 5 : ℂ) - 1) * (1 - (x : ℂ)) ^ ((4 / 5 : ℂ) - 1)).re) = gb x
  rw [← this]; simp

lemma gb_val : ∫ v in (0:ℝ)..1, gb v = Real.pi / Real.sin (Real.pi / 5) := by
  have h1 : ((∫ v in (0:ℝ)..1, gb v : ℝ) : ℂ) = Complex.betaIntegral (1 / 5) (4 / 5) := by
    rw [← intervalIntegral.integral_ofReal]
    unfold Complex.betaIntegral
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    rw [Set.uIcc_of_le zero_le_one] at hx
    exact gb_cplx x hx.1 hx.2
  have h2 := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := 1 / 5) (t := 4 / 5) (by norm_num) (by norm_num)
  have h3 := Complex.Gamma_mul_Gamma_one_sub (1 / 5 : ℂ)
  have e1 : (1 / 5 : ℂ) + 4 / 5 = 1 := by norm_num
  have e2 : (1 - 1 / 5 : ℂ) = 4 / 5 := by norm_num
  rw [e2] at h3
  rw [e1, Complex.Gamma_one, one_mul] at h2
  have h4 : Complex.betaIntegral (1 / 5) (4 / 5) = (Real.pi : ℂ) / Complex.sin (Real.pi * (1 / 5)) := by
    rw [← h2, h3]
  rw [h4] at h1
  have h5 : (Real.pi : ℂ) / Complex.sin (Real.pi * (1 / 5)) = ((Real.pi / Real.sin (Real.pi / 5) : ℝ) : ℂ) := by
    push_cast
    rw [show (Real.pi : ℂ) * (1 / 5) = ((Real.pi / 5 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_sin]
    push_cast; rfl
  rw [h5] at h1
  exact_mod_cast h1


lemma Bv_pos (b : ℕ → ℝ) (hb : ∀ m, 0 ≤ b m) (hb1 : b 1 = 1 / 5) (Y : ℝ) (hYA : ∀ N, evb b N Y ≤ 1)
    {y : ℝ} (hy0 : 0 < y) (hy : y ≤ Y) : 0 < Bv b y := by
  have hs := summable_b b hb Y hYA hy0.le hy
  have := hs.le_tsum 1 (fun n _ => mul_nonneg (hb n) (pow_nonneg hy0.le n))
  have h1 : 0 < b 1 * y ^ 1 := by rw [hb1]; positivity
  unfold Bv; linarith

lemma Bv_lt (b : ℕ → ℝ) (hb : ∀ m, 0 ≤ b m) (hb1 : b 1 = 1 / 5) (Y : ℝ) (hYA : ∀ N, evb b N Y ≤ 1)
    (hY1 : Bv b Y = 1) {y : ℝ} (hy0 : 0 ≤ y) (hy : y < Y) : Bv b y < 1 := by
  have hs := summable_b b hb Y hYA hy0 hy.le
  have hsY := summable_b b hb Y hYA (hy0.trans hy.le) le_rfl
  have hd : Summable fun n => b n * Y ^ n - b n * y ^ n := hsY.sub hs
  have := hd.le_tsum 1 (fun n _ => sub_nonneg.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hy.le n) (hb n)))
  rw [hsY.tsum_sub hs] at this
  have h1 : 0 < b 1 * Y ^ 1 - b 1 * y ^ 1 := by rw [hb1]; nlinarith
  unfold Bv at *; linarith

noncomputable def sx (b : ℕ → ℝ) (x : ℝ) : ℝ := ∑' n, PowerSeries.coeff n (sgS b) * x ^ (5 * n + 1)

lemma sx_eq (b : ℕ → ℝ) (x : ℝ) : sx b x = x * Ev (sgS b) (x ^ 5) := by
  unfold sx Ev
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [← pow_mul]; ring

lemma om_coeff (b : ℕ → ℝ) (h0 : b 0 = 0) (n : ℕ) :
    PowerSeries.coeff n (omS b) = (5 * n + 1) * PowerSeries.coeff n (sgS b) := by
  simp only [omS, sgS, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_mk]
  rcases n with _ | n
  · simp [h0]
  · rw [if_neg (by omega), if_neg (by omega)]
    have : (5 * ((n + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring

lemma sx_deriv (b : ℕ → ℝ) (h0 : b 0 = 0) (hb : ∀ m, 0 ≤ b m) (Y : ℝ) (hYA : ∀ N, evb b N Y ≤ 1)
    {x r : ℝ} (hx0 : 0 < x) (hxr : x < r) (hrY : r ^ 5 ≤ Y) :
    HasDerivAt (sx b) (Ev (omS b) (x ^ 5)) x := by
  have hr0 : 0 < r := hx0.trans hxr
  have hom := Sm_om b h0 hb Y hYA (pow_nonneg hr0.le 5) hrY
  have hsu : Summable fun n => ‖PowerSeries.coeff n (omS b)‖ * r ^ (5 * n) := by
    refine hom.congr (fun n => ?_)
    rw [norm_mul, norm_pow, Real.norm_of_nonneg (pow_nonneg hr0.le 5), ← pow_mul]
  have hx5 : x ^ 5 ≤ Y := (pow_le_pow_left₀ hx0.le hxr.le 5).trans hrY
  have hsg := Sm_sg b h0 hb Y hYA (pow_nonneg hx0.le 5) hx5
  have hg0 : Summable fun n => PowerSeries.coeff n (sgS b) * x ^ (5 * n + 1) := by
    have := (hsg.of_norm).mul_left x
    refine this.congr (fun n => ?_)
    rw [← pow_mul]; ring
  have hder := hasDerivAt_tsum_of_isPreconnected (u := fun n => ‖PowerSeries.coeff n (omS b)‖ * r ^ (5 * n))
    (g := fun n z => PowerSeries.coeff n (sgS b) * z ^ (5 * n + 1))
    (g' := fun n z => PowerSeries.coeff n (sgS b) * (((5 * n + 1 : ℕ) : ℝ) * z ^ (5 * n)))
    (t := Set.Ioo 0 r) (y₀ := x) (y := x) hsu isOpen_Ioo isPreconnected_Ioo
    (fun n z _ => by
      have := (hasDerivAt_pow (5 * n + 1) z).const_mul (PowerSeries.coeff n (sgS b))
      simpa using this)
    (fun n z hz => by
      rw [norm_mul, norm_mul, om_coeff b h0 n, norm_mul]
      have h5 : ‖(5 * (n : ℝ) + 1)‖ = ((5 * n + 1 : ℕ) : ℝ) := by
        rw [Real.norm_of_nonneg (by positivity)]; push_cast; ring
      have hz0 : 0 ≤ z := hz.1.le
      have : ‖(((5 * n + 1 : ℕ) : ℝ))‖ = ((5 * n + 1 : ℕ) : ℝ) := by
        rw [Real.norm_of_nonneg (by positivity)]
      rw [this, h5, norm_pow, Real.norm_of_nonneg hz0]
      have hzr : z ^ (5 * n) ≤ r ^ (5 * n) := pow_le_pow_left₀ hz0 hz.2.le _
      have hn := norm_nonneg (PowerSeries.coeff n (sgS b))
      have hc : (0:ℝ) ≤ ((5 * n + 1 : ℕ) : ℝ) := by positivity
      calc ‖PowerSeries.coeff n (sgS b)‖ * (((5 * n + 1 : ℕ) : ℝ) * z ^ (5 * n))
          ≤ ‖PowerSeries.coeff n (sgS b)‖ * (((5 * n + 1 : ℕ) : ℝ) * r ^ (5 * n)) := by gcongr
        _ = _ := by ring)
    (Set.mem_Ioo.mpr ⟨hx0, hxr⟩) hg0 (Set.mem_Ioo.mpr ⟨hx0, hxr⟩)
  have hval : ∑' n, PowerSeries.coeff n (sgS b) * (((5 * n + 1 : ℕ) : ℝ) * x ^ (5 * n)) = Ev (omS b) (x ^ 5) := by
    unfold Ev
    refine tsum_congr fun n => ?_
    rw [om_coeff b h0 n, ← pow_mul]; push_cast; ring
  rw [hval] at hder
  exact hder

lemma sx_cont (b : ℕ → ℝ) (h0 : b 0 = 0) (hb : ∀ m, 0 ≤ b m) (Y : ℝ) (hYA : ∀ N, evb b N Y ≤ 1)
    {X : ℝ} (hX0 : 0 ≤ X) (hXY : X ^ 5 ≤ Y) : ContinuousOn (sx b) (Set.Icc 0 X) := by
  have hsg := Sm_sg b h0 hb Y hYA (pow_nonneg hX0 5) hXY
  have hu : Summable fun n => ‖PowerSeries.coeff n (sgS b)‖ * X ^ (5 * n + 1) := by
    have := hsg.mul_left X
    refine this.congr (fun n => ?_)
    rw [norm_mul, norm_pow, Real.norm_of_nonneg (pow_nonneg hX0 5), ← pow_mul]; ring
  exact continuousOn_tsum (u := fun n => ‖PowerSeries.coeff n (sgS b)‖ * X ^ (5 * n + 1))
    (fun n => by fun_prop) hu (fun n x hx => by
      rw [norm_mul, norm_pow, Real.norm_of_nonneg hx.1]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 _) (norm_nonneg _))

lemma sx_zero (b : ℕ → ℝ) : sx b 0 = 0 := by
  unfold sx; simp

lemma sx_pow (b : ℕ → ℝ) (h0 : b 0 = 0) (h : omS b ^ 5 + PowerSeries.X * sgS b ^ 5 = 1)
    (hb : ∀ m, 0 ≤ b m) (Y : ℝ) (hYA : ∀ N, evb b N Y ≤ 1) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ^ 5 ≤ Y) :
    (1 - Bv b (x ^ 5)) ^ 5 + sx b x ^ 5 = 1 := by
  have := EVAL b h0 h hb Y hYA (pow_nonneg hx0 5) hx
  rw [sx_eq, mul_pow]
  linarith

noncomputable def Kf (w : ℝ) : ℝ := ∫ v in (0:ℝ)..w, gb v

lemma Kf_cont : ContinuousOn Kf (Set.Icc 0 1) := by
  have := intervalIntegral.continuousOn_primitive_interval' gb_int (a := 0) (by simp)
  unfold Kf
  simpa [Set.uIcc_of_le zero_le_one] using this

lemma gb_meas : Measurable gb := by
  unfold gb; fun_prop

lemma gb_contAt {w : ℝ} (h0 : 0 < w) (h1 : w < 1) : ContinuousAt gb w := by
  unfold gb
  apply ContinuousAt.mul
  · exact ContinuousAt.rpow_const continuousAt_id (Or.inl h0.ne')
  · exact ContinuousAt.rpow_const (continuousAt_const.sub continuousAt_id) (Or.inl (by simp; linarith))

lemma Kf_deriv {w : ℝ} (h0 : 0 < w) (h1 : w < 1) : HasDerivAt Kf (gb w) w := by
  have hint : IntervalIntegrable gb volume 0 w :=
    gb_int.mono_set (by rw [Set.uIcc_of_le h0.le, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc le_rfl h1.le)
  exact intervalIntegral.integral_hasDerivAt_right hint gb_meas.stronglyMeasurable.stronglyMeasurableAtFilter (gb_contAt h0 h1)

lemma rpow_aux1 {s : ℝ} (hs : 0 < s) : (s ^ 5) ^ (-(4 / 5 : ℝ)) = (s ^ 4)⁻¹ := by
  rw [← Real.rpow_natCast s 5, ← Real.rpow_mul hs.le]
  have : ((5 : ℕ) : ℝ) * -(4 / 5 : ℝ) = -((4 : ℕ) : ℝ) := by norm_num
  rw [this, Real.rpow_neg hs.le, Real.rpow_natCast]

lemma rpow_aux2 {u : ℝ} (hu : 0 < u) : (u ^ 5) ^ (-(1 / 5 : ℝ)) = u⁻¹ := by
  rw [← Real.rpow_natCast u 5, ← Real.rpow_mul hu.le]
  have : ((5 : ℕ) : ℝ) * -(1 / 5 : ℝ) = -1 := by norm_num
  rw [this, Real.rpow_neg_one]

structure Setup (b : ℕ → ℝ) (Y : ℝ) : Prop where
  h0 : b 0 = 0
  h : omS b ^ 5 + PowerSeries.X * sgS b ^ 5 = 1
  hb : ∀ m, 0 ≤ b m
  hY0 : 0 < Y
  hYA : ∀ N, evb b N Y ≤ 1
  hsup : ∀ ε > 0, ∃ N, 1 - ε < evb b N Y

lemma Setup.hasSum {b : ℕ → ℝ} {Y : ℝ} (S : Setup b Y) : HasSum (fun n => b n * Y ^ n) 1 :=
  hasSum_B b S.hb Y S.hY0 S.hYA S.hsup

lemma Setup.BvY {b : ℕ → ℝ} {Y : ℝ} (S : Setup b Y) : Bv b Y = 1 := S.hasSum.tsum_eq

lemma Setup.Bv_range {b : ℕ → ℝ} {Y : ℝ} (S : Setup b Y) {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ Y) :
    0 ≤ Bv b y ∧ Bv b y ≤ 1 := by
  refine ⟨tsum_nonneg fun n => mul_nonneg (S.hb n) (pow_nonneg hy0 n), ?_⟩
  rw [← S.BvY]
  exact (summable_b b S.hb Y S.hYA hy0 hy).tsum_le_tsum
    (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hy n) (S.hb n))
    S.hasSum.summable

lemma Setup.b1 {b : ℕ → ℝ} {Y : ℝ} (S : Setup b Y) : b 1 = 1 / 5 := b1_eq b S.h0 S.h

lemma Setup.sx_range {b : ℕ → ℝ} {Y : ℝ} (S : Setup b Y) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ^ 5 ≤ Y) :
    0 ≤ sx b x ^ 5 ∧ sx b x ^ 5 ≤ 1 := by
  have h1 := sx_pow b S.h0 S.h S.hb Y S.hYA hx0 hx
  obtain ⟨a, c⟩ := S.Bv_range (pow_nonneg hx0 5) hx
  have hu0 : 0 ≤ 1 - Bv b (x ^ 5) := by linarith
  have hu1 : 1 - Bv b (x ^ 5) ≤ 1 := by linarith
  have : (1 - Bv b (x ^ 5)) ^ 5 ≤ 1 := pow_le_one₀ hu0 hu1
  have := pow_nonneg hu0 5
  constructor <;> linarith

lemma Setup.sx_deriv_val {b : ℕ → ℝ} {Y : ℝ} (S : Setup b Y) {X : ℝ} (hX0 : 0 < X) (hX5 : X ^ 5 = Y)
    {x : ℝ} (hx0 : 0 < x) (hxX : x < X) :
    HasDerivAt (fun x => Kf (sx b x ^ 5)) 5 x := by
  have hx5 : x ^ 5 < Y := by rw [← hX5]; exact pow_lt_pow_left₀ hxX hx0.le (by norm_num)
  have hr : ((x + X) / 2) ^ 5 ≤ Y := by
    rw [← hX5]; exact pow_le_pow_left₀ (by linarith) (by linarith) 5
  have hd := sx_deriv b S.h0 S.hb Y S.hYA hx0 (show x < (x + X) / 2 by linarith) hr
  rw [Ev_om b S.h0 S.hb Y S.hYA (pow_nonneg hx0.le 5) hx5.le] at hd
  set u := 1 - Bv b (x ^ 5) with hu
  have hBlt := Bv_lt b S.hb S.b1 Y S.hYA S.BvY (pow_nonneg hx0.le 5) hx5
  have hBpos := Bv_pos b S.hb S.b1 Y S.hYA (pow_pos hx0 5) hx5.le
  have hupos : 0 < u := by rw [hu]; linarith
  have hulr : u < 1 := by rw [hu]; linarith
  have hid := sx_pow b S.h0 S.h S.hb Y S.hYA hx0.le hx5.le
  rw [← hu] at hid
  have hs5 : sx b x ^ 5 = 1 - u ^ 5 := by linarith
  have hspos : 0 < sx b x := by
    by_contra hneg
    push Not at hneg
    have h5 : sx b x ^ 5 ≤ 0 := Odd.pow_nonpos (by decide) hneg
    have : u ^ 5 < 1 := pow_lt_one₀ hupos.le hulr (by norm_num)
    linarith
  have hw0 : 0 < sx b x ^ 5 := pow_pos hspos 5
  have hw1 : sx b x ^ 5 < 1 := by have := pow_pos hupos 5; linarith
  have hchain := (hasDerivAt_pow 5 (sx b x)).comp x hd
  have hK := Kf_deriv hw0 hw1
  have := hK.comp x hchain
  refine this.congr_deriv ?_
  unfold gb
  have e1 : 1 - sx b x ^ 5 = u ^ 5 := by linarith
  rw [e1, rpow_aux1 hspos, rpow_aux2 hupos]
  have : sx b x ≠ 0 := hspos.ne'
  have : u ≠ 0 := hupos.ne'
  field_simp
  norm_num
  ring

lemma Setup.five_X {b : ℕ → ℝ} {Y : ℝ} (S : Setup b Y) {X : ℝ} (hX0 : 0 < X) (hX5 : X ^ 5 = Y) :
    Kf 1 = 5 * X := by
  set f : ℝ → ℝ := fun x => Kf (sx b x ^ 5) with hf
  have hXY : X ^ 5 ≤ Y := hX5.le
  have hmaps : Set.MapsTo (fun x => sx b x ^ 5) (Set.Icc 0 X) (Set.Icc 0 1) := by
    intro x hx
    have := S.sx_range hx.1 ((pow_le_pow_left₀ hx.1 hx.2 5).trans hXY)
    exact ⟨this.1, this.2⟩
  have hcont : ContinuousOn f (Set.Icc 0 X) :=
    Kf_cont.comp ((sx_cont b S.h0 S.hb Y S.hYA hX0.le hXY).pow 5) hmaps
  have hder : ∀ x ∈ Set.Ioo 0 X, HasDerivAt (fun x => f x - 5 * x) 0 x := by
    intro x hx
    have h1 : HasDerivAt (fun x => f x - 5 * x) (5 - 5 * 1) x :=
      (S.sx_deriv_val hX0 hX5 hx.1 hx.2).sub ((hasDerivAt_id x).const_mul 5)
    exact h1.congr_deriv (by norm_num)
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero (f := fun x => f x - 5 * x)
    (s := Set.Ioo 0 X) isPreconnected_Ioo (fun x hx => (hder x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hder x hx).deriv)
  have hext : Set.EqOn (fun x => f x - 5 * x) (fun _ => c) (Set.Icc 0 X) := by
    refine Set.EqOn.of_subset_closure (s := Set.Ioo 0 X) hc ?_ continuousOn_const Set.Ioo_subset_Icc_self ?_
    · exact hcont.sub (continuousOn_const.mul continuousOn_id)
    · rw [closure_Ioo hX0.ne]
  have h0c : c = 0 := by
    have := hext (show (0:ℝ) ∈ Set.Icc 0 X from ⟨le_rfl, hX0.le⟩)
    simp only [hf, sx_zero] at this
    simp [Kf] at this
    linarith
  have hX := hext (show X ∈ Set.Icc 0 X from ⟨hX0.le, le_rfl⟩)
  have hsX : sx b X ^ 5 = 1 := by
    have := sx_pow b S.h0 S.h S.hb Y S.hYA hX0.le hXY
    rw [hX5, S.BvY] at this
    simpa using this
  simp only [hf, hsX, h0c] at hX
  linarith

lemma main_Y (b : ℕ → ℝ) (h0 : b 0 = 0) (h : omS b ^ 5 + PowerSeries.X * sgS b ^ 5 = 1) :
    ∃ Y : ℝ, Setup b Y ∧ Y = X0 ^ 5 := by
  have hb := v1 b h0 h
  obtain ⟨Y, hYpos, hYA, hsup⟩ := exists_Y b h0 h hb
  have S : Setup b Y := ⟨h0, h, hb, hYpos, hYA, hsup⟩
  refine ⟨Y, S, ?_⟩
  set X := Y ^ ((1 : ℝ) / 5) with hXdef
  have hX0 : 0 < X := Real.rpow_pos_of_pos hYpos _
  have hX5 : X ^ 5 = Y := by
    rw [hXdef, ← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]; norm_num
  have h5 := S.five_X hX0 hX5
  have hK : Kf 1 = Real.pi / Real.sin (Real.pi / 5) := by
    unfold Kf; exact gb_val
  have hXX : X = X0 := by
    unfold X0
    rw [hK, div_eq_iff (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'] at h5
    have : Real.sin (Real.pi / 5) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
    field_simp
    linarith
  rw [← hXX, hX5]

theorem v2 (b : ℕ → ℝ) (h0 : b 0 = 0) (h : omS b ^ 5 + PowerSeries.X * sgS b ^ 5 = 1) :
    HasSum (fun n => b n * X0 ^ (5 * n)) 1 := by
  obtain ⟨Y, S, hY⟩ := main_Y b h0 h
  have := S.hasSum
  rw [hY] at this
  convert this using 2 with n
  rw [pow_mul]

theorem v3 (b : ℕ → ℝ) (h0 : b 0 = 0) (h : omS b ^ 5 + PowerSeries.X * sgS b ^ 5 = 1) :
    HasSum (fun n => PowerSeries.coeff n (sgS b) * X0 ^ (5 * n)) (1 / X0) := by
  obtain ⟨Y, S, hY⟩ := main_Y b h0 h
  have hX0 : 0 < X0 := by
    unfold X0
    have := Real.sin_pos_of_pos_of_lt_pi (x := Real.pi / 5) (by positivity) (by linarith [Real.pi_pos])
    positivity
  have hsg := Sm_sg b h0 S.hb Y S.hYA S.hY0.le le_rfl
  have hsum : Summable fun n => PowerSeries.coeff n (sgS b) * Y ^ n := hsg.of_norm
  have hev := EVAL b h0 h S.hb Y S.hYA S.hY0.le le_rfl
  rw [S.BvY] at hev
  have hE : Ev (sgS b) Y = 1 / X0 := by
    have h1 : Y * Ev (sgS b) Y ^ 5 = 1 := by simpa using hev
    have h2 : Ev (sgS b) Y ^ 5 = (1 / X0) ^ 5 := by
      rw [div_pow, one_pow, ← hY]
      exact (eq_div_iff S.hY0.ne').mpr (by linarith)
    exact (Odd.strictMono_pow (by decide : Odd 5)).injective h2
  have : HasSum (fun n => PowerSeries.coeff n (sgS b) * Y ^ n) (Ev (sgS b) Y) := hsum.hasSum
  rw [hE, hY] at this
  convert this using 2 with n
  rw [pow_mul]
end SNV

end

section
open Finset Filter Topology PowerSeries

namespace SN

abbrev PS := PowerSeries ℝ

/-! ### the substitution y = x^5 -/

noncomputable def ph (f : PS) : PS := PowerSeries.mk fun k => if 5 ∣ k then coeff (k / 5) f else 0

lemma ph_coeff (f : PS) (k : ℕ) : coeff k (ph f) = if 5 ∣ k then coeff (k / 5) f else 0 := by unfold ph; rw [coeff_mk]
lemma ph_coeff5 (f : PS) (k : ℕ) : coeff (5 * k) (ph f) = coeff k f := by
  rw [ph_coeff, if_pos (Dvd.intro k rfl), Nat.mul_div_cancel_left _ (by norm_num)]
lemma ph_inj {f g : PS} (h : ph f = ph g) : f = g := by
  ext k; rw [← ph_coeff5 f, ← ph_coeff5 g, h]
lemma ph_add (f g : PS) : ph (f + g) = ph f + ph g := by
  ext k; rw [map_add, ph_coeff, ph_coeff, ph_coeff]; split_ifs <;> simp
lemma ph_one : ph 1 = 1 := by
  ext k; rw [ph_coeff, coeff_one, coeff_one]
  split_ifs with h1 h2 h3 h3 <;> first | rfl | omega
lemma ph_mul (f g : PS) : ph (f * g) = ph f * ph g := by
  ext k
  rw [ph_coeff, coeff_mul (n := k) (ph f) (ph g), Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (ph f) * coeff j (ph g))]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ (by norm_num), coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * coeff j g)]
    symm
    rw [← sum_subset (s₁ := (range (m + 1)).image (fun i => 5 * i))]
    · rw [sum_image (by intro a _ b _ h; simp only at h; omega)]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [ph_coeff5, ← Nat.mul_sub, ph_coeff5]
    · intro i hi
      rw [mem_image] at hi
      obtain ⟨j, hj, rfl⟩ := hi
      rw [mem_range] at hj ⊢; omega
    · intro i hi hni
      rw [ph_coeff, if_neg, zero_mul]
      rintro ⟨j, rfl⟩
      apply hni
      rw [mem_image]
      rw [mem_range] at hi
      exact ⟨j, mem_range.2 (by omega), rfl⟩
  · symm
    refine sum_eq_zero fun i hi => ?_
    rw [mem_range] at hi
    rw [ph_coeff, ph_coeff]
    by_cases h1 : 5 ∣ i
    · rw [if_neg (c := 5 ∣ k - i) (fun h2 => h (by have := Nat.dvd_add h1 h2; rwa [Nat.add_sub_cancel' (by omega)] at this)), mul_zero]
    · rw [if_neg h1, zero_mul]
lemma ph_pow (f : PS) (n : ℕ) : ph (f ^ n) = ph f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ph_one]
  | succ n ih => rw [pow_succ, pow_succ, ph_mul, ih]
lemma ph_X : ph X = X ^ 5 := by
  ext k; rw [ph_coeff, coeff_X, coeff_X_pow]
  split_ifs with h1 h2 h3 h3 <;> first | rfl | omega

/-! ### the equations in y -/

section s1
variable (a : ℕ → ℚ)

noncomputable def Sr : PS := (OMA.S_oeis_a258924.S a).map (algebraMap ℚ ℝ)
noncomputable def sg : PS := PowerSeries.mk fun n => (a n : ℝ) / ((5 * n + 1).factorial : ℝ)
noncomputable def om : PS := PowerSeries.mk fun n => (a n : ℝ) / ((5 * n).factorial : ℝ)

lemma Sr_eq : Sr a = X * ph (sg a) := by
  ext k
  unfold Sr OMA.S_oeis_a258924.S
  rw [coeff_map, coeff_mk]
  rcases k with _ | k
  · rw [coeff_zero_X_mul]; simp
  · rw [coeff_succ_X_mul, ph_coeff]
    by_cases h : 5 ∣ k
    · obtain ⟨m, rfl⟩ := h
      rw [if_pos (by omega), if_pos (Dvd.intro m rfl)]
      unfold sg
      rw [coeff_mk]
      have e1 : (5 * m + 1) / 5 = m := by omega
      have e2 : 5 * m / 5 = m := by omega
      rw [e1, e2, map_div₀, map_natCast]; rfl
    · rw [if_neg (by omega), if_neg h]; simp

lemma dSr : derivative ℝ (Sr a) = ph (om a) := by
  rw [Sr_eq]
  ext k
  rw [coeff_derivative, coeff_succ_X_mul, ph_coeff, ph_coeff]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    have e2 : 5 * m / 5 = m := by omega
    rw [e2]; unfold sg om
    rw [coeff_mk, coeff_mk, Nat.factorial_succ]; push_cast
    have : ((5 * m).factorial : ℝ) ≠ 0 := by positivity
    have : 5 * (m:ℝ) + 1 ≠ 0 := by positivity
    field_simp
  · simp

variable (h : (PowerSeries.derivative ℚ (OMA.S_oeis_a258924.S a)) ^ 5 + (OMA.S_oeis_a258924.S a) ^ 5 = 1)
include h

lemma E1 : om a ^ 5 + X * sg a ^ 5 = 1 := by
  apply ph_inj
  rw [ph_add, ph_pow, ph_mul, ph_X, ph_pow, ph_one, ← dSr]
  have h1 := congrArg (PowerSeries.map (algebraMap ℚ ℝ)) h
  rw [map_add, map_pow, map_pow, map_one] at h1
  have h2 : PowerSeries.map (algebraMap ℚ ℝ) (PowerSeries.derivative ℚ (OMA.S_oeis_a258924.S a)) = derivative ℝ (Sr a) := by
    ext k
    unfold Sr
    rw [coeff_map, coeff_derivative, coeff_derivative, coeff_map]; simp
  rw [h2] at h1
  have h3 : PowerSeries.map (algebraMap ℚ ℝ) (OMA.S_oeis_a258924.S a) = X * ph (sg a) := Sr_eq a
  rw [h3] at h1
  rw [← h1]; ring

omit h in
lemma E2 : om a = sg a + 5 * (X * derivative ℝ (sg a)) := by
  ext k
  rw [map_add, show (5 : PS) = C (5:ℝ) from (map_ofNat C 5).symm, coeff_C_mul]
  rcases k with _ | k
  · rw [coeff_zero_X_mul]; unfold om sg; simp
  · rw [coeff_succ_X_mul, coeff_derivative]
    unfold om sg
    rw [coeff_mk, coeff_mk, Nat.factorial_succ (5 * (k + 1))]; push_cast
    have : ((5 * (k + 1)).factorial : ℝ) ≠ 0 := by positivity
    have : 5 * ((k:ℝ) + 1) + 1 ≠ 0 := by positivity
    field_simp; ring

lemma om0 : coeff 0 (om a) = 1 := by
  have h1 := congrArg (coeff 0) (E1 a h)
  rw [map_add, coeff_zero_X_mul, add_zero, coeff_one, if_pos rfl, coeff_zero_eq_constantCoeff_apply, map_pow] at h1
  rw [coeff_zero_eq_constantCoeff_apply]
  have hodd : Odd 5 := ⟨2, rfl⟩
  exact hodd.strictMono_pow.injective (by simpa using h1)

lemma a0 : a 0 = 1 := by
  have := om0 a h
  unfold om at this
  rw [coeff_mk] at this
  simp at this; exact_mod_cast this

lemma om_ne : om a ≠ 0 := by
  intro h0
  have := om0 a h
  rw [h0] at this; simp at this


end s1

/-! ### absolutely summable series -/

def L1 (f : PS) : Prop := Summable fun n => |coeff n f|
noncomputable def ev (f : PS) : ℝ := ∑' n, coeff n f
noncomputable def nm (f : PS) : ℝ := ∑' n, |coeff n f|

lemma L1.add {f g : PS} (hf : L1 f) (hg : L1 g) : L1 (f + g) :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => by rw [map_add]; exact abs_add_le _ _) (Summable.add hf hg)
lemma L1.cmul {f : PS} (hf : L1 f) (c : ℝ) : L1 (C c * f) := by
  unfold L1; simp_rw [coeff_C_mul, abs_mul]; exact Summable.mul_left _ hf
lemma L1.neg {f : PS} (hf : L1 f) : L1 (-f) := by unfold L1; simp only [map_neg, abs_neg]; exact hf
lemma L1.mul {f g : PS} (hf : L1 f) (hg : L1 g) : L1 (f * g) := by
  have h := summable_norm_sum_mul_antidiagonal_of_summable_norm (f := fun n => coeff n f) (g := fun n => coeff n g) hf hg
  unfold L1; simp_rw [coeff_mul]; exact h
lemma L1.pow {f : PS} (hf : L1 f) (k : ℕ) : L1 (f ^ (k + 1)) := by
  induction k with
  | zero => rw [zero_add, pow_one]; exact hf
  | succ k ih => rw [pow_succ]; exact ih.mul hf
lemma ev_mul {f g : PS} (hf : L1 f) (hg : L1 g) : ev (f * g) = ev f * ev g := by
  have h := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (f := fun n => coeff n f) (g := fun n => coeff n g) hf hg
  unfold ev; rw [h]; simp_rw [coeff_mul]
lemma ev_pow {f : PS} (hf : L1 f) (k : ℕ) : ev (f ^ (k + 1)) = ev f ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ f, ev_mul (hf.pow k) hf, ih, ← pow_succ]
lemma nm_mul {f g : PS} (hf : L1 f) (hg : L1 g) : nm (f * g) ≤ nm f * nm g := by
  have h := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (f := fun n => |coeff n f|) (g := fun n => |coeff n g|) hf.abs hg.abs
  have h2 := (summable_norm_sum_mul_antidiagonal_of_summable_norm (f := fun n => |coeff n f|) (g := fun n => |coeff n g|) hf.abs hg.abs).of_norm
  unfold nm; rw [h]
  refine Summable.tsum_le_tsum (fun n => ?_) (hf.mul hg) h2
  rw [coeff_mul]
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun x _ => abs_mul _ _))
lemma nm_nonneg (f : PS) : 0 ≤ nm f := tsum_nonneg fun _ => abs_nonneg _

/-- tails -/
lemma TL (f : ℕ → ℝ) (hf : ∀ m, 0 ≤ f m) (h : Summable fun m : ℕ => ((m:ℝ) + 1) * f m) :
    Summable (fun p : ℕ × ℕ => f (p.1 + p.2)) ∧ ∑' p : ℕ × ℕ, f (p.1 + p.2) = ∑' m : ℕ, ((m:ℝ) + 1) * f m := by
  have hs : ∀ m : ℕ, ∑ x : antidiagonal m, f (x.1.1 + x.1.2) = ((m:ℝ) + 1) * f m := by
    intro m
    rw [Finset.sum_coe_sort (antidiagonal m) (fun p => f (p.1 + p.2))]
    rw [sum_congr rfl fun p hp => by rw [Finset.HasAntidiagonal.mem_antidiagonal.1 hp], sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]; push_cast; rfl
  have h1 : Summable (fun x : (Σ m : ℕ, antidiagonal m) => f (x.2.1.1 + x.2.1.2)) := by
    refine (summable_sigma_of_nonneg fun x => hf _).2 ⟨fun m => ⟨_, hasSum_fintype _⟩, ?_⟩
    refine h.congr fun m => ?_
    rw [tsum_fintype, hs]
  have h2 : Summable (fun p : ℕ × ℕ => f (p.1 + p.2)) := (Equiv.summable_iff Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (f := fun p : ℕ × ℕ => f (p.1 + p.2))).1 h1
  refine ⟨h2, ?_⟩
  rw [← Equiv.tsum_eq Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (fun p : ℕ × ℕ => f (p.1 + p.2))]
  have h3 := Summable.tsum_sigma' (f := fun x : (Σ m : ℕ, antidiagonal m) => f (x.2.1.1 + x.2.1.2)) (fun m => ⟨_, hasSum_fintype _⟩) h1
  refine h3.trans (tsum_congr fun m => ?_)
  rw [tsum_fintype, hs]

lemma nconv (f g : ℕ → ℝ) (hf : Summable fun n => |f n|) (hg : Summable fun n => |g n|) (h1 : Tendsto (fun n : ℕ => (n:ℝ) * |f n|) atTop (𝓝 0)) (h2 : Tendsto (fun n : ℕ => (n:ℝ) * |g n|) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n:ℝ) * |∑ k ∈ range (n + 1), f k * g (n - k)|) atTop (𝓝 0) := by
  set A := ∑' n, |f n| with hA
  set B := ∑' n, |g n| with hB
  have hA0 : 0 ≤ A := tsum_nonneg fun _ => abs_nonneg _
  have hB0 : 0 ≤ B := tsum_nonneg fun _ => abs_nonneg _
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ := ε / (4 * (A + B + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 h1 δ hδ0
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.1 h2 δ hδ0
  refine ⟨2 * (N1 + N2) + 1, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have key : ∀ k ∈ range (n + 1), (n:ℝ) * |f k * g (n - k)| ≤ 2 * δ * |g (n - k)| + 2 * δ * |f k| := by
    intro k hk
    rw [mem_range] at hk
    rw [abs_mul]
    by_cases hc : n ≤ 2 * k
    · have h3 := hN1 k (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h3
      have h4 : (n:ℝ) ≤ 2 * k := by exact_mod_cast hc
      have h5 : (n:ℝ) * |f k| ≤ 2 * δ := by have := mul_le_mul_of_nonneg_right h4 (abs_nonneg (f k)); linarith
      have := mul_le_mul_of_nonneg_right h5 (abs_nonneg (g (n - k)))
      have h6 : 0 ≤ 2 * δ * |f k| := by positivity
      linarith
    · have h3 := hN2 (n - k) (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h3
      have h4 : (n:ℝ) ≤ 2 * ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n - k))
      have h5 : (n:ℝ) * |g (n - k)| ≤ 2 * δ := by have := mul_le_mul_of_nonneg_right h4 (abs_nonneg (g (n - k))); linarith
      have := mul_le_mul_of_nonneg_right h5 (abs_nonneg (f k))
      have h6 : 0 ≤ 2 * δ * |g (n - k)| := by positivity
      linarith
  have hsf : ∑ k ∈ range (n + 1), |f k| ≤ A := hf.sum_le_tsum _ fun _ _ => abs_nonneg _
  have hsg : ∑ k ∈ range (n + 1), |g (n - k)| ≤ B := by
    have := sum_range_reflect (fun k => |g k|) (n + 1)
    simp only [Nat.add_sub_cancel] at this
    rw [this]; exact hg.sum_le_tsum _ fun _ _ => abs_nonneg _
  calc (n:ℝ) * |∑ k ∈ range (n + 1), f k * g (n - k)| ≤ n * ∑ k ∈ range (n + 1), |f k * g (n - k)| := mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hn0.le
    _ = ∑ k ∈ range (n + 1), (n:ℝ) * |f k * g (n - k)| := by rw [mul_sum]
    _ ≤ ∑ k ∈ range (n + 1), (2 * δ * |g (n - k)| + 2 * δ * |f k|) := sum_le_sum key
    _ = 2 * δ * ∑ k ∈ range (n + 1), |g (n - k)| + 2 * δ * ∑ k ∈ range (n + 1), |f k| := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ 2 * δ * B + 2 * δ * A := by gcongr
    _ < ε := by
        have : δ * (4 * (A + B + 1)) = ε := by rw [hδ]; field_simp
        nlinarith

lemma nconv' (f g : PS) (hf : L1 f) (hg : L1 g) (h1 : Tendsto (fun n : ℕ => (n:ℝ) * |coeff n f|) atTop (𝓝 0)) (h2 : Tendsto (fun n : ℕ => (n:ℝ) * |coeff n g|) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n:ℝ) * |coeff n (f * g)|) atTop (𝓝 0) := by
  have := nconv _ _ hf hg h1 h2
  refine this.congr fun n => ?_
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * coeff j g)]

lemma L1_deriv_n {f : PS} (hf : L1 (derivative ℝ f)) : Tendsto (fun n : ℕ => (n:ℝ) * |coeff n f|) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have := hf.tendsto_atTop_zero
  refine this.congr fun n => ?_
  rw [coeff_derivative, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ) + 1)]; push_cast; ring

/-- inverse of a series with dominant constant term -/
lemma neumann (K : PS) (h0 : coeff 0 K = 1) (q : ℝ) (hq : q < 1) (hs : ∀ N, ∑ k ∈ Icc 1 N, |coeff k K| ≤ q) : L1 K⁻¹ ∧ K * K⁻¹ = 1 := by
  have hc : constantCoeff K ≠ 0 := by rw [← coeff_zero_eq_constantCoeff_apply, h0]; norm_num
  have hKJ : K * K⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hc
  refine ⟨?_, hKJ⟩
  set J := K⁻¹ with hJ
  have hshift : ∀ (n : ℕ) (F : ℕ → ℝ), ∑ k ∈ Icc 1 n, F k = ∑ k ∈ range n, F (k + 1) := by
    intro n F
    induction n with
    | zero => simp
    | succ N ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]
  have hrec : ∀ n, |coeff n J| ≤ (if n = 0 then 1 else 0) + ∑ k ∈ Icc 1 n, |coeff k K| * |coeff (n - k) J| := by
    intro n
    have h := congrArg (coeff n) hKJ
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i K * coeff j J), sum_range_succ', coeff_one] at h
    simp only [Nat.sub_zero, h0, one_mul] at h
    rw [hshift]
    have h2 : coeff n J = (if n = 0 then 1 else 0) - ∑ k ∈ range n, coeff (k + 1) K * coeff (n - (k + 1)) J := by linarith
    rw [h2]
    refine (abs_sub _ _).trans (add_le_add ?_ ((abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun k _ => abs_mul _ _))))
    split_ifs <;> simp
  refine summable_of_sum_range_le (c := 1 / (1 - q)) (fun _ => abs_nonneg _) fun N => ?_
  set Z := ∑ n ∈ range N, |coeff n J| with hZ
  have hZ0 : 0 ≤ Z := sum_nonneg fun _ _ => abs_nonneg _
  have h1 : Z ≤ 1 + ∑ n ∈ range N, ∑ k ∈ Icc 1 n, |coeff k K| * |coeff (n - k) J| := by
    calc Z ≤ ∑ n ∈ range N, ((if n = 0 then (1:ℝ) else 0) + ∑ k ∈ Icc 1 n, |coeff k K| * |coeff (n - k) J|) := sum_le_sum fun n _ => hrec n
      _ ≤ _ := by
        rw [sum_add_distrib, sum_ite_eq']
        refine add_le_add ?_ le_rfl
        split_ifs <;> norm_num
  have h2 : ∑ n ∈ range N, ∑ k ∈ Icc 1 n, |coeff k K| * |coeff (n - k) J| ≤ (∑ k ∈ Icc 1 N, |coeff k K|) * Z := by
    rw [hZ, sum_mul_sum, sum_sigma', ← sum_product']
    have hinj : Set.InjOn (fun x : (_ : ℕ) × ℕ => (x.2, x.1 - x.2)) ((range N).sigma (fun n => Icc 1 n) : Finset _) := by
      rintro ⟨n, l⟩ h ⟨n', l'⟩ h' e
      rw [mem_coe, mem_sigma, mem_Icc] at h h'
      simp only [Prod.mk.injEq] at e h h'
      obtain ⟨rfl, e2⟩ := e
      have : n = n' := by omega
      subst this; rfl
    have e1 : ∑ x ∈ (range N).sigma (fun n => Icc 1 n), |coeff x.2 K| * |coeff (x.1 - x.2) J| = ∑ y ∈ ((range N).sigma (fun n => Icc 1 n)).image (fun x : (_ : ℕ) × ℕ => (x.2, x.1 - x.2)), |coeff y.1 K| * |coeff y.2 J| := by
      rw [sum_image hinj]
    rw [e1]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
    intro y hy
    rw [mem_image] at hy
    obtain ⟨⟨n, l⟩, h, rfl⟩ := hy
    rw [mem_sigma, mem_range, mem_Icc] at h
    rw [mem_product, mem_Icc, mem_range]
    simp only at h ⊢
    omega
  have h3 := mul_le_mul_of_nonneg_right (hs N) hZ0
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- solutions of `E' = M E` with summable `M` -/
lemma gron (E M : PS) (hM : L1 M) (hE : derivative ℝ E = M * E) : L1 E := by
  set m := nm M with hm
  have hrec : ∀ n : ℕ, ((n:ℝ) + 1) * |coeff (n + 1) E| ≤ ∑ k ∈ range (n + 1), |coeff k M| * |coeff (n - k) E| := by
    intro n
    have h := congrArg (coeff n) hE
    rw [coeff_derivative, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i M * coeff j E)] at h
    have h2 : ((n:ℝ) + 1) * |coeff (n + 1) E| = |coeff (n + 1) E * ((n:ℝ) + 1)| := by rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ) + 1), mul_comm]
    rw [h2, h]
    exact (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun k _ => abs_mul _ _))
  refine summable_of_sum_range_le (c := |coeff 0 E| * Real.exp m) (fun _ => abs_nonneg _) fun N => ?_
  rcases N with _ | N
  · simp; positivity
  set T : ℝ → ℝ := fun x => ∑ n ∈ range (N + 1), |coeff n E| * x ^ n with hT
  set T' : ℝ → ℝ := fun x => ∑ n ∈ range (N + 1), |coeff n E| * (n * x ^ (n - 1)) with hT'
  have dT : ∀ x, HasDerivAt T (T' x) x := fun x => HasDerivAt.fun_sum fun n _ => (hasDerivAt_pow n x).const_mul _
  have hle : ∀ x ∈ Set.Icc (0:ℝ) 1, T' x ≤ m * T x := by
    intro x hx
    have hx0 := hx.1
    have e1 : T' x = ∑ n ∈ range N, ((n:ℝ) + 1) * |coeff (n + 1) E| * x ^ n := by
      simp only [hT']
      rw [sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
      refine sum_congr rfl fun n _ => ?_
      rw [Nat.add_sub_cancel]; push_cast; ring
    rw [e1]
    calc _ ≤ ∑ n ∈ range N, ∑ k ∈ range (n + 1), |coeff k M| * (|coeff (n - k) E| * x ^ (n - k)) := by
          refine sum_le_sum fun n _ => ?_
          refine (mul_le_mul_of_nonneg_right (hrec n) (by positivity)).trans ?_
          rw [sum_mul]
          refine sum_le_sum fun k hk => ?_
          rw [mem_range] at hk
          have : x ^ n ≤ x ^ (n - k) := pow_le_pow_of_le_one hx0 hx.2 (Nat.sub_le _ _)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (abs_nonneg _)) (abs_nonneg _)
      _ ≤ (∑ k ∈ range (N + 1), |coeff k M|) * T x := by
          simp only [hT]
          rw [sum_mul_sum, sum_sigma', ← sum_product']
          have hinj : Set.InjOn (fun x : (_ : ℕ) × ℕ => (x.2, x.1 - x.2)) ((range N).sigma (fun n => range (n + 1)) : Finset _) := by
            rintro ⟨n, l⟩ h ⟨n', l'⟩ h' e
            rw [mem_coe, mem_sigma, mem_range, mem_range] at h h'
            simp only [Prod.mk.injEq] at e h h'
            obtain ⟨rfl, e2⟩ := e
            have : n = n' := by omega
            subst this; rfl
          have e1 : ∑ y ∈ (range N).sigma (fun n => range (n + 1)), |coeff y.2 M| * (|coeff (y.1 - y.2) E| * x ^ (y.1 - y.2)) = ∑ y ∈ ((range N).sigma (fun n => range (n + 1))).image (fun x : (_ : ℕ) × ℕ => (x.2, x.1 - x.2)), |coeff y.1 M| * (|coeff y.2 E| * x ^ y.2) := by
            rw [sum_image hinj]
          rw [e1]
          refine sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (pow_nonneg hx0 _))
          intro y hy
          rw [mem_image] at hy
          obtain ⟨⟨n, l⟩, h, rfl⟩ := hy
          rw [mem_sigma, mem_range, mem_range] at h
          rw [mem_product, mem_range, mem_range]
          simp only at h ⊢
          omega
      _ ≤ m * T x := by
          refine mul_le_mul_of_nonneg_right (hM.sum_le_tsum _ fun _ _ => abs_nonneg _) ?_
          exact sum_nonneg fun n _ => mul_nonneg (abs_nonneg _) (pow_nonneg hx0 _)
  have hanti : AntitoneOn (fun x => T x * Real.exp (-(m * x))) (Set.Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => T' x * Real.exp (-(m * x)) + T x * (Real.exp (-(m * x)) * -(m * 1))) (convex_Icc 0 1) ?_ ?_ ?_
    · refine ContinuousOn.mul (fun x _ => (dT x).continuousAt.continuousWithinAt) (by fun_prop)
    · intro x _
      exact ((dT x).mul (((hasDerivAt_id x).const_mul m).fun_neg.exp)).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have h1 := hle x ⟨hx.1.le, hx.2.le⟩
      have h2 := Real.exp_pos (-(m * x))
      nlinarith
  have h01 := hanti (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at h01
  have hT1 : T 1 = ∑ n ∈ range (N + 1), |coeff n E| := by simp [hT]
  have hT0 : T 0 = |coeff 0 E| := by
    simp only [hT]
    rw [sum_eq_single 0]
    · simp
    · intro n _ hn; simp [hn]
    · simp
  rw [hT1, hT0, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)] at h01
  exact h01

/-! ### the singular factor -/

noncomputable def gc : ℕ → ℝ
  | 0 => 1
  | n + 1 => gc n * ((n:ℝ) - 1/4) / (n + 1)
noncomputable def gs : PS := PowerSeries.mk gc

lemma gs_ode : (1 - X) * derivative ℝ gs = -(C (1/4)) * gs := by
  ext n
  rw [sub_mul, one_mul, map_sub, neg_mul, map_neg, coeff_C_mul]
  unfold gs
  rcases n with _ | n
  · rw [coeff_zero_X_mul, coeff_derivative, coeff_mk, coeff_mk]; simp [gc]
  · rw [coeff_succ_X_mul, coeff_derivative, coeff_derivative, coeff_mk, coeff_mk]
    have e : gc (n + 1 + 1) = gc (n + 1) * (((n + 1 : ℕ) : ℝ) - 1/4) / ((n + 1 : ℕ) + 1) := rfl
    rw [e]; push_cast
    have : (n:ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp; ring

lemma gc_prod (n : ℕ) : gc n = (∏ j ∈ range n, ((j:ℝ) - 1/4)) / n.factorial := by
  induction n with
  | zero => simp [gc]
  | succ n ih =>
    have e : gc (n + 1) = gc n * ((n:ℝ) - 1/4) / (n + 1) := rfl
    rw [e, ih, prod_range_succ, Nat.factorial_succ]; push_cast
    generalize ∏ x ∈ range n, ((x:ℝ) - 1/4) = P
    field_simp

lemma Gq : Real.Gamma (-(1/4)) ≠ 0 := by
  refine Real.Gamma_ne_zero fun m => ?_
  intro h
  have h2 : (m:ℝ) = 1/4 := by linarith
  have h3 : ((4 * m : ℕ) : ℝ) = ((1:ℕ) : ℝ) := by push_cast; linarith
  have : 4 * m = 1 := by exact_mod_cast h3
  omega

lemma gc_lim : Tendsto (fun n : ℕ => (n:ℝ) ^ ((5:ℝ)/4) * gc n) atTop (𝓝 (Real.Gamma (-(1/4)))⁻¹) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h1 := (Real.GammaSeq_tendsto_Gamma (-(1/4))).inv₀ Gq
  have h2 : Tendsto (fun n : ℕ => (((n:ℝ) + 1) / n) ^ ((1:ℝ)/4)) atTop (𝓝 1) := by
    have h3 : Tendsto (fun n : ℕ => ((n:ℝ) + 1) / n) atTop (𝓝 1) := by
      have h4 : Tendsto (fun n : ℕ => (1:ℝ) + 1 / n) atTop (𝓝 (1 + 0)) := tendsto_one_div_atTop_nhds_zero_nat.const_add 1
      rw [add_zero] at h4
      refine h4.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
    have := h3.rpow_const (p := (1:ℝ)/4) (Or.inl one_ne_zero)
    rwa [Real.one_rpow] at this
  have h := h1.mul h2
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (0:ℝ) < (n:ℝ) + 1 := by positivity
  unfold Real.GammaSeq
  rw [gc_prod, Nat.factorial_succ]
  have e1 : ∏ j ∈ range (n + 1), (-(1/4) + (j:ℝ)) = ∏ j ∈ range (n + 1), ((j:ℝ) - 1/4) := prod_congr rfl fun j _ => by ring
  rw [e1, Real.div_rpow hn1.le hn0.le, Real.rpow_neg hn0.le]
  have e2 : ((n + 1 : ℕ) : ℝ) ^ ((5:ℝ)/4) = ((n:ℝ) + 1) * ((n:ℝ) + 1) ^ ((1:ℝ)/4) := by
    push_cast
    rw [show (5:ℝ)/4 = 1 + 1/4 by norm_num, Real.rpow_add hn1, Real.rpow_one]
  rw [e2]
  have h5 : (0:ℝ) < (n:ℝ) ^ ((1:ℝ)/4) := by positivity
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [inv_div]
  push_cast
  generalize ∏ j ∈ range (n + 1), ((j:ℝ) - 1/4) = P
  field_simp

lemma gs_L1 : L1 gs ∧ ∃ G : ℝ, 0 < G ∧ ∀ n : ℕ, |gc n| * ((n:ℝ) + 1) ^ ((5:ℝ)/4) ≤ G := by
  have hb : ∃ G : ℝ, 0 < G ∧ ∀ n : ℕ, |gc n| * ((n:ℝ) + 1) ^ ((5:ℝ)/4) ≤ G := by
    obtain ⟨B, hB⟩ := gc_lim.norm.bddAbove_range
    refine ⟨max 1 (4 * B), by positivity, fun n => ?_⟩
    rcases Nat.eq_zero_or_pos n with h0 | hp
    · subst h0; refine le_trans (le_of_eq ?_) (le_max_left _ _); simp [gc]
    · have h := hB ⟨n, rfl⟩
      have hn0 : (0:ℝ) < n := by exact_mod_cast hp
      have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hp
      simp only at h
      rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs] at h
      refine le_trans ?_ (le_max_right _ _)
      have h2 : ((n:ℝ) + 1) ^ ((5:ℝ)/4) ≤ 4 * (n:ℝ) ^ ((5:ℝ)/4) := by
        calc ((n:ℝ) + 1) ^ ((5:ℝ)/4) ≤ (2 * n) ^ ((5:ℝ)/4) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
          _ = 2 ^ ((5:ℝ)/4) * (n:ℝ) ^ ((5:ℝ)/4) := Real.mul_rpow (by norm_num) hn0.le
          _ ≤ 4 * (n:ℝ) ^ ((5:ℝ)/4) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              calc (2:ℝ) ^ ((5:ℝ)/4) ≤ 2 ^ (2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 4 := by norm_num
      have := mul_le_mul_of_nonneg_left h2 (abs_nonneg (gc n))
      linarith
  refine ⟨?_, hb⟩
  obtain ⟨G, hG0, hG⟩ := hb
  have hs : Summable (fun n : ℕ => G * (1 / ((n:ℝ) + 1) ^ ((5:ℝ)/4))) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 (show (1:ℝ) < 5/4 by norm_num))
    refine (this.mul_left G).congr fun n => ?_
    push_cast; rfl
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) hs
  unfold gs; rw [coeff_mk, mul_one_div, le_div_iff₀ (by positivity)]
  exact hG n

/-- transfer to the product -/
lemma transfer (E : PS) (hE : L1 E) (h2 : Tendsto (fun n : ℕ => (n:ℝ) ^ 2 * |coeff n E|) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n:ℝ) ^ ((5:ℝ)/4) * coeff n (gs * E)) atTop (𝓝 ((Real.Gamma (-(1/4)))⁻¹ * ev E)) := by
  obtain ⟨hgL, G, hG0, hG⟩ := gs_L1
  obtain ⟨A, hA⟩ := h2.bddAbove_range
  have hA' : ∀ n : ℕ, (n:ℝ) ^ 2 * |coeff n E| ≤ A := fun n => hA ⟨n, rfl⟩
  have hA0 : 0 ≤ A := by have := hA' 0; simpa using this
  set γ := (Real.Gamma (-(1/4)))⁻¹ with hγ
  have hgn : ∀ n : ℕ, (n:ℝ) ^ ((5:ℝ)/4) * |gc n| ≤ G := by
    intro n
    refine le_trans ?_ (hG n)
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)) (abs_nonneg _)
  set F : ℕ → ℕ → ℝ := fun n j => if 2 * j ≤ n then coeff j E * ((n:ℝ) ^ ((5:ℝ)/4) * gc (n - j)) else 0 with hF
  have hmain : Tendsto (fun n => ∑' j, F n j) atTop (𝓝 (∑' j, coeff j E * γ)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun j => |coeff j E| * (4 * G)) (Summable.mul_right _ hE) (fun j => ?_) (Eventually.of_forall fun n j => ?_)
    · have h1 := gc_lim.comp (tendsto_sub_atTop_nat j)
      have h3 : Tendsto (fun n : ℕ => ((n:ℝ) / ((n - j : ℕ) : ℝ)) ^ ((5:ℝ)/4)) atTop (𝓝 1) := by
        have h4 : Tendsto (fun n : ℕ => (n:ℝ) / ((n - j : ℕ) : ℝ)) atTop (𝓝 1) := by
          rw [← tendsto_add_atTop_iff_nat j]
          have h5 : Tendsto (fun n : ℕ => 1 + (j:ℝ) / n) atTop (𝓝 (1 + 0)) := (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).const_add 1
          rw [add_zero] at h5
          refine h5.congr' ?_
          filter_upwards [eventually_gt_atTop 0] with n hn
          have : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
          rw [Nat.add_sub_cancel]; push_cast; field_simp
        have := h4.rpow_const (p := (5:ℝ)/4) (Or.inl one_ne_zero)
        rwa [Real.one_rpow] at this
      have h6 := ((h1.mul h3).const_mul (coeff j E))
      rw [mul_one] at h6
      refine h6.congr' ?_
      filter_upwards [eventually_gt_atTop (2 * j)] with n hn
      simp only [hF, Function.comp]
      rw [if_pos hn.le, Real.div_rpow (by positivity) (by positivity)]
      have : (0:ℝ) < ((n - j : ℕ) : ℝ) ^ ((5:ℝ)/4) := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n - j)) _
      field_simp
    · simp only [hF]
      split_ifs with hc
      · rw [norm_mul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
        have h1 : (n:ℝ) ≤ 2 * ((n - j : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n - j))
        calc (n:ℝ) ^ ((5:ℝ)/4) * |gc (n - j)| ≤ (2 * ((n - j : ℕ) : ℝ)) ^ ((5:ℝ)/4) * |gc (n - j)| := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) h1 (by norm_num)) (abs_nonneg _)
          _ = 2 ^ ((5:ℝ)/4) * (((n - j : ℕ) : ℝ) ^ ((5:ℝ)/4) * |gc (n - j)|) := by rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
          _ ≤ 4 * G := by
              refine mul_le_mul ?_ (hgn _) (by positivity) (by norm_num)
              calc (2:ℝ) ^ ((5:ℝ)/4) ≤ 2 ^ (2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 4 := by norm_num
      · rw [norm_zero]; positivity
  have hrest : Tendsto (fun n : ℕ => (n:ℝ) ^ ((5:ℝ)/4) * coeff n (gs * E) - ∑' j, F n j) atTop (𝓝 0) := by
    have hz : Tendsto (fun n : ℕ => (4 * A * nm gs) * (n:ℝ) ^ (-((3:ℝ)/4))) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop (show (0:ℝ) < 3/4 by norm_num)).comp tendsto_natCast_atTop_atTop).const_mul (4 * A * nm gs)
      rwa [mul_zero] at this
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have e1 : ∑' j, F n j = ∑ j ∈ range (n + 1), F n j := by
      refine tsum_eq_sum fun j hj => ?_
      rw [mem_range, not_lt] at hj
      simp only [hF]; rw [if_neg (by omega)]
    have e2 : coeff n (gs * E) = ∑ j ∈ range (n + 1), coeff j E * gc (n - j) := by
      rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i E * coeff j gs)]
      refine sum_congr rfl fun j _ => ?_
      unfold gs; rw [coeff_mk]
    rw [e1, e2, mul_sum, ← sum_sub_distrib, Real.norm_eq_abs]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ j ∈ range (n + 1), (4 * A * (n:ℝ) ^ (-((3:ℝ)/4))) * |gc (n - j)| := by
          refine sum_le_sum fun j hj => ?_
          rw [mem_range] at hj
          simp only [hF]
          split_ifs with hc
          · have : (n:ℝ) ^ ((5:ℝ)/4) * (coeff j E * gc (n - j)) - coeff j E * ((n:ℝ) ^ ((5:ℝ)/4) * gc (n - j)) = 0 := by ring
            rw [this, abs_zero]; positivity
          · rw [sub_zero, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ) ^ ((5:ℝ)/4)), ← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            have h3 := hA' j
            have h4 : (n:ℝ) ≤ 2 * j := by exact_mod_cast (by omega : n ≤ 2 * j)
            have h5 : (n:ℝ) ^ 2 * |coeff j E| ≤ 4 * A := by
              have : (n:ℝ) ^ 2 ≤ (2 * j) ^ 2 := pow_le_pow_left₀ hn0.le h4 2
              have := mul_le_mul_of_nonneg_right this (abs_nonneg (coeff j E))
              nlinarith
            have e3 : (n:ℝ) ^ ((5:ℝ)/4) = (n:ℝ) ^ (-((3:ℝ)/4)) * (n:ℝ) ^ 2 := by
              rw [← Real.rpow_natCast, ← Real.rpow_add hn0]; norm_num
            rw [e3, mul_assoc, mul_comm (4 * A)]
            exact mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = (4 * A * (n:ℝ) ^ (-((3:ℝ)/4))) * ∑ j ∈ range (n + 1), |gc (n - j)| := by rw [mul_sum]
      _ ≤ (4 * A * (n:ℝ) ^ (-((3:ℝ)/4))) * nm gs := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := sum_range_reflect (fun k => |gc k|) (n + 1)
          simp only [Nat.add_sub_cancel] at this
          rw [this]
          have h9 := hgL.sum_le_tsum (range (n + 1)) fun _ _ => abs_nonneg _
          refine le_trans (le_of_eq (sum_congr rfl fun k _ => ?_)) h9
          unfold gs; rw [coeff_mk]
      _ = _ := by ring
  have := hmain.add hrest
  rw [tsum_mul_right, add_zero] at this
  have e : γ * ev E = (∑' x, coeff x E) * γ := mul_comm _ _
  rw [e]
  refine this.congr fun n => ?_
  ring

lemma deriv_inv_zero (f : PS) (h : derivative ℝ f = 0) : f = C (coeff 0 f) := by
  ext n
  rw [coeff_C]
  rcases n with _ | n
  · simp
  · rw [if_neg (by omega)]
    have := congrArg (coeff n) h
    rw [coeff_derivative, map_zero] at this
    have h2 : (n:ℝ) + 1 ≠ 0 := by positivity
    exact (mul_eq_zero.1 this).resolve_right h2

lemma E_pos (E K : PS) (q : ℝ) (hEL : L1 E) (hKL : L1 K) (hE4 : E ^ 4 = K) (hE0 : coeff 0 E = 1) (hK0 : coeff 0 K = 1) (hsmall : q < 1) (hKs : ∀ N, ∑ k ∈ Icc 1 N, |coeff k K| ≤ q) : 0 < ev E := by
  -- T(x) = Σ E_n x^n on [0,1]
  set T : ℝ → ℝ := fun x => ∑' n, coeff n E * x ^ n with hTd
  have hTc : ContinuousOn T (Set.Icc 0 1) := by
    refine continuousOn_tsum (u := fun n => |coeff n E|) (fun n => by fun_prop) hEL fun n x hx => ?_
    rw [norm_mul, Real.norm_eq_abs, norm_pow, Real.norm_of_nonneg hx.1]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1 hx.2)
  have hT0 : T 0 = 1 := by
    simp only [hTd]
    rw [tsum_eq_single 0]
    · rw [pow_zero, mul_one, hE0]
    · intro n hn; rw [zero_pow hn, mul_zero]
  have hT1 : T 1 = ev E := by simp only [hTd, one_pow, mul_one]; rfl
  have hT4 : ∀ x ∈ Set.Icc (0:ℝ) 1, T x ^ 4 = ∑' n, coeff n K * x ^ n := by
    intro x hx
    have hr : L1 (rescale x E) := by
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) hEL
      rw [coeff_rescale, abs_mul, abs_pow, abs_of_nonneg hx.1]
      exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hx.1 hx.2)
    have h1 : T x = ev (rescale x E) := by
      simp only [hTd, ev]; exact tsum_congr fun n => by rw [coeff_rescale, mul_comm]
    rw [h1, ← ev_pow hr 3, ← map_pow, hE4]
    unfold ev; exact tsum_congr fun n => by rw [coeff_rescale, mul_comm]
  have hne : ∀ x ∈ Set.Icc (0:ℝ) 1, T x ≠ 0 := by
    intro x hx h0
    have h1 := hT4 x hx
    rw [h0, zero_pow (by norm_num)] at h1
    have hs : Summable fun n => |coeff n K * x ^ n| := by
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) hKL
      rw [abs_mul, abs_pow, abs_of_nonneg hx.1]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1 hx.2)
    have h2 : ∑' n, coeff n K * x ^ n = coeff 0 K + ∑' n, coeff (n + 1) K * x ^ (n + 1) := by
      rw [hs.of_abs.tsum_eq_zero_add, pow_zero, mul_one]
    have hs1 : Summable fun n => |coeff (n + 1) K| := (summable_nat_add_iff 1).2 hKL
    have h3 : |∑' n, coeff (n + 1) K * x ^ (n + 1)| ≤ q := by
      have hb : ∀ n, ‖coeff (n + 1) K * x ^ (n + 1)‖ ≤ |coeff (n + 1) K| := fun n => by
        rw [norm_mul, Real.norm_eq_abs, norm_pow, Real.norm_of_nonneg hx.1]
        exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1 hx.2)
      refine (tsum_of_norm_bounded hs1.hasSum hb).trans ?_
      refine hs1.tsum_le_of_sum_range_le fun N => ?_
      have e1 : ∀ N, ∑ k ∈ Icc 1 N, |coeff k K| = ∑ k ∈ range N, |coeff (k + 1) K| := by
        intro N
        induction N with
        | zero => simp
        | succ N ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]
      rw [← e1]; exact hKs N
    rw [h2, hK0] at h1
    have := (abs_le.1 h3).1
    linarith
  rw [← hT1]
  by_contra hc'
  push Not at hc'
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' zero_le_one hTc (show (0:ℝ) ∈ Set.Icc (T 1) (T 0) from ⟨hc', by rw [hT0]; norm_num⟩)
  exact hne x hx hx0

/-- The main analytic statement. `t n` are the normalised coefficients. -/
theorem core (w σ : PS) (c : ℝ) (hc : 0 < c) (hw0 : coeff 0 w = 1) (hσ0 : coeff 0 σ = 1) (hwL : L1 w) (hw1 : ev w = 0)
    (hσL : L1 σ) (hσd : L1 (derivative ℝ σ)) (hode : 4 * (w ^ 3 * derivative ℝ w) = -(C c * σ ^ 4))
    (hsmall : c * ((nm σ) ^ 4 - 1) < 1) :
    Tendsto (fun n : ℕ => (n:ℝ) ^ ((5:ℝ)/4) * coeff n w) atTop (𝓝 ((Real.Gamma (-(1/4)))⁻¹ * (c * ev σ ^ 4) ^ ((1:ℝ)/4))) := by
  set H := w ^ 4 with hH
  have hHd : derivative ℝ H = -(C c * σ ^ 4) := by
    rw [hH, derivative_pow, ← hode]; norm_num; ring
  have hHL : L1 H := hwL.pow 3
  have hHev : ev H = 0 := by rw [hH, ev_pow hwL 3, hw1]; norm_num
  have hσ4 : L1 (σ ^ 4) := hσL.pow 3
  have hdL : L1 (derivative ℝ H) := by rw [hHd]; exact (hσ4.cmul c).neg
  have hddL : L1 (derivative ℝ (derivative ℝ H)) := by
    have e : derivative ℝ (derivative ℝ H) = -(C (4 * c) * (σ ^ 3 * derivative ℝ σ)) := by
      rw [hHd, map_neg, Derivation.leibniz, derivative_C, derivative_pow]
      simp only [smul_eq_mul, mul_zero, add_zero]
      rw [map_mul, map_ofNat]; norm_num; ring
    rw [e]; exact (((hσL.pow 2).mul hσd).cmul _).neg
  have hH0 : coeff 0 H = 1 := by
    rw [hH, coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply, hw0, one_pow]
  -- K
  set K : PS := PowerSeries.mk fun n => ∑ j ∈ range (n + 1), coeff j H with hK
  have hHK : H = (1 - X) * K := by
    ext n
    rw [sub_mul, one_mul, map_sub, hK, coeff_mk]
    rcases n with _ | n
    · rw [coeff_zero_X_mul]; simp
    · rw [coeff_succ_X_mul, coeff_mk, sum_range_succ _ (n + 1)]; ring
  have hK0 : coeff 0 K = 1 := by rw [hK, coeff_mk, zero_add, sum_range_one, hH0]
  set f : ℕ → ℝ := fun m => |coeff (m + 1) H| with hf
  have hf0 : ∀ m, 0 ≤ f m := fun _ => abs_nonneg _
  have hfd : ∀ m : ℕ, ((m:ℝ) + 1) * f m = |coeff m (derivative ℝ H)| := by
    intro m
    rw [coeff_derivative, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (m:ℝ) + 1), mul_comm]
  have hfs : Summable fun m : ℕ => ((m:ℝ) + 1) * f m := by simp_rw [hfd]; exact hdL
  obtain ⟨hT, hTe⟩ := TL f hf0 hfs
  have hKn : ∀ n, HasSum (fun j => coeff (n + j + 1) H) (-coeff n K) := by
    intro n
    have h1 : HasSum (fun j => coeff j H) 0 := by rw [← hHev]; exact hHL.of_abs.hasSum
    have h2 := (hasSum_nat_add_iff' (n + 1)).2 h1
    rw [zero_sub] at h2
    rw [hK, coeff_mk]
    refine h2.congr_fun fun j => ?_
    congr 2; ring
  have hKabs : ∀ n, |coeff n K| ≤ ∑' j, f (n + j) := by
    intro n
    have h1 : Summable fun j => ‖coeff (n + j + 1) H‖ := hT.prod_factor n
    have h2 := norm_tsum_le_tsum_norm h1
    rw [(hKn n).tsum_eq, norm_neg] at h2
    exact h2
  have hKL : L1 K := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hKabs hT.prod
  have hKev : ev K = c * ev σ ^ 4 := by
    have hTs : Summable (fun p : ℕ × ℕ => coeff (p.1 + p.2 + 1) H) := hT.of_abs
    have e1 : ev K = -∑' p : ℕ × ℕ, coeff (p.1 + p.2 + 1) H := by
      rw [hTs.tsum_prod, ← tsum_neg]
      refine tsum_congr fun n => ?_
      rw [(hKn n).tsum_eq, neg_neg]
    have e2 : ∑' p : ℕ × ℕ, coeff (p.1 + p.2 + 1) H = ev (derivative ℝ H) := by
      rw [← Equiv.tsum_eq Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (fun p : ℕ × ℕ => coeff (p.1 + p.2 + 1) H)]
      have h1 : Summable (fun x : (Σ m : ℕ, antidiagonal m) => coeff (x.2.1.1 + x.2.1.2 + 1) H) :=
        (Equiv.summable_iff Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (f := fun p : ℕ × ℕ => coeff (p.1 + p.2 + 1) H)).2 hTs
      have h3 := Summable.tsum_sigma' (f := fun x : (Σ m : ℕ, antidiagonal m) => coeff (x.2.1.1 + x.2.1.2 + 1) H) (fun m => ⟨_, hasSum_fintype _⟩) h1
      refine h3.trans (tsum_congr fun m => ?_)
      rw [tsum_fintype, Finset.sum_coe_sort (antidiagonal m) (fun p => coeff (p.1 + p.2 + 1) H)]
      rw [sum_congr rfl fun p hp => by rw [Finset.HasAntidiagonal.mem_antidiagonal.1 hp], sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul, coeff_derivative]; push_cast; ring
    rw [e1, e2, hHd]
    have e3 : ev (-(C c * σ ^ 4)) = -(c * ev (σ ^ 4)) := by
      unfold ev
      simp_rw [map_neg, coeff_C_mul]
      rw [tsum_neg, tsum_mul_left]
    rw [e3, neg_neg, ev_pow hσL 3]
  -- smallness
  set q := c * ((nm σ) ^ 4 - 1) with hq
  have hnm4 : nm (σ ^ 4) ≤ nm σ ^ 4 := by
    have h2 : nm (σ ^ 2) ≤ nm σ ^ 2 := by rw [pow_two, pow_two]; exact nm_mul hσL hσL
    calc nm (σ ^ 4) = nm (σ ^ 2 * σ ^ 2) := by rw [← pow_add]
      _ ≤ nm (σ ^ 2) * nm (σ ^ 2) := nm_mul (hσL.pow 1) (hσL.pow 1)
      _ ≤ nm σ ^ 2 * nm σ ^ 2 := mul_le_mul h2 h2 (nm_nonneg _) (by positivity)
      _ = nm σ ^ 4 := by ring
  have hKs : ∀ N, ∑ k ∈ Icc 1 N, |coeff k K| ≤ q := by
    intro N
    have hg0 : ∀ m, 0 ≤ f (m + 1) := fun _ => hf0 _
    have hgs : Summable fun m : ℕ => ((m:ℝ) + 1) * f (m + 1) := by
      refine Summable.of_nonneg_of_le (fun m => mul_nonneg (by positivity) (hf0 _)) (fun m => ?_) ((summable_nat_add_iff 1).2 hfs)
      refine mul_le_mul_of_nonneg_right ?_ (hf0 _)
      push_cast; linarith
    obtain ⟨hU, hUe⟩ := TL (fun m => f (m + 1)) hg0 hgs
    have e1 : ∑ k ∈ Icc 1 N, |coeff k K| = ∑ k ∈ range N, |coeff (k + 1) K| := by
      induction N with
      | zero => simp
      | succ N ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]
    rw [e1]
    calc ∑ k ∈ range N, |coeff (k + 1) K| ≤ ∑ k ∈ range N, ∑' j, f (k + j + 1) := by
          refine sum_le_sum fun k _ => (hKabs (k + 1)).trans (le_of_eq (tsum_congr fun j => ?_))
          congr 1; ring
      _ ≤ ∑' k, ∑' j, f (k + j + 1) := hU.prod.sum_le_tsum _ fun k _ => tsum_nonneg fun j => hf0 _
      _ = ∑' m : ℕ, ((m:ℝ) + 1) * f (m + 1) := by rw [← hUe, hU.tsum_prod]
      _ ≤ ∑' m : ℕ, c * |coeff (m + 1) (σ ^ 4)| := by
          refine Summable.tsum_le_tsum (fun m => ?_) hgs (((summable_nat_add_iff 1).2 hσ4).mul_left c)
          have h1 := hfd (m + 1)
          rw [hHd, map_neg, abs_neg, coeff_C_mul, abs_mul, abs_of_pos hc] at h1
          rw [← h1]
          refine mul_le_mul_of_nonneg_right ?_ (hf0 _)
          push_cast; linarith
      _ = c * (nm (σ ^ 4) - 1) := by
          rw [tsum_mul_left]
          congr 1
          have h1 : nm (σ ^ 4) = |coeff 0 (σ ^ 4)| + ∑' m, |coeff (m + 1) (σ ^ 4)| := Summable.tsum_eq_zero_add hσ4
          have h2 : coeff 0 (σ ^ 4) = 1 := by rw [coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply, hσ0, one_pow]
          rw [h1, h2, abs_one]; ring
      _ ≤ q := by rw [hq]; exact mul_le_mul_of_nonneg_left (by linarith) hc.le
  obtain ⟨hJL, hKJ⟩ := neumann K hK0 q hsmall hKs
  set J := K⁻¹ with hJ
  -- derivative of K
  have hn2 : Summable fun m : ℕ => ((m:ℝ) + 1) * |coeff m (derivative ℝ H)| := by
    have h1 := (summable_nat_add_iff 1).1 ((summable_nat_add_iff 1).2 hdL)
    have h2 : Summable fun m : ℕ => (m:ℝ) * |coeff m (derivative ℝ H)| := by
      rw [← summable_nat_add_iff 1]
      refine hddL.congr fun m => ?_
      rw [coeff_derivative, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (m:ℝ) + 1)]; push_cast; ring
    refine (h2.add hdL).congr fun m => ?_
    ring
  obtain ⟨hV, hVe⟩ := TL (fun m => |coeff m (derivative ℝ H)|) (fun _ => abs_nonneg _) hn2
  have hKw : ∀ n : ℕ, ((n:ℝ) + 1) * |coeff n K| ≤ ∑' j, |coeff (n + j) (derivative ℝ H)| := by
    intro n
    calc ((n:ℝ) + 1) * |coeff n K| ≤ ((n:ℝ) + 1) * ∑' j, f (n + j) := mul_le_mul_of_nonneg_left (hKabs n) (by positivity)
      _ = ∑' j, ((n:ℝ) + 1) * f (n + j) := by rw [tsum_mul_left]
      _ ≤ ∑' j, |coeff (n + j) (derivative ℝ H)| := by
          refine Summable.tsum_le_tsum (fun j => ?_) ((hT.prod_factor n).mul_left _) (hV.prod_factor n)
          rw [← hfd]
          refine mul_le_mul_of_nonneg_right ?_ (hf0 _)
          push_cast
          have : (0:ℝ) ≤ j := by positivity
          linarith
  have hKdL : L1 (derivative ℝ K) := by
    have h1 : Summable fun n : ℕ => ((n:ℝ) + 1) * |coeff n K| := Summable.of_nonneg_of_le (fun n => by positivity) hKw hV.prod
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) ((summable_nat_add_iff 1).2 h1)
    rw [coeff_derivative, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ) + 1), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    push_cast; linarith
  have hKdn : Tendsto (fun n : ℕ => (n:ℝ) * |coeff n (derivative ℝ K)|) atTop (𝓝 0) := by
    -- (n+1)^2 |k_n| ≤ tail of a summable series
    have htail : Tendsto (fun n : ℕ => ∑' j, (((n + j : ℕ) : ℝ) + 1) * |coeff (n + j) (derivative ℝ H)|) atTop (𝓝 0) := by
      have := tendsto_sum_nat_add (fun m : ℕ => ((m:ℝ) + 1) * |coeff m (derivative ℝ H)|)
      refine this.congr fun n => tsum_congr fun j => ?_
      rw [add_comm j n]
    have hb : ∀ n : ℕ, ((n:ℝ) + 1) ^ 2 * |coeff n K| ≤ ∑' j, (((n + j : ℕ) : ℝ) + 1) * |coeff (n + j) (derivative ℝ H)| := by
      intro n
      have hsum : Summable fun j => (((n + j : ℕ) : ℝ) + 1) * |coeff (n + j) (derivative ℝ H)| := by
        have := (summable_nat_add_iff n).2 hn2
        refine this.congr fun j => ?_
        rw [add_comm j n]
      calc ((n:ℝ) + 1) ^ 2 * |coeff n K| = ((n:ℝ) + 1) * (((n:ℝ) + 1) * |coeff n K|) := by ring
        _ ≤ ((n:ℝ) + 1) * ∑' j, |coeff (n + j) (derivative ℝ H)| := mul_le_mul_of_nonneg_left (hKw n) (by positivity)
        _ = ∑' j, ((n:ℝ) + 1) * |coeff (n + j) (derivative ℝ H)| := by rw [tsum_mul_left]
        _ ≤ _ := by
            refine Summable.tsum_le_tsum (fun j => ?_) ((hV.prod_factor n).mul_left _) hsum
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            push_cast
            have : (0:ℝ) ≤ j := by positivity
            linarith
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) ((tendsto_add_atTop_iff_nat 1).2 htail)
    refine le_trans ?_ (hb (n + 1))
    rw [coeff_derivative, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ) + 1)]
    push_cast
    have h1 : (n:ℝ) * ((n:ℝ) + 1) ≤ ((n:ℝ) + 1 + 1) ^ 2 := by have : (0:ℝ) ≤ n := (by positivity); nlinarith
    have := mul_le_mul_of_nonneg_right h1 (abs_nonneg (coeff (n + 1) K))
    linarith
  have hJd : derivative ℝ J = -(derivative ℝ K * J ^ 2) := by
    have h1 := congrArg (derivative ℝ) hKJ
    rw [Derivation.leibniz] at h1
    simp only [smul_eq_mul] at h1
    have h0 : derivative ℝ (1 : PS) = 0 := by rw [← map_one (C (R := ℝ)), derivative_C]
    rw [h0] at h1
    calc derivative ℝ J = (K * J) * derivative ℝ J := by rw [hKJ, one_mul]
      _ = J * (K * derivative ℝ J + J * derivative ℝ K) - derivative ℝ K * J ^ 2 := by ring
      _ = _ := by rw [h1]; ring
  have hJdL : L1 (derivative ℝ J) := by rw [hJd]; exact (hKdL.mul (hJL.pow 1)).neg
  set M : PS := C (1/4) * (derivative ℝ K * J) with hM
  have hML : L1 M := (hKdL.mul hJL).cmul _
  have hMn : Tendsto (fun n : ℕ => (n:ℝ) * |coeff n M|) atTop (𝓝 0) := by
    have h1 := (nconv' _ _ hKdL hJL hKdn (L1_deriv_n hJdL)).const_mul (1/4)
    rw [mul_zero] at h1
    refine h1.congr fun n => ?_
    rw [hM, coeff_C_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/4)]; ring
  -- E
  have hg0 : constantCoeff gs = 1 := by rw [← coeff_zero_eq_constantCoeff_apply]; unfold gs; rw [coeff_mk]; rfl
  set E : PS := w * gs⁻¹ with hE
  have hgi : gs * gs⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [hg0]; norm_num)
  have hwgE : w = gs * E := by rw [hE]; calc w = w * (gs * gs⁻¹) := by rw [hgi, mul_one]
                                          _ = _ := by ring
  have hgne : gs ≠ 0 := by intro h0; rw [h0] at hg0; simp at hg0
  have hXne : (1 - X : PS) ≠ 0 := by
    intro h0
    have := congrArg (coeff 0) h0
    simp at this
  have hwode : 4 * (H * derivative ℝ w) = derivative ℝ H * w := by
    rw [hH, derivative_pow]; norm_num; ring
  have hEd : derivative ℝ E = M * E := by
    have hgode := gs_ode
    have h1 : derivative ℝ w = derivative ℝ gs * E + gs * derivative ℝ E := by
      rw [hwgE, Derivation.leibniz]; simp only [smul_eq_mul]; ring
    have h2 : derivative ℝ H = (1 - X) * derivative ℝ K - K := by
      rw [hHK, Derivation.leibniz, map_sub, derivative_X]
      have h0 : derivative ℝ (1 : PS) = 0 := by rw [← map_one (C (R := ℝ)), derivative_C]
      rw [h0]; simp only [smul_eq_mul]; ring
    rw [h1, h2, hHK] at hwode
    have hfour : (C (1/4) : PS) * 4 = 1 := by
      rw [show (4 : PS) = C (4:ℝ) from (map_ofNat C 4).symm, ← map_mul]; norm_num
    have h3 : (1 - X) * gs * (4 * (K * derivative ℝ E) - derivative ℝ K * E) = 0 := by
      rw [hwgE] at hwode
      have h4 : 4 * (K * ((1 - X) * derivative ℝ gs) * E) + 4 * ((1 - X) * K * gs * derivative ℝ E) = ((1 - X) * derivative ℝ K - K) * (gs * E) := by rw [← hwode]; ring
      rw [hgode] at h4
      linear_combination h4 + K * gs * E * hfour
    have h5 : 4 * (K * derivative ℝ E) - derivative ℝ K * E = 0 := (mul_eq_zero.1 h3).resolve_left (mul_ne_zero hXne hgne)
    rw [hM]
    linear_combination (C (1/4) * J) * h5 - derivative ℝ E * hfour * 1 + (-(C (1/4) * 4 * derivative ℝ E)) * hKJ
  have hEL : L1 E := gron E M hML hEd
  have hEdL : L1 (derivative ℝ E) := by rw [hEd]; exact hML.mul hEL
  have hEn := L1_deriv_n hEdL
  have hEn2 : Tendsto (fun n : ℕ => (n:ℝ) ^ 2 * |coeff n E|) atTop (𝓝 0) := by
    have h1 := nconv' M E hML hEL hMn hEn
    rw [← hEd] at h1
    have h2 : Tendsto (fun n : ℕ => |coeff n (derivative ℝ E)|) atTop (𝓝 0) := hEdL.tendsto_atTop_zero
    rw [← tendsto_add_atTop_iff_nat 1]
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine h3.congr fun n => ?_
    rw [coeff_derivative, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ) + 1)]; push_cast; ring
  -- E^4 = K
  have hE0 : coeff 0 E = 1 := by
    have h1 := congrArg constantCoeff hwgE
    rw [map_mul, hg0, one_mul, ← coeff_zero_eq_constantCoeff_apply, hw0] at h1
    rw [coeff_zero_eq_constantCoeff_apply, ← h1]
  have hE4 : E ^ 4 = K := by
    have h1 : derivative ℝ (E ^ 4 * J) = 0 := by
      rw [Derivation.leibniz, derivative_pow, hJd, hEd, hM]
      simp only [smul_eq_mul]
      have hfour : (C (1/4) : PS) * 4 = 1 := by
        rw [show (4 : PS) = C (4:ℝ) from (map_ofNat C 4).symm, ← map_mul]; norm_num
      have : ((4:ℕ) : PS) = 4 := by norm_num
      rw [this]
      norm_num
      linear_combination (derivative ℝ K * J ^ 2 * E ^ 4) * hfour
    have h2 := deriv_inv_zero _ h1
    have hJ0 : constantCoeff J = 1 := by
      have h3 := congrArg constantCoeff hKJ
      rw [map_mul, ← coeff_zero_eq_constantCoeff_apply, hK0, one_mul, map_one] at h3; exact h3
    have h3 : coeff 0 (E ^ 4 * J) = 1 := by
      rw [coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, hJ0, ← coeff_zero_eq_constantCoeff_apply, hE0]; norm_num
    rw [h3, map_one] at h2
    calc E ^ 4 = E ^ 4 * (K * J) := by rw [hKJ, mul_one]
      _ = (E ^ 4 * J) * K := by ring
      _ = K := by rw [h2, one_mul]
  have hEev4 : ev E ^ 4 = c * ev σ ^ 4 := by rw [← ev_pow hEL 3, hE4, hKev]
  have hEpos : 0 < ev E := E_pos E K q hEL hKL hE4 hE0 hK0 hsmall hKs
  have hfin := transfer E hEL hEn2
  rw [← hwgE] at hfin
  have : ev E = (c * ev σ ^ 4) ^ ((1:ℝ)/4) := by
    rw [← hEev4, ← Real.rpow_natCast, ← Real.rpow_mul hEpos.le]; norm_num
  rw [this] at hfin
  exact hfin

section fin
open SNV

lemma sin5_sq : Real.sin (Real.pi / 5) ^ 2 = (5 - Real.sqrt 5) / 8 := by
  have h := Real.sin_sq_add_cos_sq (Real.pi / 5)
  rw [Real.cos_pi_div_five] at h
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith
lemma sin5_pos : 0 < Real.sin (Real.pi / 5) := Real.sin_pos_of_pos_of_lt_pi (by have := Real.pi_pos; positivity) (by have := Real.pi_pos; linarith)

lemma X0_pos : 0 < X0 := by unfold X0; have := Real.pi_pos; have := sin5_pos; positivity
lemma X0_lt : X0 < 27 / 25 := by
  have hs := sin5_pos
  have h2 := sin5_sq
  have h5 : Real.sqrt 5 < 2.2361 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hlow : 0.585 < Real.sin (Real.pi / 5) := by
    by_contra hc
    push Not at hc
    have : Real.sin (Real.pi / 5) ^ 2 ≤ 0.585 ^ 2 := pow_le_pow_left₀ hs.le hc 2
    rw [h2] at this
    norm_num at this h5
    linarith
  unfold X0
  rw [div_lt_iff₀ (by positivity)]
  have := Real.pi_lt_d2
  norm_num at this hlow ⊢
  linarith

lemma fact5 : Tendsto (fun n : ℕ => ((5 * n).factorial : ℝ) / ((n.factorial : ℝ) ^ 5 * 5 ^ (5 * n)) * (n:ℝ) ^ 2) atTop (𝓝 (Real.sqrt 5 / (4 * Real.pi ^ 2))) := by
  have hpi := Real.pi_pos
  have hst := Stirling.tendsto_stirlingSeq_sqrt_pi
  have h1 : Tendsto (fun k : ℕ => Stirling.stirlingSeq (5 * k)) atTop (𝓝 (Real.sqrt Real.pi)) := hst.comp (tendsto_id.const_mul_atTop' (by norm_num))
  have h2 := (h1.div (hst.pow 5) (by positivity)).mul_const (Real.sqrt 5 / 4)
  have e : Real.sqrt Real.pi / Real.sqrt Real.pi ^ 5 * (Real.sqrt 5 / 4) = Real.sqrt 5 / (4 * Real.pi ^ 2) := by
    have h3 : Real.sqrt Real.pi ^ 4 = Real.pi ^ 2 := by rw [show (4:ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hpi.le]
    have h4 : Real.sqrt Real.pi ≠ 0 := by positivity
    rw [pow_succ _ 4, h3]; field_simp
  rw [e] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have fs : ∀ m : ℕ, 1 ≤ m → (m.factorial : ℝ) = Stirling.stirlingSeq m * (Real.sqrt 2 * Real.sqrt m) * (m / Real.exp 1) ^ m := by
    intro m hm
    have hm0 : (0:ℝ) < m := by exact_mod_cast hm
    unfold Stirling.stirlingSeq
    rw [Real.sqrt_mul (by norm_num)]
    have h1 : 0 < Real.sqrt (m:ℝ) := Real.sqrt_pos.2 hm0
    have h2 : 0 < Real.sqrt 2 := by positivity
    have h3 : 0 < ((m:ℝ) / Real.exp 1) ^ m := by positivity
    field_simp
  have hS : 0 < Stirling.stirlingSeq n := by
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    exact Stirling.stirlingSeq'_pos j
  rw [fs (5 * n) (by omega), fs n hn]
  have e2 : Real.sqrt ((5 * n : ℕ) : ℝ) = Real.sqrt 5 * Real.sqrt n := by push_cast; exact Real.sqrt_mul (by norm_num) _
  have e3 : ((5 * n : ℕ) : ℝ) / Real.exp 1 = 5 * (n / Real.exp 1) := by push_cast; ring
  rw [e2, e3, mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm n 5]
  have hq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn0.le
  have hq0 : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have e4 : (n:ℝ) ^ 2 = Real.sqrt n ^ 4 := by rw [show (4:ℕ) = 2 * 2 by norm_num, pow_mul, hq]
  have e5 : (Real.sqrt 2 * Real.sqrt n) ^ 5 = Real.sqrt 2 * 4 * Real.sqrt n ^ 5 := by
    have : Real.sqrt 2 ^ 4 = 4 := by rw [show (4:ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num
    rw [mul_pow, pow_succ (Real.sqrt 2) 4, this]; ring
  rw [e4, e5]
  have hX : 0 < ((n:ℝ) / Real.exp 1) ^ (5 * n) := by positivity
  simp only [Pi.div_apply, Pi.pow_apply]
  generalize ((n:ℝ) / Real.exp 1) ^ (5 * n) = Z at hX ⊢
  have h2' : 0 < Real.sqrt 2 := by positivity
  have hp5 : (0:ℝ) < 5 ^ (5 * n) := by positivity
  field_simp

lemma const_eq : Real.sqrt 5 / (4 * Real.pi ^ 2) * ((Real.Gamma (-(1/4)))⁻¹ * (4 / 5 * X0) ^ ((1:ℝ)/4)) = -OMA.S_oeis_a258924.c := by
  have hpi := Real.pi_pos
  have hs := sin5_pos
  have h5 : 0 < Real.sqrt 5 := by positivity
  have h5lt : Real.sqrt 5 < 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hu : 0 < 5 - Real.sqrt 5 := by linarith
  set u := 5 - Real.sqrt 5 with hud
  -- Gamma
  have g1 : Real.Gamma (3/4) = -(1/4) * Real.Gamma (-(1/4)) := by
    have := Real.Gamma_add_one (s := -(1/4)) (by norm_num)
    rw [show (-(1/4) + 1 : ℝ) = 3/4 by norm_num] at this; exact this
  have g2 : Real.Gamma (1/4) * Real.Gamma (3/4) = Real.pi * Real.sqrt 2 := by
    have := Real.Gamma_mul_Gamma_one_sub (1/4)
    rw [show (1 - 1/4 : ℝ) = 3/4 by norm_num, show Real.pi * (1/4) = Real.pi / 4 by ring, Real.sin_pi_div_four] at this
    rw [this]
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    have h3 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [div_div_eq_mul_div, div_eq_iff h2, mul_assoc, h3]
  have g3 : 0 < Real.Gamma (1/4) := Real.Gamma_pos_of_pos (by norm_num)
  have g4 : 0 < Real.Gamma (3/4) := Real.Gamma_pos_of_pos (by norm_num)
  have gi : (Real.Gamma (-(1/4)))⁻¹ = -(Real.Gamma (1/4) / (4 * (Real.pi * Real.sqrt 2))) := by
    rw [← g2]
    have : Real.Gamma (-(1/4)) = -4 * Real.Gamma (3/4) := by linarith
    rw [this]; field_simp
  -- the fourth root
  have hsu : Real.sin (Real.pi / 5) = u ^ ((1:ℝ)/2) / (2 * Real.sqrt 2) := by
    rw [← Real.sqrt_eq_rpow]
    have h1 : Real.sin (Real.pi / 5) = Real.sqrt (u / 8) := by rw [← sin5_sq, Real.sqrt_sq hs.le]
    rw [h1, Real.sqrt_div hu.le, show (8:ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hroot : (4 / 5 * X0) ^ ((1:ℝ)/4) = (2:ℝ) ^ ((7:ℝ)/8) * Real.pi ^ ((1:ℝ)/4) / (Real.sqrt 5 * u ^ ((1:ℝ)/8)) := by
    have hR : 0 < (2:ℝ) ^ ((7:ℝ)/8) * Real.pi ^ ((1:ℝ)/4) / (Real.sqrt 5 * u ^ ((1:ℝ)/8)) := by positivity
    have h4 : ((2:ℝ) ^ ((7:ℝ)/8) * Real.pi ^ ((1:ℝ)/4) / (Real.sqrt 5 * u ^ ((1:ℝ)/8))) ^ 4 = 4 / 5 * X0 := by
      rw [div_pow, mul_pow, mul_pow]
      have p1 : ((2:ℝ) ^ ((7:ℝ)/8)) ^ 4 = 8 * Real.sqrt 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.sqrt_eq_rpow, show ((7:ℝ)/8 * ((4:ℕ):ℝ)) = 3 + 1/2 by norm_num, Real.rpow_add (by norm_num)]
        norm_num
      have p2 : (Real.pi ^ ((1:ℝ)/4)) ^ 4 = Real.pi := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpi.le]; norm_num
      have p3 : (u ^ ((1:ℝ)/8)) ^ 4 = u ^ ((1:ℝ)/2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]; norm_num
      have p4 : Real.sqrt 5 ^ 4 = 25 := by
        have : Real.sqrt 5 ^ 4 = (Real.sqrt 5 ^ 2) ^ 2 := by ring
        rw [this, Real.sq_sqrt (by norm_num)]; norm_num
      rw [p1, p2, p3, p4]
      unfold X0
      rw [hsu]
      have : 0 < u ^ ((1:ℝ)/2) := by positivity
      have h2 : 0 < Real.sqrt 2 := by positivity
      field_simp
      ring
    rw [← h4, ← Real.rpow_natCast, ← Real.rpow_mul hR.le]; norm_num
  rw [gi, hroot]
  unfold OMA.S_oeis_a258924.c
  rw [← hud]
  have q1 : Real.pi ^ ((11:ℝ)/4) * Real.pi ^ ((1:ℝ)/4) = Real.pi ^ 3 := by
    rw [← Real.rpow_add hpi, ← Real.rpow_natCast]; norm_num
  have q2 : (2:ℝ) ^ ((29:ℝ)/8) * 2 ^ ((7:ℝ)/8) = 16 * Real.sqrt 2 := by
    rw [← Real.rpow_add (by norm_num), Real.sqrt_eq_rpow, show (29:ℝ)/8 + 7/8 = 4 + 1/2 by norm_num, Real.rpow_add (by norm_num)]
    norm_num
  have hA : 0 < Real.pi ^ ((11:ℝ)/4) := by positivity
  have hB : 0 < Real.pi ^ ((1:ℝ)/4) := by positivity
  have hC : 0 < (2:ℝ) ^ ((29:ℝ)/8) := by positivity
  have hD : 0 < (2:ℝ) ^ ((7:ℝ)/8) := by positivity
  have hF : 0 < u ^ ((1:ℝ)/8) := by positivity
  have h2 : 0 < Real.sqrt 2 := by positivity
  set A := Real.pi ^ ((11:ℝ)/4)
  set B := Real.pi ^ ((1:ℝ)/4)
  set C1 := (2:ℝ) ^ ((29:ℝ)/8)
  set D := (2:ℝ) ^ ((7:ℝ)/8)
  set W := u ^ ((1:ℝ)/8)
  have key : Real.sqrt 5 / (4 * Real.pi ^ 2) * (Real.Gamma (1/4) / (4 * (Real.pi * Real.sqrt 2)) * (D * B / (Real.sqrt 5 * W))) = Real.Gamma (1/4) / (C1 * W * A) := by
    have e1 : Real.sqrt 5 / (4 * Real.pi ^ 2) * (Real.Gamma (1/4) / (4 * (Real.pi * Real.sqrt 2)) * (D * B / (Real.sqrt 5 * W))) = Real.Gamma (1/4) * (D * B) / (16 * Real.sqrt 2 * Real.pi ^ 3 * W) := by field_simp; ring
    rw [e1, ← q1, ← q2]
    field_simp
  rw [← key]; ring

variable (a : ℕ → ℚ) (h : (PowerSeries.derivative ℚ (OMA.S_oeis_a258924.S a)) ^ 5 + (OMA.S_oeis_a258924.S a) ^ 5 = 1)

noncomputable def bb (n : ℕ) : ℝ := if n = 0 then 0 else -((a n : ℝ) / ((5 * n).factorial : ℝ))

include h

lemma omS_eq : omS (bb a) = om a := by
  ext n
  unfold omS
  rw [map_sub, coeff_one, coeff_mk]
  by_cases h0 : n = 0
  · subst h0; rw [om0 a h]; simp [bb]
  · unfold bb om; rw [if_neg h0, if_neg h0, coeff_mk]; ring

lemma sgS_eq : sgS (bb a) = sg a := by
  ext n
  unfold sgS sg
  rw [coeff_mk, coeff_mk]
  by_cases h0 : n = 0
  · subst h0; rw [a0 a h]; simp
  · unfold bb; rw [if_neg h0, if_neg h0, Nat.factorial_succ]; push_cast
    have : ((5 * n).factorial : ℝ) ≠ 0 := by positivity
    have : 5 * (n:ℝ) + 1 ≠ 0 := by positivity
    field_simp

theorem limw : Tendsto (fun n : ℕ => (n:ℝ) ^ ((5:ℝ)/4) * (coeff n (om a) * X0 ^ (5 * n))) atTop (𝓝 ((Real.Gamma (-(1/4)))⁻¹ * (4 / 5 * X0) ^ ((1:ℝ)/4))) := by
  have hX := X0_pos
  have hXl := X0_lt
  have hE := E1 a h
  have hb0 : bb a 0 = 0 := by simp [bb]
  have hh : omS (bb a) ^ 5 + X * sgS (bb a) ^ 5 = 1 := by rw [omS_eq a h, sgS_eq a h]; exact hE
  have w1 := v1 (bb a) hb0 hh
  have w2 := v2 (bb a) hb0 hh
  have w3 := v3 (bb a) hb0 hh
  have w4 := e3 (bb a) hb0 hh
  rw [omS_eq a h, sgS_eq a h] at w4
  rw [sgS_eq a h] at w3
  set Y := X0 ^ 5 with hY
  have hY0 : 0 < Y := by positivity
  set w : PS := rescale Y (om a) with hw
  set σ : PS := rescale Y (sg a) with hσ
  have hpow : ∀ n, Y ^ n = X0 ^ (5 * n) := fun n => by rw [hY, ← pow_mul]
  have hwc : ∀ n, coeff n w = coeff n (om a) * X0 ^ (5 * n) := fun n => by rw [hw, coeff_rescale, hpow, mul_comm]
  have hσc : ∀ n, coeff n σ = coeff n (sg a) * X0 ^ (5 * n) := fun n => by rw [hσ, coeff_rescale, hpow, mul_comm]
  have hom : ∀ n, coeff n (om a) = (if n = 0 then 1 else 0) - bb a n := by
    intro n; rw [← omS_eq a h]; unfold omS; rw [map_sub, coeff_one, coeff_mk]
  have hsgc : ∀ n, coeff n (sg a) = if n = 0 then 1 else -(bb a n) / (5 * n + 1) := by
    intro n; rw [← sgS_eq a h]; unfold sgS; rw [coeff_mk]
  have hw0 : coeff 0 w = 1 := by rw [hwc, hom, hb0]; simp
  have hσ0 : coeff 0 σ = 1 := by rw [hσc, hsgc]; simp
  have hone : HasSum (fun n : ℕ => if n = 0 then (1:ℝ) else 0) 1 := hasSum_ite_eq 0 1
  have hws : HasSum (fun n => coeff n w) 0 := by
    have := hone.sub w2
    rw [sub_self] at this
    refine this.congr_fun fun n => ?_
    rw [hwc, hom]
    by_cases h0 : n = 0
    · subst h0; simp [hb0]
    · simp [h0]
  have hwL : L1 w := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) (hone.summable.add w2.summable)
    rw [hwc, hom]
    have h1 := mul_nonneg (w1 n) (by positivity : 0 ≤ X0 ^ (5 * n))
    by_cases h0 : n = 0
    · subst h0; simp [hb0]
    · simp only [h0, if_false, zero_sub, zero_add]
      rw [neg_mul, abs_neg, abs_of_nonneg h1]
  have hσabs : ∀ n, |coeff n σ| = (if n = 0 then 2 else 0) - coeff n σ := by
    intro n
    rw [hσc, hsgc]
    by_cases h0 : n = 0
    · subst h0; simp; norm_num
    · simp only [h0, if_false, zero_sub]
      have h1 : -(bb a n) / (5 * n + 1) * X0 ^ (5 * n) ≤ 0 := by
        rw [neg_div, neg_mul]
        have := mul_nonneg (div_nonneg (w1 n) (by positivity : (0:ℝ) ≤ 5 * n + 1)) (by positivity : 0 ≤ X0 ^ (5 * n))
        linarith
      exact abs_of_nonpos h1
  have hσs : HasSum (fun n => coeff n σ) (1 / X0) := w3.congr_fun fun n => hσc n
  have htwo : HasSum (fun n : ℕ => if n = 0 then (2:ℝ) else 0) 2 := hasSum_ite_eq 0 2
  have hσn : HasSum (fun n => |coeff n σ|) (2 - 1 / X0) := (htwo.sub hσs).congr_fun fun n => hσabs n
  have hσL : L1 σ := hσn.summable
  have hσd : L1 (derivative ℝ σ) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) ((summable_nat_add_iff 1).2 w2.summable)
    rw [coeff_derivative, hσc, hsgc, if_neg (by omega)]
    have hbn := w1 (n + 1)
    have hp : 0 ≤ X0 ^ (5 * (n + 1)) := by positivity
    rw [abs_mul, abs_mul, abs_div, abs_neg, abs_of_nonneg hbn, abs_of_nonneg hp, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ) + 1), abs_of_nonneg (by positivity : (0:ℝ) ≤ 5 * ((n + 1 : ℕ) : ℝ) + 1)]
    push_cast
    have h1 : bb a (n + 1) / (5 * ((n:ℝ) + 1) + 1) * ((n:ℝ) + 1) ≤ bb a (n + 1) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ hbn
      have : (0:ℝ) ≤ n := by positivity
      linarith
    calc bb a (n + 1) / (5 * ((n:ℝ) + 1) + 1) * X0 ^ (5 * (n + 1)) * ((n:ℝ) + 1) = bb a (n + 1) / (5 * ((n:ℝ) + 1) + 1) * ((n:ℝ) + 1) * X0 ^ (5 * (n + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hp
  have hdr : ∀ f : PS, derivative ℝ (rescale Y f) = C Y * rescale Y (derivative ℝ f) := by
    intro f
    ext n
    rw [coeff_derivative, coeff_rescale, coeff_C_mul, coeff_rescale, coeff_derivative, pow_succ]; ring
  have hode : 4 * (w ^ 3 * derivative ℝ w) = -(C (4 / 5 * Y) * σ ^ 4) := by
    have h1 := congrArg (rescale Y) w4
    rw [map_mul, map_mul, map_pow, map_neg, map_pow, map_ofNat] at h1
    rw [hw, hdr, hσ]
    have hC : (C (4 / 5 * Y) : PS) * 5 = 4 * C Y := by
      rw [show (5 : PS) = C (5:ℝ) from (map_ofNat C 5).symm, show (4 : PS) = C (4:ℝ) from (map_ofNat C 4).symm, ← map_mul, ← map_mul]; congr 1; ring
    linear_combination (C (4 / 5 * Y) : PS) * h1 - (rescale Y (om a) ^ 3 * rescale Y (derivative ℝ (om a))) * hC
  have hnm : nm σ = 2 - 1 / X0 := hσn.tsum_eq
  have hevσ : ev σ = 1 / X0 := hσs.tsum_eq
  have hsmall : 4 / 5 * Y * (nm σ ^ 4 - 1) < 1 := by
    rw [hnm]
    have h1 : 25 / 27 < 1 / X0 := by rw [lt_div_iff₀ hX]; linarith
    have h0 : 1 ≤ 2 - 1 / X0 := by
      rw [← hnm]
      have h2 : |coeff 0 σ| ≤ nm σ := hσL.le_tsum 0 fun _ _ => abs_nonneg _
      rw [hσ0, abs_one] at h2; exact h2
    have h2 : (2 - 1 / X0) ^ 4 ≤ (29 / 27) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    have h3 : Y ≤ (27 / 25) ^ 5 := pow_le_pow_left₀ hX.le hXl.le 5
    have h4 : 0 ≤ (2 - 1 / X0) ^ 4 - 1 := by have := one_le_pow₀ h0 (n := 4); linarith
    calc 4 / 5 * Y * ((2 - 1 / X0) ^ 4 - 1) ≤ 4 / 5 * (27 / 25) ^ 5 * ((29 / 27) ^ 4 - 1) := mul_le_mul (by linarith) (by linarith) h4 (by norm_num)
      _ < 1 := by norm_num
  have hmain := core w σ (4 / 5 * Y) (by positivity) hw0 hσ0 hwL hws.tsum_eq hσL hσd hode hsmall
  have e1 : 4 / 5 * Y * ev σ ^ 4 = 4 / 5 * X0 := by rw [hevσ, hY]; field_simp
  rw [e1] at hmain
  refine hmain.congr fun n => ?_
  rw [hwc]

theorem final : Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => -OMA.S_oeis_a258924.c * (5 : ℝ) ^ (10 * n) * Real.sin (Real.pi / 5) ^ (5 * n)
        * ((n.factorial : ℝ)) ^ 5 / (Real.pi ^ (5 * n) * (n : ℝ) ^ ((13 : ℝ) / 4))) := by
  have hpi := Real.pi_pos
  have hs := sin5_pos
  have h1 := fact5.mul (limw a h)
  rw [const_eq] at h1
  have hc : OMA.S_oeis_a258924.c ≠ 0 := by
    have g := Gq
    rw [← neg_ne_zero, ← const_eq]
    have := X0_pos
    have : 0 < (4 / 5 * X0) ^ ((1:ℝ)/4) := by positivity
    have h5 : 0 < Real.sqrt 5 := by positivity
    positivity
  have h2 := h1.div_const (-OMA.S_oeis_a258924.c)
  rw [div_self (neg_ne_zero.2 hc)] at h2
  refine Asymptotics.isEquivalent_of_tendsto_one (h2.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hom : coeff n (om a) = (a n : ℝ) / ((5 * n).factorial : ℝ) := by unfold om; rw [coeff_mk]
  have hXp : X0 ^ (5 * n) = Real.pi ^ (5 * n) / (5 ^ (5 * n) * Real.sin (Real.pi / 5) ^ (5 * n)) := by
    unfold X0; rw [div_pow, mul_pow]
  have hr : (n:ℝ) ^ ((13:ℝ)/4) = (n:ℝ) ^ 2 * (n:ℝ) ^ ((5:ℝ)/4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hn0]; norm_num
  have h10 : (5:ℝ) ^ (10 * n) = 5 ^ (5 * n) * 5 ^ (5 * n) := by rw [← pow_add]; congr 1; ring
  simp only [Pi.div_apply]
  rw [hom, hXp, hr, h10]
  have f1 : ((5 * n).factorial : ℝ) ≠ 0 := by positivity
  have f2 : (n.factorial : ℝ) ≠ 0 := by positivity
  have f3 : (n:ℝ) ^ ((5:ℝ)/4) ≠ 0 := by positivity
  have f4 : (5:ℝ) ^ (5 * n) ≠ 0 := by positivity
  have f5 : Real.sin (Real.pi / 5) ^ (5 * n) ≠ 0 := by positivity
  have f6 : Real.pi ^ (5 * n) ≠ 0 := by positivity
  field_simp

end fin

end SN
end

theorem OMA.solution : type_of% @OMA.S_oeis_a258924.main := by
  intro a h
  exact SN.final a h
