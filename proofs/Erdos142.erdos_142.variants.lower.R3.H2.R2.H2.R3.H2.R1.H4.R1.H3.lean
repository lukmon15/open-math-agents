import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R3_H2_R1_H4_R1
import Mathlib

namespace OMA.EN
open Finset ZMod

theorem chi_norm {p : ℕ} [Fact p.Prime] (z : ZMod p) : ‖(stdAddChar z : ℂ)‖ = 1 := by
  rw [stdAddChar_apply]
  exact Circle.norm_coe _

theorem chi_conj {p : ℕ} [Fact p.Prime] (z : ZMod p) :
    (starRingEnd ℂ) (stdAddChar z) = stdAddChar (-z) := by
  rw [AddChar.map_neg_eq_inv]
  exact (Complex.inv_eq_conj (chi_norm z)).symm

theorem chi_sum {p : ℕ} [Fact p.Prime] (b : ZMod p) :
    ∑ x : ZMod p, (stdAddChar (x * b) : ℂ) = if b = 0 then (p : ℂ) else 0 := by
  rw [AddChar.sum_mulShift _ (isPrimitive_stdAddChar p), ZMod.card]
  split_ifs <;> simp

theorem cparseval {p : ℕ} [Fact p.Prime] (φ : ZMod p → ℂ) :
    ∑ r : ZMod p, ‖∑ a, φ a * stdAddChar (a * r)‖ ^ 2 = p * ∑ a, ‖φ a‖ ^ 2 := by
  have key : ∀ r : ZMod p, ((‖∑ a, φ a * stdAddChar (a * r)‖ : ℂ)) ^ 2 =
      ∑ a, ∑ b, φ a * (starRingEnd ℂ) (φ b) * stdAddChar (r * (a - b)) := by
    intro r
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum,
      Finset.sum_mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [map_mul (starRingEnd ℂ), chi_conj]
    have h : r * (a - b) = a * r + -(b * r) := by ring
    rw [h, AddChar.map_add_eq_mul]
    ring
  apply Complex.ofReal_injective
  push_cast
  simp_rw [key]
  calc ∑ r : ZMod p, ∑ a, ∑ b, φ a * (starRingEnd ℂ) (φ b) * stdAddChar (r * (a - b))
      = ∑ a, ∑ r : ZMod p, ∑ b, φ a * (starRingEnd ℂ) (φ b) * stdAddChar (r * (a - b)) :=
        Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ r : ZMod p, φ a * (starRingEnd ℂ) (φ b) * stdAddChar (r * (a - b)) :=
        sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ b, φ a * (starRingEnd ℂ) (φ b) * (if a - b = 0 then (p : ℂ) else 0) := by
        simp_rw [← Finset.mul_sum, chi_sum]
    _ = (p : ℂ) * ∑ a, (‖φ a‖ : ℂ) ^ 2 := by
        simp only [sub_eq_zero, mul_ite, mul_zero, Finset.sum_ite_eq, mem_univ, if_true]
        rw [Finset.mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
        ring

theorem autocorr {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) (ξ : ZMod p) :
    ((‖∑ x, (g x : ℂ) * stdAddChar (x * ξ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ a, ((∑ y, g y * g (y + a) : ℝ) : ℂ) * stdAddChar (a * ξ) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  symm
  rw [map_sum, Finset.sum_mul_sum, Finset.sum_comm]
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun y _ => ?_
  refine Fintype.sum_equiv (Equiv.addLeft y) _ _ (fun a => ?_)
  simp only [Equiv.coe_addLeft]
  rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, chi_conj]
  have h : (y + a) * ξ = a * ξ + y * ξ := by ring
  have h0 : (stdAddChar (y * ξ) : ℂ) * stdAddChar (-(y * ξ)) = 1 := by
    rw [← AddChar.map_add_eq_mul]
    simp
  rw [h, AddChar.map_add_eq_mul]
  calc (g y : ℂ) * (g (y + a) : ℂ) * stdAddChar (a * ξ)
      = (g y : ℂ) * (g (y + a) : ℂ) * stdAddChar (a * ξ) *
          ((stdAddChar (y * ξ) : ℂ) * stdAddChar (-(y * ξ))) := by rw [h0, mul_one]
    _ = _ := by ring

theorem abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  exact mul_le_one₀ ha (abs_nonneg _) hb

theorem step12 {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (ξ : ZMod p → ZMod p) :
    (∑ h : ZMod p, ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * stdAddChar (x * ξ h)‖ ^ 2) ^ 2 ≤
      (p : ℝ) ^ 2 * ∑ u : ZMod p, ∑ y : ZMod p,
        ‖∑ h : ZMod p, ((f (y + h) * f (y + h + u) : ℝ) : ℂ) * stdAddChar (u * ξ h)‖ ^ 2 := by
  set S := ∑ h : ZMod p, ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * stdAddChar (x * ξ h)‖ ^ 2
    with hS
  set T : ZMod p → ZMod p → ℂ :=
    fun u y => ∑ h : ZMod p, ((f (y + h) * f (y + h + u) : ℝ) : ℂ) * stdAddChar (u * ξ h) with hT
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun h _ => by positivity
  have hSC : (S : ℂ) = ∑ u, ∑ y, ((f y * f (y + u) : ℝ) : ℂ) * T u y := by
    rw [hS, Complex.ofReal_sum]
    have e : ∀ h : ZMod p,
        ((‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * stdAddChar (x * ξ h)‖ ^ 2 : ℝ) : ℂ) =
        ∑ a, ((∑ y, f y * f (y + h) * (f (y + a) * f (y + a + h)) : ℝ) : ℂ) *
          stdAddChar (a * ξ h) := fun h => autocorr (fun x => f x * f (x + h)) (ξ h)
    simp_rw [e]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun u _ => ?_
    simp only [hT]
    push_cast
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun h _ => ?_
    rw [add_right_comm y u h]
    ring
  have hle : S ≤ ∑ u, ∑ y, ‖T u y‖ := by
    have h1 : S = ‖(S : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hS0]
    rw [h1, hSC]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have := abs_mul_le_one (hf y) (hf (y + u))
    nlinarith [norm_nonneg (T u y)]
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have h2 : (∑ u, ∑ y, ‖T u y‖) ^ 2 ≤ (p : ℝ) * ∑ u, (∑ y, ‖T u y‖) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ZMod p)))
      (f := fun u => ∑ y, ‖T u y‖)
    simpa [Finset.card_univ, ZMod.card] using this
  have h3 : ∀ u, (∑ y, ‖T u y‖) ^ 2 ≤ (p : ℝ) * ∑ y, ‖T u y‖ ^ 2 := by
    intro u
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ZMod p)))
      (f := fun y => ‖T u y‖)
    simpa [Finset.card_univ, ZMod.card] using this
  have hpos : 0 ≤ ∑ u, ∑ y, ‖T u y‖ :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun y _ => norm_nonneg _
  calc S ^ 2 ≤ (∑ u, ∑ y, ‖T u y‖) ^ 2 := pow_le_pow_left₀ hS0 hle 2
    _ ≤ (p : ℝ) * ∑ u, (∑ y, ‖T u y‖) ^ 2 := h2
    _ ≤ (p : ℝ) * ∑ u, (p : ℝ) * ∑ y, ‖T u y‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => h3 u) hp
    _ = (p : ℝ) ^ 2 * ∑ u, ∑ y, ‖T u y‖ ^ 2 := by
        rw [← Finset.mul_sum]
        ring

end OMA.EN

namespace OMA.BG
open Finset ZMod

theorem chi_exp {p : ℕ} [Fact p.Prime] (z : ZMod p) :
    (stdAddChar z : ℂ) =
      Complex.exp (((2 * Real.pi * (z.val : ℝ) / p : ℝ) : ℂ) * Complex.I) := by
  rw [stdAddChar_apply, toCircle_apply]
  congr 1
  push_cast
  ring

theorem chi_re {p : ℕ} [Fact p.Prime] (z : ZMod p) :
    (stdAddChar z : ℂ).re = Real.cos (2 * Real.pi * (z.val : ℝ) / p) := by
  rw [chi_exp, Complex.exp_ofReal_mul_I_re]

theorem chi_im {p : ℕ} [Fact p.Prime] (z : ZMod p) :
    (stdAddChar z : ℂ).im = Real.sin (2 * Real.pi * (z.val : ℝ) / p) := by
  rw [chi_exp, Complex.exp_ofReal_mul_I_im]

/-- Fourier transform of the indicator of `H`. -/
noncomputable def hh {p : ℕ} [Fact p.Prime] (H : Finset (ZMod p)) (γ : ZMod p) : ℂ :=
  ∑ a ∈ H, (stdAddChar (a * γ) : ℂ)

theorem hh_zero {p : ℕ} [Fact p.Prime] (H : Finset (ZMod p)) : hh H 0 = (H.card : ℂ) := by
  simp [hh]

theorem hh_parseval {p : ℕ} [Fact p.Prime] (H : Finset (ZMod p)) :
    ∑ γ : ZMod p, ‖hh H γ‖ ^ 2 = (p : ℝ) * H.card := by
  classical
  have h := OMA.EN.cparseval (fun a : ZMod p => if a ∈ H then (1 : ℂ) else 0)
  have e1 : ∀ r : ZMod p, ∑ a, (if a ∈ H then (1 : ℂ) else 0) * stdAddChar (a * r) = hh H r := by
    intro r
    simp [hh, ite_mul, Finset.sum_ite_mem]
  have e2 : ∑ a : ZMod p, ‖(if a ∈ H then (1 : ℂ) else 0)‖ ^ 2 = (H.card : ℝ) := by
    have : ∀ a : ZMod p, ‖(if a ∈ H then (1 : ℂ) else 0)‖ ^ 2 = if a ∈ H then (1 : ℝ) else 0 := by
      intro a
      split_ifs <;> simp
    simp_rw [this]
    simp
  simp_rw [e1] at h
  rw [h, e2]

theorem hh_sq {p : ℕ} [Fact p.Prime] (H : Finset (ZMod p)) (γ : ZMod p) :
    (((‖hh H γ‖ ^ 2) ^ 2 : ℝ) : ℂ) =
      ∑ q ∈ H ×ˢ H, ∑ q' ∈ H ×ˢ H,
        (stdAddChar (γ * (q.1 + q.2 - (q'.1 + q'.2))) : ℂ) := by
  have hGG : hh H γ * hh H γ = ∑ q ∈ H ×ˢ H, (stdAddChar ((q.1 + q.2) * γ) : ℂ) := by
    simp only [hh]
    rw [Finset.sum_mul_sum, Finset.sum_product]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  have e : (‖hh H γ‖ ^ 2) ^ 2 = ‖hh H γ * hh H γ‖ ^ 2 := by
    rw [norm_mul]; ring
  rw [e, hGG, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
  refine sum_congr rfl fun q _ => sum_congr rfl fun q' _ => ?_
  rw [OMA.EN.chi_conj, ← AddChar.map_add_eq_mul]
  congr 1
  ring

theorem count_identity {p : ℕ} [Fact p.Prime] (H : Finset (ZMod p)) (x : ZMod p) :
    ∑ γ : ZMod p, (((‖hh H γ‖ ^ 2) ^ 2 : ℝ) : ℂ) * stdAddChar (γ * (-x)) =
      ∑ q ∈ H ×ˢ H, ∑ q' ∈ H ×ˢ H,
        (if q.1 + q.2 - (q'.1 + q'.2) + -x = 0 then (p : ℂ) else 0) := by
  simp_rw [hh_sq, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun q' _ => ?_
  simp_rw [← AddChar.map_add_eq_mul, ← mul_add]
  exact OMA.EN.chi_sum _

end OMA.BG

namespace OMA.BG
open Finset ZMod

theorem cos_diff {p : ℕ} [Fact p.Prime] (a b : ZMod p)
    (hq : 4 * a.val / p = 4 * b.val / p) :
    0 ≤ Real.cos (2 * Real.pi * (((a - b).val : ℕ) : ℝ) / p) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hP : (0 : ℝ) < p := by exact_mod_cast hp
  rw [← chi_re, sub_eq_add_neg, AddChar.map_add_eq_mul, ← OMA.EN.chi_conj, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, chi_re, chi_im, chi_re, chi_im]
  have e : Real.cos (2 * Real.pi * (a.val : ℝ) / p) * Real.cos (2 * Real.pi * (b.val : ℝ) / p) -
      Real.sin (2 * Real.pi * (a.val : ℝ) / p) * -Real.sin (2 * Real.pi * (b.val : ℝ) / p) =
      Real.cos (2 * Real.pi * (a.val : ℝ) / p - 2 * Real.pi * (b.val : ℝ) / p) := by
    rw [Real.cos_sub]; ring
  rw [e]
  set k := 4 * a.val / p with hk
  have a1 : k * p ≤ 4 * a.val := Nat.div_mul_le_self _ _
  have a2 : 4 * a.val < (k + 1) * p := by
    have := Nat.lt_succ_iff.mpr (le_refl k)
    rw [hk] at this ⊢
    exact (Nat.div_lt_iff_lt_mul hp).mp this
  have b1 : k * p ≤ 4 * b.val := by rw [hq]; exact Nat.div_mul_le_self _ _
  have b2 : 4 * b.val < (k + 1) * p := by
    have := Nat.lt_succ_iff.mpr (le_refl (4 * b.val / p))
    rw [hq]
    exact (Nat.div_lt_iff_lt_mul hp).mp this
  have a1' : (k : ℝ) * p ≤ 4 * (a.val : ℝ) := by exact_mod_cast a1
  have a2' : 4 * (a.val : ℝ) < ((k : ℝ) + 1) * p := by exact_mod_cast a2
  have b1' : (k : ℝ) * p ≤ 4 * (b.val : ℝ) := by exact_mod_cast b1
  have b2' : 4 * (b.val : ℝ) < ((k : ℝ) + 1) * p := by exact_mod_cast b2
  have e2 : 2 * Real.pi * (a.val : ℝ) / p - 2 * Real.pi * (b.val : ℝ) / p =
      Real.pi / 2 * ((4 * (a.val : ℝ) - 4 * (b.val : ℝ)) / p) := by
    field_simp
    ring
  rw [e2]
  have hpi := Real.pi_pos
  have u1 : (4 * (a.val : ℝ) - 4 * (b.val : ℝ)) / p ≤ 1 := by
    rw [div_le_one hP]; linarith
  have u2 : -1 ≤ (4 * (a.val : ℝ) - 4 * (b.val : ℝ)) / p := by
    rw [le_div_iff₀ hP]; linarith
  apply Real.cos_nonneg_of_mem_Icc
  constructor <;> nlinarith

theorem bogolyubov {p : ℕ} [Fact p.Prime] (H : Finset (ZMod p)) (hH : H.Nonempty) :
    ∃ Λ : Finset (ZMod p),
      (Λ.card : ℝ) ≤ (p : ℝ) ^ 2 / (H.card : ℝ) ^ 2 ∧
      (∀ x : ZMod p,
        (∀ γ ∈ Λ, 0 ≤ Real.cos (2 * Real.pi * (((x * γ).val : ℕ) : ℝ) / (p : ℝ))) →
        ∃ a ∈ H, ∃ b ∈ H, ∃ c ∈ H, ∃ d ∈ H, a + b - c - d = x) ∧
      (p : ℝ) / (4 : ℝ) ^ Λ.card ≤
        (((Finset.univ : Finset (ZMod p)).filter
          (fun x => ∀ γ ∈ Λ, 0 ≤ Real.cos (2 * Real.pi * (((x * γ).val : ℕ) : ℝ) / (p : ℝ)))).card : ℝ) := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hP : (0 : ℝ) < p := by exact_mod_cast hp
  set n : ℝ := (H.card : ℝ) with hn
  have hn1 : 1 ≤ n := by
    rw [hn]; exact_mod_cast hH.card_pos
  have hnP : n ≤ p := by
    have := Finset.card_le_univ H
    rw [ZMod.card] at this
    rw [hn]; exact_mod_cast this
  have hpar := hh_parseval H
  have hh0 : ‖hh H 0‖ = n := by rw [hh_zero]; simp [hn]
  set Λ : Finset (ZMod p) := Finset.univ.filter (fun γ => n ^ 3 ≤ (p : ℝ) * ‖hh H γ‖ ^ 2) with hΛ
  have h0Λ : (0 : ZMod p) ∈ Λ := by
    rw [hΛ, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hh0]
    nlinarith [pow_pos (by linarith : (0 : ℝ) < n) 2]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod p))
    (fun γ => n ^ 3 ≤ (p : ℝ) * ‖hh H γ‖ ^ 2) (fun γ => ‖hh H γ‖ ^ 2)
  rw [← hΛ] at hsplit
  set Λc : Finset (ZMod p) := Finset.univ.filter (fun γ => ¬ n ^ 3 ≤ (p : ℝ) * ‖hh H γ‖ ^ 2)
    with hΛc
  have hΛ0 : n ^ 2 ≤ ∑ γ ∈ Λ, ‖hh H γ‖ ^ 2 := by
    have := Finset.single_le_sum (f := fun γ => ‖hh H γ‖ ^ 2) (s := Λ)
      (fun γ _ => by positivity) h0Λ
    simpa [hh0] using this
  have hΛcnn : 0 ≤ ∑ γ ∈ Λc, ‖hh H γ‖ ^ 2 := Finset.sum_nonneg fun γ _ => by positivity
  refine ⟨Λ, ?_, ?_, ?_⟩
  · -- size of the spectrum
    have h1 : (Λ.card : ℝ) * n ^ 3 ≤ (p : ℝ) * ∑ γ ∈ Λ, ‖hh H γ‖ ^ 2 := by
      rw [Finset.mul_sum]
      calc (Λ.card : ℝ) * n ^ 3 = ∑ _γ ∈ Λ, n ^ 3 := by simp
        _ ≤ _ := Finset.sum_le_sum fun γ hγ => (Finset.mem_filter.mp hγ).2
    have h2 : ∑ γ ∈ Λ, ‖hh H γ‖ ^ 2 ≤ (p : ℝ) * n := by linarith
    have hn0 : (0 : ℝ) < n := by linarith
    rw [le_div_iff₀ (by positivity)]
    have h3 : (Λ.card : ℝ) * n ^ 3 ≤ (p : ℝ) * ((p : ℝ) * n) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 hP.le)
    have h4 : n * ((Λ.card : ℝ) * n ^ 2) ≤ n * ((p : ℝ) ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left h4 hn0
  · -- the Bohr set lies in 2H - 2H
    intro x hx
    by_contra hno
    have hzero : ∑ q ∈ H ×ˢ H, ∑ q' ∈ H ×ˢ H,
        (if q.1 + q.2 - (q'.1 + q'.2) + -x = 0 then (p : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun q' hq' => ?_
      rw [if_neg]
      intro h
      apply hno
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hq
      obtain ⟨hc, hd⟩ := Finset.mem_product.mp hq'
      exact ⟨q.1, ha, q.2, hb, q'.1, hc, q'.2, hd, by linear_combination h⟩
    have hid := count_identity H x
    rw [hzero] at hid
    have hre := congrArg Complex.re hid
    rw [Complex.re_sum] at hre
    have hterm : ∀ γ : ZMod p,
        ((((‖hh H γ‖ ^ 2) ^ 2 : ℝ) : ℂ) * stdAddChar (γ * (-x))).re =
          (‖hh H γ‖ ^ 2) ^ 2 * Real.cos (2 * Real.pi * (((x * γ).val : ℕ) : ℝ) / (p : ℝ)) := by
      intro γ
      rw [Complex.re_ofReal_mul, show γ * (-x) = -(x * γ) by ring, ← OMA.EN.chi_conj,
        Complex.conj_re, chi_re]
    simp_rw [hterm] at hre
    simp only [Complex.zero_re] at hre
    have hs2 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod p))
      (fun γ => n ^ 3 ≤ (p : ℝ) * ‖hh H γ‖ ^ 2)
      (fun γ => (‖hh H γ‖ ^ 2) ^ 2 * Real.cos (2 * Real.pi * (((x * γ).val : ℕ) : ℝ) / (p : ℝ)))
    rw [← hΛ, ← hΛc, hre] at hs2
    have hA : n ^ 4 ≤ ∑ γ ∈ Λ,
        (‖hh H γ‖ ^ 2) ^ 2 * Real.cos (2 * Real.pi * (((x * γ).val : ℕ) : ℝ) / (p : ℝ)) := by
      have := Finset.single_le_sum (f := fun γ =>
        (‖hh H γ‖ ^ 2) ^ 2 * Real.cos (2 * Real.pi * (((x * γ).val : ℕ) : ℝ) / (p : ℝ))) (s := Λ)
        (fun γ hγ => mul_nonneg (by positivity) (hx γ hγ)) h0Λ
      have e : (‖hh H 0‖ ^ 2) ^ 2 *
          Real.cos (2 * Real.pi * (((x * 0).val : ℕ) : ℝ) / (p : ℝ)) = n ^ 4 := by
        rw [hh0]; simp; ring
      rw [← e]
      exact this
    have hB : -((n ^ 3 / p) * ∑ γ ∈ Λc, ‖hh H γ‖ ^ 2) ≤ ∑ γ ∈ Λc,
        (‖hh H γ‖ ^ 2) ^ 2 * Real.cos (2 * Real.pi * (((x * γ).val : ℕ) : ℝ) / (p : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun γ hγ => ?_
      have hlt : (p : ℝ) * ‖hh H γ‖ ^ 2 < n ^ 3 := not_le.mp (Finset.mem_filter.mp hγ).2
      have hle : ‖hh H γ‖ ^ 2 ≤ n ^ 3 / p := by
        rw [le_div_iff₀ hP]; linarith
      have hc := Real.neg_one_le_cos (2 * Real.pi * (((x * γ).val : ℕ) : ℝ) / (p : ℝ))
      have hw : (0 : ℝ) ≤ ‖hh H γ‖ ^ 2 := by positivity
      have h1 : (‖hh H γ‖ ^ 2) ^ 2 ≤ n ^ 3 / p * ‖hh H γ‖ ^ 2 := by
        calc (‖hh H γ‖ ^ 2) ^ 2 = ‖hh H γ‖ ^ 2 * ‖hh H γ‖ ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hle hw
      nlinarith [sq_nonneg (‖hh H γ‖ ^ 2)]
    have hC : (n ^ 3 / p) * ∑ γ ∈ Λc, ‖hh H γ‖ ^ 2 ≤ (n ^ 3 / p) * ((p : ℝ) * n - n ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hD : (n ^ 3 / p) * ((p : ℝ) * n - n ^ 2) = n ^ 4 - n ^ 5 / p := by
      field_simp
    have hE : 0 < n ^ 5 / p := by positivity
    linarith
  · -- size of the Bohr set by pigeonhole on quadrants
    set B := (Finset.univ : Finset (ZMod p)).filter
      (fun x => ∀ γ ∈ Λ, 0 ≤ Real.cos (2 * Real.pi * (((x * γ).val : ℕ) : ℝ) / (p : ℝ))) with hB
    let qd : ZMod p → (Λ → Fin 4) := fun x γ =>
      ⟨4 * (x * γ.1).val / p, by
        have := ZMod.val_lt (x * γ.1)
        exact (Nat.div_lt_iff_lt_mul hp).mpr (by omega)⟩
    have hfib := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (ZMod p)))
      (t := (Finset.univ : Finset (Λ → Fin 4))) (f := qd) (fun x _ => Finset.mem_univ _)
    rw [Finset.card_univ, ZMod.card] at hfib
    have hcardT : (Finset.univ : Finset (Λ → Fin 4)).card = 4 ^ Λ.card := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    have hex : ∃ y : Λ → Fin 4, (p : ℝ) / (4 : ℝ) ^ Λ.card ≤
        (((Finset.univ : Finset (ZMod p)).filter (fun x => qd x = y)).card : ℝ) := by
      by_contra hcon
      have hall : ∀ y : Λ → Fin 4,
          (((Finset.univ : Finset (ZMod p)).filter (fun x => qd x = y)).card : ℝ) <
            (p : ℝ) / (4 : ℝ) ^ Λ.card := fun y => not_le.mp (fun h => hcon ⟨y, h⟩)
      have hfibR : ((p : ℕ) : ℝ) = ∑ y : Λ → Fin 4,
          (((Finset.univ : Finset (ZMod p)).filter (fun x => qd x = y)).card : ℝ) := by
        exact_mod_cast hfib
      have hlt : ((p : ℕ) : ℝ) < ∑ _y : Λ → Fin 4, (p : ℝ) / (4 : ℝ) ^ Λ.card :=
        lt_of_eq_of_lt hfibR
          (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun y _ => hall y)
      rw [Finset.sum_const, hcardT] at hlt
      simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hlt
      have : (4 : ℝ) ^ Λ.card * ((p : ℝ) / (4 : ℝ) ^ Λ.card) = p := by
        field_simp
      linarith
    obtain ⟨y, hy⟩ := hex
    set F := (Finset.univ : Finset (ZMod p)).filter (fun x => qd x = y) with hF
    have hFpos : (0 : ℝ) < (F.card : ℝ) := lt_of_lt_of_le (by positivity) hy
    have hFne : F.Nonempty := Finset.card_pos.mp (by exact_mod_cast hFpos)
    obtain ⟨x0, hx0⟩ := hFne
    have hle : F.card ≤ B.card := by
      apply Finset.card_le_card_of_injOn (fun x => x - x0)
      · intro x hx
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, hB]
        intro γ hγ
        have e1 : qd x = y := (Finset.mem_filter.mp hx).2
        have e2 : qd x0 = y := (Finset.mem_filter.mp hx0).2
        have e3 := congrFun (e1.trans e2.symm) ⟨γ, hγ⟩
        have e4 : 4 * (x * γ).val / p = 4 * (x0 * γ).val / p := by
          simpa [qd] using congrArg Fin.val e3
        have := cos_diff (x * γ) (x0 * γ) e4
        rwa [← sub_mul] at this
      · intro a _ b _ hab
        exact sub_left_injective hab
    calc (p : ℝ) / (4 : ℝ) ^ Λ.card ≤ F.card := hy
      _ ≤ B.card := by exact_mod_cast hle

end OMA.BG


theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R3_H2_R1_H4_R1.H3 := by
  intro p _ H hH
  exact OMA.BG.bogolyubov H hH
