import OMAStatements.S_oeis_a111499
import Mathlib

/-! Local reduction for A111499. The two analytic estimates are consequences of
Dusart (Acta Arithmetica 102, 2002, p. 296). The four finite counts can be
certified with the A067786 sieve by @umarsxlim. -/

namespace A111499Reduction
open Real OMA.S_oeis_a111499

theorem primePi_eq (x : ℕ) : primePi x = x.primeCounting := by
  have h : {p : ℕ | Nat.Prime p ∧ p ≤ x} = (x.primesLE : Set ℕ) := by
    ext p
    simp [Nat.mem_primesLE, and_comm]
  rw [primePi, h, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.primesLE_card_eq_primeCounting]

private theorem reciprocals {x : ℕ} (hx : 1 < x) (h : ((x : ℝ) / log x + 0.97*x / (log x)^2 ≤ (x.primeCounting : ℝ) ∧
  (x.primeCounting : ℝ) ≤ (x : ℝ) / log x + 1.25*x / (log x)^2)) :
    (log x)^2/(log x+1.25) ≤ (x:ℝ)/x.primeCounting ∧
    (x:ℝ)/x.primeCounting ≤ (log x)^2/(log x+0.97) := by
  have hL := log_pos (show (1:ℝ) < x by exact_mod_cast hx)
  have hpi : 0 < x.primeCounting := by
    by_contra! hz
    have := Nat.primeCounting_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hz)
    omega
  have hp : (0:ℝ) < x.primeCounting := by exact_mod_cast hpi
  obtain ⟨hl, hu⟩ := h
  constructor
  · apply (div_le_div_iff₀ (by linarith : 0 < log (x:ℝ)+1.25) hp).mpr
    field_simp [ne_of_gt hL] at hu
    nlinarith only [hu]
  · apply (div_le_div_iff₀ hp (by linarith : 0 < log (x:ℝ)+0.97)).mpr
    field_simp [ne_of_gt hL] at hl
    nlinarith only [hl]

private theorem compare_ratios {L d u v : ℝ} (hL : 13 ≤ L) (hd : 2.30 ≤ d ∧ d ≤ 2.31)
    (hu : L^2/(L+1.25) ≤ u ∧ u ≤ L^2/(L+0.97))
    (hv : (L+d)^2/(L+d+1.25) ≤ v ∧ v ≤ (L+d)^2/(L+d+0.97)) :
    u+2 ≤ v ∧ v ≤ u+3 := by
  have expand (l c : ℝ) (h : 0 < l+c) :
      l^2/(l+c) = l-c+c^2/(l+c) := by field_simp; ring
  rw [expand _ _ (by linarith), expand _ _ (by linarith)] at hu hv
  have low : (0.97:ℝ)^2/(L+0.97) ≤ 1.25^2/(L+d+1.25) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    linarith
  have high : (0.97:ℝ)^2/(L+d+0.97) ≤ 1.25^2/(L+1.25) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    linarith
  constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]

theorem decade {n : ℕ} (hn : 6 ≤ n) (h : (((10^n : ℕ) : ℝ) / log ((10^n:ℕ):ℝ) + 0.97*((10^n:ℕ):ℝ) / (log ((10^n:ℕ):ℝ))^2 ≤ ((10^n:ℕ).primeCounting : ℝ) ∧
  ((10^n:ℕ).primeCounting : ℝ) ≤ ((10^n : ℕ) : ℝ) / log ((10^n:ℕ):ℝ) + 1.25*((10^n:ℕ):ℝ) / (log ((10^n:ℕ):ℝ))^2))
    (h' : (((10^(n+1) : ℕ) : ℝ) / log ((10^(n+1):ℕ):ℝ) + 0.97*((10^(n+1):ℕ):ℝ) / (log ((10^(n+1):ℕ):ℝ))^2 ≤ ((10^(n+1):ℕ).primeCounting : ℝ) ∧
  ((10^(n+1):ℕ).primeCounting : ℝ) ≤ ((10^(n+1) : ℕ) : ℝ) / log ((10^(n+1):ℕ):ℝ) + 1.25*((10^(n+1):ℕ):ℝ) / (log ((10^(n+1):ℕ):ℝ))^2)) : a (n+1) - a n = 2 ∨ a (n+1) - a n = 3 := by
  have hd : 2.30 ≤ log 10 ∧ log 10 ≤ 2.31 := by
    rw [log_ten_eq]
    constructor <;> linarith [log_two_lt_d9, log_five_lt_d9, log_two_gt_d9, log_five_gt_d9]
  have hL : 13 ≤ (n:ℝ)*log 10 := by
    have hn' : (6:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn') (show 0 ≤ log 10 by linarith [hd.1]), hd.1]
  have hx : ∀ k : ℕ, 0 < k → 1 < (10:ℕ)^k := fun k hk => one_lt_pow₀ (by norm_num) (by omega)
  obtain ⟨h₁,h₂⟩ := reciprocals (hx n (by omega)) h
  obtain ⟨h₃,h₄⟩ := reciprocals (hx (n+1) (by omega)) h'
  have logdec (k : ℕ) : log ((10^k:ℕ):ℝ) = k*log 10 := by push_cast; rw [log_pow]
  rw [logdec] at h₁ h₂ h₃ h₄
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at h₃ h₄
  obtain ⟨lo,hi⟩ := compare_ratios hL hd ⟨h₁,h₂⟩ ⟨h₃,h₄⟩
  have hpos : (0:ℝ) ≤ ((10^n:ℕ):ℝ) / (10^n:ℕ).primeCounting := by positivity
  have ll := Nat.floor_le_floor lo
  have uu := Nat.floor_le_floor hi
  rw [Nat.floor_add_ofNat hpos, Nat.floor_div_eq_div, Nat.floor_div_eq_div] at ll uu
  have hx' := hx n (by omega)
  have hp : 0 < (10^n:ℕ).primeCounting := by
    by_contra! hz
    have := Nat.primeCounting_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hz)
    omega
  have hone : 1 ≤ (10^n:ℕ) / (10^n:ℕ).primeCounting := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [one_mul, ← Nat.primesLE_card_eq_primeCounting]
    have hs : (10^n:ℕ).primesLE ⊆ Finset.Icc 1 (10^n) := by
      intro p hp
      obtain ⟨hpx,hpr⟩ := Nat.mem_primesLE.mp hp
      exact Finset.mem_Icc.mpr ⟨hpr.one_le, hpx⟩
    simpa using Finset.card_le_card hs
  simp only [a, primePi_eq]
  omega

end A111499Reduction

namespace OMA.R_oeis_a111499_R1
open Real OMA.S_oeis_a111499

def H1 : Prop := Nat.primeCounting 1000 = 168 ∧ Nat.primeCounting 10000 = 1229 ∧
  Nat.primeCounting 100000 = 9592 ∧ Nat.primeCounting 1000000 = 78498

def H2 : Prop := ∀ n : ℕ, 6 ≤ n →
  let x : ℕ := 10^n
  (x:ℝ)/log x + 0.97*x/(log x)^2 ≤ (x.primeCounting:ℝ)

def H3 : Prop := ∀ n : ℕ, 6 ≤ n →
  let x : ℕ := 10^n
  (x.primeCounting:ℝ) ≤ (x:ℝ)/log x + 1.25*x/(log x)^2

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a111499.main := by
  intro hsmall hl hu n hn
  by_cases h : n < 6
  · obtain ⟨p3,p4,p5,p6⟩ := hsmall
    interval_cases n <;> norm_num [a, A111499Reduction.primePi_eq, p3,p4,p5,p6]
  · have h6 : 6 ≤ n := by omega
    exact A111499Reduction.decade h6 ⟨hl n h6,hu n h6⟩
      ⟨hl (n+1) (by omega),hu (n+1) (by omega)⟩

end OMA.R_oeis_a111499_R1
