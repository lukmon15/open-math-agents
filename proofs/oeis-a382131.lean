import OMAStatements.S_oeis_a382131
import Mathlib

/-!
Proof of the OEIS A382131 asymptotic conjecture `a(n) ~ exp(n - 1)`.

Write `c m` for the `m`-th term of A381767: `c 1 = 1` and `c m = ⌈m^(m/(m-1))⌉` for `m ≥ 2`.
Following the structure of the A387243 proof, `c` is strictly increasing and for `n ≥ 1`,
`a n = K + n`, where `K = sInf {k : ℕ | 0 < k ∧ (k + n)^k < (k + 1)^(k + 1)}`.
Moreover, the set `Sset n` is upward-closed (by the core inequality `(N+1)^(j+1) < (j+2)^(j+2)`).

Upper bound: any `k` with `exp(n - 1) < k + n` lies in `Sset n`, so taking
`k = ⌊exp(n - 1)⌋₊ + 1 - n` gives `a n ≤ exp(n - 1) + 1`.

Lower bound: with `δ n = n^2 / exp(n - 2)` and `R = exp(n - 1 - δ n)`, for `n ≥ 3` and `δ n ≤ 1`,
setting `M = ⌊R⌋₊ - 1` yields `log(M + 1) ≤ n - 1 - δ n ≤ M * log((M + n)/(M + 1))` via
`1 - x⁻¹ ≤ log x`, hence `(M + 1)^(M + 1) ≤ (M + n)^M` and `M ∉ Sset n`. Upward-closure gives
`M < K`, so `exp(n - 1) * exp(-δ n) = R < M + n ≤ a n`. Since `δ n → 0`, the squeeze theorem
gives `a n / exp(n - 1) → 1`.
-/

namespace OMA.A382131Proof

open OMA.S_oeis_a382131

/-! ## The integer form of A381767 -/

noncomputable def c (m : ℕ) : ℕ :=
  if m = 1 then 1 else ⌈(m : ℝ) ^ ((m : ℝ) / ((m : ℝ) - 1))⌉₊

theorem c_one : c 1 = 1 := by
  simp [c]

theorem c_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    c m = ⌈(m : ℝ) ^ ((m : ℝ) / ((m : ℝ) - 1))⌉₊ := by
  rw [c, if_neg (show m ≠ 1 by omega)]

theorem rpow_pow_sub_one {m : ℕ} (hm : 2 ≤ m) :
    ((m : ℝ) ^ ((m : ℝ) / ((m : ℝ) - 1))) ^ (m - 1) = (m : ℝ) ^ m := by
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hm1 : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  rw [← Real.rpow_natCast, ← Real.rpow_mul hm0]
  have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hsub, div_mul_cancel₀ _ hm1, Real.rpow_natCast]

theorem lt_c_iff {m N : ℕ} (hm : 2 ≤ m) : N < c m ↔ N ^ (m - 1) < m ^ m := by
  rw [c_of_two_le hm]
  have hrpos : 0 < (m : ℝ) ^ ((m : ℝ) / ((m : ℝ) - 1)) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < m by omega)) _
  rw [Nat.lt_ceil]
  have hpow : (N : ℝ) < (m : ℝ) ^ ((m : ℝ) / ((m : ℝ) - 1)) ↔
      (N : ℝ) ^ (m - 1) < ((m : ℝ) ^ ((m : ℝ) / ((m : ℝ) - 1))) ^ (m - 1) :=
    (pow_lt_pow_iff_left₀ (Nat.cast_nonneg N) (le_of_lt hrpos) (by omega : m - 1 ≠ 0)).symm
  rw [hpow, rpow_pow_sub_one hm]
  constructor
  · intro h
    exact_mod_cast h
  · intro h
    exact_mod_cast h

theorem c_pos {m : ℕ} (hm : 2 ≤ m) : 0 < c m := by
  rw [lt_c_iff hm, zero_pow (show m - 1 ≠ 0 by omega)]
  exact pow_pos (by omega) m

/-! ## The real inequality `X_j + 1 ≤ X_(j+1)` -/

theorem key_log {t : ℝ} (ht : 0 < t) : (t + 1) * Real.log (t + 1) ^ 2 ≤ t ^ 2 := by
  have ht1 : 0 < t + 1 := by linarith
  have hL0 : 0 ≤ Real.log (t + 1) := Real.log_nonneg (by linarith)
  have hs : Real.log (t + 1) / 2 ≤ Real.sinh (Real.log (t + 1) / 2) :=
    Real.self_le_sinh_iff.mpr (div_nonneg hL0 (by norm_num))
  rw [Real.sinh_eq, Real.exp_neg] at hs
  have hw0 : 0 < Real.exp (Real.log (t + 1) / 2) := Real.exp_pos _
  have hw2 : Real.exp (Real.log (t + 1) / 2) ^ 2 = t + 1 := by
    rw [sq, ← Real.exp_add, add_halves, Real.exp_log ht1]
  generalize Real.exp (Real.log (t + 1) / 2) = w at hs hw0 hw2
  generalize Real.log (t + 1) = L at hs hL0 ⊢
  have h1 : L * w ≤ t := by
    have h2 : L / 2 * w ≤ (w - w⁻¹) / 2 * w := mul_le_mul_of_nonneg_right hs (le_of_lt hw0)
    have h3 : (w - w⁻¹) / 2 * w = (w * w - w⁻¹ * w) / 2 := by ring
    rw [inv_mul_cancel₀ (ne_of_gt hw0)] at h3
    rw [h3, ← sq, hw2] at h2
    linarith
  have h4 : 0 ≤ L * w := mul_nonneg hL0 (le_of_lt hw0)
  have h5 : (L * w) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ h4 h1 2
  calc (t + 1) * L ^ 2 = (L * w) ^ 2 := by rw [mul_pow, hw2]; ring
    _ ≤ t ^ 2 := h5

theorem phi_hasDeriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => Real.exp ((s + 1) * Real.log (s + 1) / s) - s)
      (Real.exp ((t + 1) * Real.log (t + 1) / t) * ((t - Real.log (t + 1)) / t ^ 2) - 1) t := by
  have ht1 : t + 1 ≠ 0 := ne_of_gt (by linarith)
  have h1 : HasDerivAt (fun s : ℝ => s + 1) 1 t := (hasDerivAt_id' t).add_const 1
  have h2 : HasDerivAt (fun s : ℝ => Real.log (s + 1)) (1 / (t + 1)) t := h1.log ht1
  have h3 : HasDerivAt (fun s : ℝ => (s + 1) * Real.log (s + 1))
      (1 * Real.log (t + 1) + (t + 1) * (1 / (t + 1))) t := h1.mul h2
  have h4 : HasDerivAt (fun s : ℝ => (s + 1) * Real.log (s + 1) / s)
      (((1 * Real.log (t + 1) + (t + 1) * (1 / (t + 1))) * t - (t + 1) * Real.log (t + 1) * 1) / t ^ 2) t :=
    h3.div (hasDerivAt_id' t) (ne_of_gt ht)
  have h5 : HasDerivAt (fun s : ℝ => Real.exp ((s + 1) * Real.log (s + 1) / s))
      (Real.exp ((t + 1) * Real.log (t + 1) / t) *
        (((1 * Real.log (t + 1) + (t + 1) * (1 / (t + 1))) * t - (t + 1) * Real.log (t + 1) * 1) / t ^ 2)) t :=
    h4.exp
  have h6 : HasDerivAt (fun s : ℝ => Real.exp ((s + 1) * Real.log (s + 1) / s) - s)
      (Real.exp ((t + 1) * Real.log (t + 1) / t) *
        (((1 * Real.log (t + 1) + (t + 1) * (1 / (t + 1))) * t - (t + 1) * Real.log (t + 1) * 1) / t ^ 2)
        - 1) t :=
    h5.sub (hasDerivAt_id' t)
  refine h6.congr_deriv ?_
  rw [mul_one_div_cancel ht1]
  ring

theorem phi_deriv_nonneg {x : ℝ} (hx : 0 < x) :
    0 ≤ Real.exp ((x + 1) * Real.log (x + 1) / x) * ((x - Real.log (x + 1)) / x ^ 2) - 1 := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hx1 : 0 < x + 1 := by linarith
  have hL0 : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith)
  have hLx : Real.log (x + 1) ≤ x := by
    have := Real.log_le_sub_one_of_pos hx1
    linarith
  have hkey := key_log hx
  have hsplit : (x + 1) * Real.log (x + 1) / x = Real.log (x + 1) + Real.log (x + 1) / x := by
    rw [add_mul, one_mul, add_div, mul_div_cancel_left₀ _ hx0]
  have hE : Real.exp ((x + 1) * Real.log (x + 1) / x) =
      (x + 1) * Real.exp (Real.log (x + 1) / x) := by
    rw [hsplit, Real.exp_add, Real.exp_log hx1]
  have hexp := Real.add_one_le_exp (Real.log (x + 1) / x)
  have hqx : Real.log (x + 1) / x * x = Real.log (x + 1) := div_mul_cancel₀ _ hx0
  rw [hE]
  generalize Real.log (x + 1) / x = q at hexp hqx ⊢
  generalize Real.log (x + 1) = L at hL0 hLx hkey hqx ⊢
  have hxL : 0 ≤ x - L := by linarith
  have hx2 : 0 < x ^ 2 := pow_pos hx 2
  have hq2 : (x + 1) * q ^ 2 ≤ 1 := by
    have h1 : (x + 1) * q ^ 2 * x ^ 2 ≤ 1 * x ^ 2 := by
      have e : (x + 1) * q ^ 2 * x ^ 2 = (x + 1) * (q * x) ^ 2 := by ring
      rw [e, hqx, one_mul]
      exact hkey
    exact le_of_mul_le_mul_right h1 hx2
  have hB : x ^ 2 ≤ (x + 1) * (q + 1) * (x - L) := by
    rw [← hqx]
    nlinarith [mul_nonneg (le_of_lt hx) (sub_nonneg.mpr hq2)]
  have hA : (x + 1) * (q + 1) * (x - L) ≤ (x + 1) * Real.exp q * (x - L) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (le_of_lt hx1)) hxL
  have hC : x ^ 2 ≤ (x + 1) * Real.exp q * (x - L) := le_trans hB hA
  have hD : x ^ 2 * (x ^ 2)⁻¹ ≤ (x + 1) * Real.exp q * (x - L) * (x ^ 2)⁻¹ :=
    mul_le_mul_of_nonneg_right hC (le_of_lt (inv_pos.mpr hx2))
  rw [mul_inv_cancel₀ (ne_of_gt hx2)] at hD
  have hF : (x + 1) * Real.exp q * ((x - L) / x ^ 2) =
      (x + 1) * Real.exp q * (x - L) * (x ^ 2)⁻¹ := by
    rw [div_eq_mul_inv]
    ring
  rw [hF]
  linarith

theorem phi_mono :
    MonotoneOn (fun s : ℝ => Real.exp ((s + 1) * Real.log (s + 1) / s) - s) (Set.Ioi 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg
    (f' := fun t : ℝ => Real.exp ((t + 1) * Real.log (t + 1) / t) * ((t - Real.log (t + 1)) / t ^ 2) - 1)
    (convex_Ioi 0) ?_ ?_ ?_
  · intro x hx
    exact (phi_hasDeriv (Set.mem_Ioi.mp hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx ⊢
    exact (phi_hasDeriv (Set.mem_Ioi.mp hx)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact phi_deriv_nonneg (Set.mem_Ioi.mp hx)

theorem X_pow (j : ℕ) (hj : 1 ≤ j) :
    Real.exp (((j : ℝ) + 1) * Real.log ((j : ℝ) + 1) / (j : ℝ)) ^ j = ((j : ℝ) + 1) ^ (j + 1) := by
  have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  rw [← Real.exp_nat_mul]
  have h : (j : ℝ) * (((j : ℝ) + 1) * Real.log ((j : ℝ) + 1) / (j : ℝ)) =
      ((j + 1 : ℕ) : ℝ) * Real.log ((j : ℝ) + 1) := by
    rw [mul_div_assoc', mul_div_cancel_left₀ _ hj0, Nat.cast_succ]
  rw [h, Real.exp_nat_mul, Real.exp_log (show (0 : ℝ) < (j : ℝ) + 1 by positivity)]

/-- The core step: `N^j < (j+1)^(j+1)` implies `(N+1)^(j+1) < (j+2)^(j+2)`. -/
theorem core (j N : ℕ) (hj : 1 ≤ j) (h : N ^ j < (j + 1) ^ (j + 1)) :
    (N + 1) ^ (j + 1) < (j + 1 + 1) ^ (j + 1 + 1) := by
  have hX := X_pow j hj
  have hY : Real.exp (((j : ℝ) + 1 + 1) * Real.log ((j : ℝ) + 1 + 1) / ((j : ℝ) + 1)) ^ (j + 1) =
      ((j : ℝ) + 1 + 1) ^ (j + 1 + 1) := by
    have := X_pow (j + 1) (by omega)
    rw [Nat.cast_succ] at this
    exact this
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hm := phi_mono (Set.mem_Ioi.mpr hj0) (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < (j : ℝ) + 1))
    (by linarith : (j : ℝ) ≤ (j : ℝ) + 1)
  have hm' : Real.exp (((j : ℝ) + 1) * Real.log ((j : ℝ) + 1) / (j : ℝ)) - (j : ℝ) ≤
      Real.exp (((j : ℝ) + 1 + 1) * Real.log ((j : ℝ) + 1 + 1) / ((j : ℝ) + 1)) - ((j : ℝ) + 1) := hm
  have hX0 : 0 ≤ Real.exp (((j : ℝ) + 1) * Real.log ((j : ℝ) + 1) / (j : ℝ)) :=
    le_of_lt (Real.exp_pos _)
  have hNX : (N : ℝ) < Real.exp (((j : ℝ) + 1) * Real.log ((j : ℝ) + 1) / (j : ℝ)) := by
    by_contra hc
    have h1 := pow_le_pow_left₀ hX0 (not_lt.mp hc) j
    rw [hX] at h1
    have h2 : (N : ℝ) ^ j < ((j : ℝ) + 1) ^ (j + 1) := by exact_mod_cast h
    linarith
  have h3 : ((N : ℝ) + 1) ^ (j + 1) <
      Real.exp (((j : ℝ) + 1 + 1) * Real.log ((j : ℝ) + 1 + 1) / ((j : ℝ) + 1)) ^ (j + 1) :=
    pow_lt_pow_left₀ (by linarith) (by positivity) (by omega)
  rw [hY] at h3
  exact_mod_cast h3

/-! ## Monotonicity of `c` -/

theorem c_lt_succ (i : ℕ) : c (i + 1) < c (i + 1 + 1) := by
  rcases Nat.eq_zero_or_pos i with h0 | hi
  · subst h0
    show c 1 < c 2
    rw [c_one, lt_c_iff (le_refl 2)]
    norm_num
  · have h2 : 2 ≤ i + 1 := by omega
    have hc : 1 ≤ c (i + 1) := c_pos h2
    have h1 : c (i + 1) - 1 < c (i + 1) := by omega
    rw [lt_c_iff h2, Nat.add_sub_cancel] at h1
    have h3 := core i (c (i + 1) - 1) hi h1
    rw [Nat.sub_add_cancel hc] at h3
    rw [lt_c_iff (m := i + 1 + 1) (by omega), show i + 1 + 1 - 1 = i + 1 by omega]
    exact h3

theorem c_strictMono : StrictMono (fun i : ℕ => c (i + 1)) :=
  strictMono_nat_of_lt_succ (fun i => c_lt_succ i)

theorem c_lt_c {x y : ℕ} (hx : 1 ≤ x) (hxy : x < y) : c x < c y := by
  have h : c (x - 1 + 1) < c (y - 1 + 1) := c_strictMono (show x - 1 < y - 1 by omega)
  rwa [Nat.sub_add_cancel hx, Nat.sub_add_cancel (by omega : 1 ≤ y)] at h

theorem c_le_c {x y : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) : c x ≤ c y := by
  rcases Nat.lt_or_eq_of_le hxy with h | h
  · exact le_of_lt (c_lt_c hx h)
  · rw [h]

theorem c_ge {m : ℕ} (hm : 1 ≤ m) : m ≤ c m := by
  induction m, hm using Nat.le_induction with
  | base => exact le_of_eq c_one.symm
  | succ m hm ih =>
    have := c_lt_c hm (show m < m + 1 by omega)
    omega

/-! ## Counting the complement `IsTerm` -/

theorem inA381767_iff (x : ℕ) : InA381767 x ↔ ∃ m : ℕ, 1 ≤ m ∧ c m = x := by
  unfold InA381767
  constructor
  · rintro (rfl | ⟨n, hn, rfl⟩)
    · exact ⟨1, le_refl 1, c_one⟩
    · exact ⟨n, by omega, c_of_two_le hn⟩
  · rintro ⟨m, hm, rfl⟩
    rcases Nat.eq_or_lt_of_le hm with rfl | hlt
    · exact Or.inl c_one
    · exact Or.inr ⟨m, by omega, c_of_two_le (by omega)⟩

theorem not_IsTerm_c {m : ℕ} (hm : 1 ≤ m) : ¬ IsTerm (c m) := by
  intro h
  exact h.2 ((inA381767_iff (c m)).mpr ⟨m, hm, rfl⟩)

theorem IsTerm_between {m y : ℕ} (hm : 1 ≤ m) (h1 : c m < y) (h2 : y < c (m + 1)) :
    IsTerm y := by
  refine ⟨by omega, fun h => ?_⟩
  obtain ⟨m', hm', he⟩ := (inA381767_iff y).mp h
  rcases Nat.lt_or_ge m m' with hlt | hge
  · have := c_le_c (by omega : 1 ≤ m + 1) (show m + 1 ≤ m' by omega)
    omega
  · have := c_le_c hm' hge
    omega

theorem count_between_of [DecidablePred IsTerm] {m : ℕ} (hm : 1 ≤ m)
    (hA : Nat.count IsTerm (c m + 1) = c m - m) :
    ∀ j : ℕ, c m + j < c (m + 1) →
      Nat.count IsTerm (c m + 1 + j) = c m - m + j := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [Nat.add_zero]
    exact hA
  | succ j ihj =>
    intro hj
    have hj' : c m + j < c (m + 1) := by omega
    have hP : IsTerm (c m + 1 + j) := IsTerm_between hm (by omega) (by omega)
    rw [show c m + 1 + (j + 1) = c m + 1 + j + 1 by omega, Nat.count_succ, ihj hj',
      if_pos hP]
    omega

theorem count_c_succ [DecidablePred IsTerm] {m : ℕ} (hm : 1 ≤ m) :
    Nat.count IsTerm (c m + 1) = c m - m := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hP0 : ¬ IsTerm 0 := fun h => by have := h.1; omega
    have hP1 : ¬ IsTerm 1 := by
      have := not_IsTerm_c (le_refl 1)
      rwa [c_one] at this
    rw [c_one, Nat.count_succ, if_neg hP1]
    have e1 := Nat.count_succ IsTerm 0
    rw [Nat.count_zero, if_neg hP0] at e1
    simpa using e1
  | succ m hm ih =>
    have hlt : c m < c (m + 1) := c_lt_c hm (show m < m + 1 by omega)
    have hge : m ≤ c m := c_ge hm
    have h1 := count_between_of hm ih (c (m + 1) - c m - 1) (by omega)
    rw [show c m + 1 + (c (m + 1) - c m - 1) = c (m + 1) by omega] at h1
    rw [Nat.count_succ, h1, if_neg (not_IsTerm_c (m := m + 1) (by omega))]
    omega

theorem count_between [DecidablePred IsTerm] {m : ℕ} (hm : 1 ≤ m) (j : ℕ)
    (h : c m + j < c (m + 1)) :
    Nat.count IsTerm (c m + 1 + j) = c m - m + j :=
  count_between_of hm (count_c_succ hm) j h

/-! ## Characterization of `a n` via `Sset n` -/

def Sset (n : ℕ) : Set ℕ := {k : ℕ | 0 < k ∧ (k + n) ^ k < (k + 1) ^ (k + 1)}

theorem mem_Sset {n k : ℕ} : k ∈ Sset n ↔ 0 < k ∧ (k + n) ^ k < (k + 1) ^ (k + 1) := Iff.rfl

theorem pow_lt_of_exp (k n : ℕ) (h : Real.exp ((n : ℝ) - 1) < (k : ℝ) + n) :
    (k + n) ^ k < (k + 1) ^ (k + 1) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hkn : (0 : ℝ) < (k : ℝ) + n := lt_trans (Real.exp_pos _) h
  have hq : ((n : ℝ) - 1) / ((k : ℝ) + 1) + 1 = ((k : ℝ) + n) / ((k : ℝ) + 1) := by
    rw [div_add_one (ne_of_gt hk1)]
    ring
  have hexp := Real.add_one_le_exp (((n : ℝ) - 1) / ((k : ℝ) + 1))
  rw [hq] at hexp
  have hpow : (((k : ℝ) + n) / ((k : ℝ) + 1)) ^ (k + 1) ≤ Real.exp ((n : ℝ) - 1) := by
    have h1 := pow_le_pow_left₀ (le_of_lt (div_pos hkn hk1)) hexp (k + 1)
    rw [← Real.exp_nat_mul] at h1
    have h2 : ((k + 1 : ℕ) : ℝ) * (((n : ℝ) - 1) / ((k : ℝ) + 1)) = (n : ℝ) - 1 := by
      rw [Nat.cast_succ, mul_div_assoc', mul_div_cancel_left₀ _ (ne_of_gt hk1)]
    rw [h2] at h1
    exact h1
  have e : ((k : ℝ) + n) = ((k : ℝ) + 1) * (((k : ℝ) + n) / ((k : ℝ) + 1)) := by
    rw [mul_div_assoc', mul_div_cancel_left₀ _ (ne_of_gt hk1)]
  have h3 : ((k : ℝ) + n) ^ (k + 1) ≤ ((k : ℝ) + 1) ^ (k + 1) * Real.exp ((n : ℝ) - 1) := by
    calc ((k : ℝ) + n) ^ (k + 1)
        = ((k : ℝ) + 1) ^ (k + 1) * (((k : ℝ) + n) / ((k : ℝ) + 1)) ^ (k + 1) := by
          rw [← mul_pow, ← e]
      _ ≤ ((k : ℝ) + 1) ^ (k + 1) * Real.exp ((n : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
  have h4 : ((k : ℝ) + n) ^ k * ((k : ℝ) + n) < ((k : ℝ) + 1) ^ (k + 1) * ((k : ℝ) + n) := by
    rw [← pow_succ]
    calc ((k : ℝ) + n) ^ (k + 1) ≤ ((k : ℝ) + 1) ^ (k + 1) * Real.exp ((n : ℝ) - 1) := h3
      _ < ((k : ℝ) + 1) ^ (k + 1) * ((k : ℝ) + n) :=
          mul_lt_mul_of_pos_left h (by positivity)
  have h5 := lt_of_mul_lt_mul_right h4 (le_of_lt hkn)
  exact_mod_cast h5

theorem Sset_nonempty (n : ℕ) : (Sset n).Nonempty := by
  refine ⟨3 ^ n, by positivity, pow_lt_of_exp _ _ ?_⟩
  have h1 : Real.exp ((n : ℝ) - 1) < Real.exp (n : ℝ) := Real.exp_lt_exp.mpr (by linarith)
  have h2 : Real.exp (n : ℝ) = Real.exp 1 ^ n := by rw [← Real.exp_nat_mul, mul_one]
  have h3 : Real.exp 1 ^ n ≤ (3 : ℝ) ^ n :=
    pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) (le_of_lt Real.exp_one_lt_three) n
  have h4 : (((3 ^ n : ℕ) : ℝ)) = (3 : ℝ) ^ n := by norm_num
  rw [h4]
  have h5 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

theorem Sset_upward {n k m : ℕ} (hk : k ∈ Sset n) (hkm : k ≤ m) : m ∈ Sset n := by
  induction m, hkm using Nat.le_induction with
  | base => exact hk
  | succ j hkj ih =>
    refine ⟨by omega, ?_⟩
    rw [show j + 1 + n = j + n + 1 by omega]
    exact core j (j + n) ih.1 ih.2

theorem a_eq_sInf_add (n : ℕ) (hn : 1 ≤ n) : a n = sInf (Sset n) + n := by
  classical
  have hne : (Sset n).Nonempty := Sset_nonempty n
  obtain ⟨K, hKdef⟩ : ∃ K, sInf (Sset n) = K := ⟨_, rfl⟩
  have hK : K ∈ Sset n := by
    rw [← hKdef]
    exact Nat.sInf_mem hne
  have hle : ∀ k, k ∈ Sset n → K ≤ k := by
    intro k hk
    rw [← hKdef]
    exact Nat.sInf_le hk
  obtain ⟨hK0, hK1⟩ := mem_Sset.mp hK
  have hup : K + n < c (K + 1) := by
    rw [lt_c_iff (m := K + 1) (by omega), Nat.add_sub_cancel]
    exact hK1
  have hlow : c K ≤ K + n - 1 := by
    rcases Nat.lt_or_ge K 2 with h | h
    · have hK1' : K = 1 := by omega
      rw [hK1', c_one]
      omega
    · by_contra hc
      have h1 : K - 1 + n < c K := by omega
      rw [lt_c_iff h] at h1
      have hmem : K - 1 ∈ Sset n := by
        rw [mem_Sset]
        refine ⟨by omega, ?_⟩
        rw [show K - 1 + 1 = K by omega]
        exact h1
      have := hle (K - 1) hmem
      omega
  have hcK : K ≤ c K := c_ge hK0
  have hP : IsTerm (K + n) := IsTerm_between hK0 (by omega) hup
  have hcount : Nat.count IsTerm (K + n) = n - 1 := by
    have h1 := count_between hK0 (K + n - 1 - c K) (by omega)
    rw [show c K + 1 + (K + n - 1 - c K) = K + n by omega] at h1
    rw [h1]
    omega
  have hnth : Nat.nth IsTerm (n - 1) = K + n := by
    rw [← hcount]
    exact Nat.nth_count hP
  rw [hKdef]
  exact hnth

/-! ## Upper and lower bounds on `a n` -/

theorem a_le_exp_add_one (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℝ) ≤ Real.exp ((n : ℝ) - 1) + 1 := by
  set N : ℕ := ⌊Real.exp ((n : ℝ) - 1)⌋₊ + 1
  have hEltN : Real.exp ((n : ℝ) - 1) < (N : ℝ) := by
    simpa [N] using Nat.lt_floor_add_one (Real.exp ((n : ℝ) - 1))
  have hnleE : (n : ℝ) ≤ Real.exp ((n : ℝ) - 1) := by
    have := Real.add_one_le_exp ((n : ℝ) - 1)
    linarith
  have hnltN : n < N := by
    exact_mod_cast (lt_of_le_of_lt hnleE hEltN)
  set k : ℕ := N - n
  have hkpos : 0 < k := by omega
  have hkn : k + n = N := by omega
  have hknR : (k : ℝ) + (n : ℝ) = (N : ℝ) := by exact_mod_cast hkn
  have hkmem : k ∈ Sset n := ⟨hkpos, pow_lt_of_exp k n (by linarith)⟩
  have hKle : sInf (Sset n) ≤ k := Nat.sInf_le hkmem
  have ha_le : a n ≤ N := by
    rw [a_eq_sInf_add n hn]
    omega
  have hNle : (N : ℝ) ≤ Real.exp ((n : ℝ) - 1) + 1 := by
    have hfl := Nat.floor_le (le_of_lt (Real.exp_pos ((n : ℝ) - 1)))
    have : (N : ℝ) = (⌊Real.exp ((n : ℝ) - 1)⌋₊ : ℝ) + 1 := by simp [N]
    linarith
  exact le_trans (by exact_mod_cast ha_le) hNle

noncomputable def δ (n : ℕ) : ℝ := (n : ℝ) ^ 2 / Real.exp ((n : ℝ) - 2)

theorem exp_mul_exp_neg_le_a (n : ℕ) (hn : 3 ≤ n) (hδ : δ n ≤ 1) :
    Real.exp ((n : ℝ) - 1) * Real.exp (-(δ n)) ≤ (a n : ℝ) := by
  set R : ℝ := Real.exp ((n : ℝ) - 1 - δ n)
  have hR_eq : Real.exp ((n : ℝ) - 1) * Real.exp (-(δ n)) = R := by
    rw [← Real.exp_add, ← sub_eq_add_neg]
  have hExp_le_R : Real.exp ((n : ℝ) - 2) ≤ R :=
    Real.exp_le_exp.mpr (by linarith)
  have h2_le_R : (2 : ℝ) ≤ R := by
    have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have h2 : Real.exp 1 ≤ Real.exp ((n : ℝ) - 2) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  have h2_le_fl : 2 ≤ ⌊R⌋₊ := Nat.le_floor h2_le_R
  set M : ℕ := ⌊R⌋₊ - 1
  have hM1 : 1 ≤ M := by omega
  have hMsucc : M + 1 = ⌊R⌋₊ := by omega
  have hM1R : (M : ℝ) + 1 ≤ R := by
    have hfl := Nat.floor_le (le_of_lt (Real.exp_pos ((n : ℝ) - 1 - δ n)))
    have hcast : ((M : ℝ) + 1) = (⌊R⌋₊ : ℝ) := by exact_mod_cast hMsucc
    linarith
  have hR_lt_Mn : R < (M : ℝ) + (n : ℝ) := by
    have hlt := Nat.lt_floor_add_one R
    have hcast : ((M : ℝ) + 1) = (⌊R⌋₊ : ℝ) := by exact_mod_cast hMsucc
    have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hExp_lt_Mn : Real.exp ((n : ℝ) - 2) < (M : ℝ) + (n : ℝ) :=
    lt_of_le_of_lt hExp_le_R hR_lt_Mn
  have hMnot : M ∉ Sset n := by
    intro hMmem
    have hMn_pos : (0 : ℝ) < (M : ℝ) + (n : ℝ) := by positivity
    have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have hlog1 : Real.log ((M : ℝ) + 1) ≤ (n : ℝ) - 1 - δ n := by
      calc Real.log ((M : ℝ) + 1) ≤ Real.log R := Real.log_le_log hM1_pos hM1R
        _ = (n : ℝ) - 1 - δ n := Real.log_exp _
    have hlog_inv : ((n : ℝ) - 1) / ((M : ℝ) + (n : ℝ)) ≤
        Real.log (((M : ℝ) + (n : ℝ)) / ((M : ℝ) + 1)) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hMn_pos hM1_pos)
      have h2 : 1 - (((M : ℝ) + (n : ℝ)) / ((M : ℝ) + 1))⁻¹ =
          ((n : ℝ) - 1) / ((M : ℝ) + (n : ℝ)) := by
        field_simp
        ring
      linarith
    have hlog2 : (M : ℝ) * (((n : ℝ) - 1) / ((M : ℝ) + (n : ℝ))) ≤
        (M : ℝ) * Real.log (((M : ℝ) + (n : ℝ)) / ((M : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hlog_inv (Nat.cast_nonneg M)
    have halg : (M : ℝ) * (((n : ℝ) - 1) / ((M : ℝ) + (n : ℝ))) =
        ((n : ℝ) - 1) - (n : ℝ) * ((n : ℝ) - 1) / ((M : ℝ) + (n : ℝ)) := by
      field_simp
      ring
    have hfrac : (n : ℝ) * ((n : ℝ) - 1) / ((M : ℝ) + (n : ℝ)) ≤ δ n := by
      unfold δ
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hnum : (n : ℝ) * ((n : ℝ) - 1) ≤ (n : ℝ) ^ 2 := by nlinarith
      exact div_le_div₀ (by positivity) hnum (Real.exp_pos _) (le_of_lt hExp_lt_Mn)
    have hlog_cmp : Real.log ((M : ℝ) + 1) ≤
        (M : ℝ) * Real.log (((M : ℝ) + (n : ℝ)) / ((M : ℝ) + 1)) := by
      linarith
    have hexp_cmp := Real.exp_le_exp.mpr hlog_cmp
    rw [Real.exp_log hM1_pos, Real.exp_nat_mul, Real.exp_log (div_pos hMn_pos hM1_pos),
      div_pow] at hexp_cmp
    have hpow_le : ((M : ℝ) + 1) ^ (M + 1) ≤ ((M : ℝ) + (n : ℝ)) ^ M := by
      have hmul := mul_le_mul_of_nonneg_right hexp_cmp (le_of_lt (pow_pos hM1_pos M))
      rw [div_mul_cancel₀ _ (ne_of_gt (pow_pos hM1_pos M))] at hmul
      rwa [pow_succ']
    have hnat : (M + 1) ^ (M + 1) ≤ (M + n) ^ M := by exact_mod_cast hpow_le
    exact not_lt.mpr hnat hMmem.2
  have hKmem : sInf (Sset n) ∈ Sset n := Nat.sInf_mem (Sset_nonempty n)
  have hMltK : M < sInf (Sset n) := by
    by_contra hc
    exact hMnot (Sset_upward hKmem (not_lt.mp hc))
  have hMn_le_a : M + n ≤ a n := by
    rw [a_eq_sInf_add n (by omega)]
    omega
  rw [hR_eq]
  exact le_trans (le_of_lt hR_lt_Mn) (by exact_mod_cast hMn_le_a)

/-! ## Asymptotic limit -/

theorem tendsto_δ : Filter.Tendsto δ Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun x : ℝ => x ^ 2 * Real.exp (-x)) Filter.atTop (nhds 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have h2 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * Real.exp (-(n : ℝ))) Filter.atTop (nhds 0) :=
    h1.comp tendsto_natCast_atTop_atTop
  have h3 : Filter.Tendsto (fun n : ℕ => Real.exp 2 * ((n : ℝ) ^ 2 * Real.exp (-(n : ℝ))))
      Filter.atTop (nhds (Real.exp 2 * 0)) :=
    h2.const_mul (Real.exp 2)
  rw [mul_zero] at h3
  refine h3.congr fun n => ?_
  unfold δ
  rw [div_eq_mul_inv, ← Real.exp_neg, show -((n : ℝ) - 2) = 2 + -(n : ℝ) by ring, Real.exp_add]
  ring

theorem tendsto_exp_sub_one :
    Filter.Tendsto (fun n : ℕ => Real.exp ((n : ℝ) - 1)) Filter.atTop Filter.atTop := by
  have hsub : Filter.Tendsto (fun n : ℕ => (n : ℝ) - 1) Filter.atTop Filter.atTop := by
    simpa [sub_eq_add_neg] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
  exact Real.tendsto_exp_atTop.comp hsub

theorem solve :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => Real.exp ((n : ℝ) - 1)) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one
    (Filter.Eventually.of_forall fun n => ne_of_gt (Real.exp_pos _))]
  have hlo_tendsto : Filter.Tendsto (fun n : ℕ => Real.exp (-(δ n))) Filter.atTop (nhds 1) := by
    have hneg : Filter.Tendsto (fun n : ℕ => -(δ n)) Filter.atTop (nhds 0) := by
      simpa using tendsto_δ.neg
    simpa [Real.exp_zero, Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hneg
  have hhi_tendsto :
      Filter.Tendsto (fun n : ℕ => 1 + (Real.exp ((n : ℝ) - 1))⁻¹) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_exp_sub_one)
  have hev_δ : ∀ᶠ n : ℕ in Filter.atTop, δ n ≤ 1 :=
    tendsto_δ.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hev_n : ∀ᶠ n : ℕ in Filter.atTop, 3 ≤ n := Filter.eventually_ge_atTop 3
  have hlo : ∀ᶠ n : ℕ in Filter.atTop,
      Real.exp (-(δ n)) ≤ (a n : ℝ) / Real.exp ((n : ℝ) - 1) := by
    filter_upwards [hev_n, hev_δ] with n hn hδ
    have hpos := Real.exp_pos ((n : ℝ) - 1)
    rw [le_div_iff₀ hpos, mul_comm]
    exact exp_mul_exp_neg_le_a n hn hδ
  have hhi : ∀ᶠ n : ℕ in Filter.atTop,
      (a n : ℝ) / Real.exp ((n : ℝ) - 1) ≤ 1 + (Real.exp ((n : ℝ) - 1))⁻¹ := by
    filter_upwards [hev_n] with n hn
    have hpos := Real.exp_pos ((n : ℝ) - 1)
    have h1 := div_le_div_of_nonneg_right (a_le_exp_add_one n (by omega)) (le_of_lt hpos)
    rw [add_div, div_self (ne_of_gt hpos), one_div] at h1
    exact h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tendsto hhi_tendsto hlo hhi

end OMA.A382131Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a382131.main := by
  exact OMA.A382131Proof.solve
