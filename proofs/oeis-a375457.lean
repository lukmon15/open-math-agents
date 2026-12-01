import OMAStatements.S_oeis_a375457
import Mathlib

/-!
# Proof of OEIS A375457: `a(n) / n^n → (e - 1) / exp(exp(-1))`

Proof architecture:
1. Polynomial truncation equivalence: for `k < m`, `[x^k] (PowerSeries.mk f)^n` equals
   `((truncPoly f m)^n).coeff k`.
2. Recurrence & initial values: `a 0 = 1, a 1 = 1, a 2 = 2, a 3 = 11`, and for `n ≥ 2`,
   `a (n - 1) / n^(n - 1) = 1 - (1 / n) * ∑_{k < n} ((P_prev n)^n).coeff k`.
3. Unconditional exact upper bound: whenever `∀ j < n - 1, 0 ≤ a j` (and `n ≥ 3`),
   comparing `Eq(n)` with `((n - 1) / n)^(n - 2) * Eq(n - 1)` yields
   `b (n - 1) ≤ (n / (n - 1))^(n - 1) - n / (n - 1) ≤ e - 1`, where `b j = a j / j^j`.
4. Exact split at `H = n / 2`: writing `P_full n = Q_n + P_big` eliminates all `t ≥ 2` powers
   of `P_big` in degrees `< n`.
5. Positivity induction (`∀ j, 0 ≤ a j` and `∀ j ≥ 1, b j ≤ e - 1`):
   - `n = 2..27`: verified via scale-`2^30` `Nat` interval polynomial arithmetic (`decide`).
   - `n = 28..65`: verified via scale-`2^30` zero-poly-mul `Nat` check using the split (`decide`).
   - `n ≥ 65`: analytic upper bound `< 0.99 < 1` using `2.71828 < e < 2.71829`.
6. Asymptotics:
   - `∑_{r < m} K r * b (m - r) → 1` with `K r = e^{-(r+1)} ∑_{s ≤ r} 1/s!`.
   - Differencing cancels partial sums: `∑_{r < m} w r * b (m - r) → e - 1` with `w r = e^{-r}/r!`.
   - Since `∑_{r ≥ 1} w r = exp(exp(-1)) - 1 < 1`, direct contraction yields `b m → (e - 1) / exp(exp(-1))`.
-/

namespace OMA.A375457Proof

open OMA.S_oeis_a375457 Polynomial Filter Topology BigOperators

/-! ## Section 1: Polynomial truncation and coefficient monotonicity -/

noncomputable def truncPoly (f : ℕ → ℝ) (m : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range m, C (f j) * X ^ j

lemma coeff_truncPoly (f : ℕ → ℝ) (m k : ℕ) :
    (truncPoly f m).coeff k = if k < m then f k else 0 := by
  simp only [truncPoly, finset_sum_coeff, coeff_C_mul_X_pow]
  by_cases hk : k < m
  · rw [if_pos hk, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk.symm]
    · intro h; exact (h (Finset.mem_range.mpr hk)).elim
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    have hkj : k ≠ j := fun h => hk (h ▸ hjm)
    simp [hkj]

lemma powerSeries_coeff_pow_eq_truncPoly (f : ℕ → ℝ) (m : ℕ) :
    ∀ n k : ℕ, k < m →
      PowerSeries.coeff k ((PowerSeries.mk f) ^ n) = ((truncPoly f m) ^ n).coeff k := by
  intro n
  induction n with
  | zero =>
    intro k _
    rw [pow_zero, pow_zero, PowerSeries.coeff_one, Polynomial.coeff_one]
  | succ n ih =>
    intro k hk
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, Polynomial.coeff_mul]
    apply Finset.sum_congr rfl
    intro p hp
    have hsum : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hp1 : p.1 < m := by omega
    have hp2 : p.2 < m := by omega
    rw [ih p.1 hp1, PowerSeries.coeff_mk, coeff_truncPoly, if_pos hp2]

def PolyNonneg (p : Polynomial ℝ) : Prop := ∀ k, 0 ≤ p.coeff k
def PolyLe (p q : Polynomial ℝ) : Prop := ∀ k, p.coeff k ≤ q.coeff k

lemma polyNonneg_zero : PolyNonneg 0 := fun k => by simp
lemma polyNonneg_one : PolyNonneg 1 := fun k => by
  rw [Polynomial.coeff_one]; split_ifs <;> norm_num

lemma polyNonneg_C {c : ℝ} (hc : 0 ≤ c) : PolyNonneg (C c) := fun k => by
  rw [coeff_C]; split_ifs <;> linarith

lemma polyNonneg_X : PolyNonneg (X : Polynomial ℝ) := fun k => by
  rw [coeff_X]; split_ifs <;> norm_num

lemma polyNonneg_X_pow (j : ℕ) : PolyNonneg (X ^ j : Polynomial ℝ) := fun k => by
  rw [coeff_X_pow]; split_ifs <;> norm_num

lemma polyNonneg_add {p q : Polynomial ℝ} (hp : PolyNonneg p) (hq : PolyNonneg q) :
    PolyNonneg (p + q) := fun k => by rw [coeff_add]; linarith [hp k, hq k]

lemma polyNonneg_mul {p q : Polynomial ℝ} (hp : PolyNonneg p) (hq : PolyNonneg q) :
    PolyNonneg (p * q) := fun k => by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp x.1) (hq x.2)

lemma polyNonneg_pow {p : Polynomial ℝ} (hp : PolyNonneg p) (n : ℕ) :
    PolyNonneg (p ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact polyNonneg_one
  | succ n ih => rw [pow_succ]; exact polyNonneg_mul ih hp

lemma polyNonneg_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ)
    (hf : ∀ i ∈ s, PolyNonneg (f i)) : PolyNonneg (∑ i ∈ s, f i) := fun k => by
  rw [finset_sum_coeff]
  exact Finset.sum_nonneg fun i hi => hf i hi k

lemma polyNonneg_truncPoly {f : ℕ → ℝ} {m : ℕ} (hf : ∀ j < m, 0 ≤ f j) :
    PolyNonneg (truncPoly f m) := fun k => by
  rw [coeff_truncPoly]
  split_ifs with h
  · exact hf k h
  · exact le_rfl

lemma polyLe_refl (p : Polynomial ℝ) : PolyLe p p := fun _ => le_rfl

lemma polyLe_add {p₁ q₁ p₂ q₂ : Polynomial ℝ} (h₁ : PolyLe p₁ q₁) (h₂ : PolyLe p₂ q₂) :
    PolyLe (p₁ + p₂) (q₁ + q₂) := fun k => by
  rw [coeff_add, coeff_add]; linarith [h₁ k, h₂ k]

lemma polyLe_mul {p₁ q₁ p₂ q₂ : Polynomial ℝ}
    (hp₁ : PolyNonneg p₁) (hq₂ : PolyNonneg q₂) (h₁ : PolyLe p₁ q₁) (h₂ : PolyLe p₂ q₂) :
    PolyLe (p₁ * p₂) (q₁ * q₂) := fun k => by
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_le_sum
  intro x _
  have hq₁ : 0 ≤ q₁.coeff x.1 := le_trans (hp₁ x.1) (h₁ x.1)
  calc p₁.coeff x.1 * p₂.coeff x.2
      ≤ p₁.coeff x.1 * q₂.coeff x.2 := mul_le_mul_of_nonneg_left (h₂ x.2) (hp₁ x.1)
    _ ≤ q₁.coeff x.1 * q₂.coeff x.2 := mul_le_mul_of_nonneg_right (h₁ x.1) (hq₂ x.2)

lemma polyLe_pow {p q : Polynomial ℝ} (hp : PolyNonneg p) (h : PolyLe p q) (n : ℕ) :
    PolyLe (p ^ n) (q ^ n) := by
  have hq : PolyNonneg q := fun k => le_trans (hp k) (h k)
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact polyLe_refl 1
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact polyLe_mul (polyNonneg_pow hp n) hq ih h

lemma sum_coeff_le_eval_one {p : Polynomial ℝ} (hp : PolyNonneg p) (m : ℕ) :
    ∑ k ∈ Finset.range m, p.coeff k ≤ p.eval 1 := by
  have heval : p.eval 1 = ∑ k ∈ Finset.range (max m (p.natDegree + 1)), p.coeff k := by
    rw [eval_eq_sum_range' (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right m _))]
    simp
  rw [heval]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.range_mono (le_max_left m _)
  · intro k _ _; exact hp k

lemma sum_coeff_sub_le_eval_one {p q : Polynomial ℝ} (h : PolyLe p q) (m : ℕ) :
    ∑ k ∈ Finset.range m, (q.coeff k - p.coeff k) ≤ q.eval 1 - p.eval 1 := by
  have hqp : PolyNonneg (q - p) := fun k => by rw [coeff_sub]; linarith [h k]
  have h1 := sum_coeff_le_eval_one hqp m
  simp only [coeff_sub, eval_sub] at h1
  exact h1

lemma coeff_pow_eq_zero_of_lt {p : Polynomial ℝ} {d : ℕ}
    (hp : ∀ k < d, p.coeff k = 0) :
    ∀ t k : ℕ, k < t * d → (p ^ t).coeff k = 0 := by
  intro t
  induction t with
  | zero => intro k hk; simp at hk
  | succ t ih =>
    intro k hk
    rw [pow_succ, coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    have hsum : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    by_cases h2 : x.2 < d
    · rw [hp x.2 h2, mul_zero]
    · have h1 : x.1 < t * d := by nlinarith
      rw [ih x.1 h1, zero_mul]

lemma coeff_mul_eq_zero_of_right_lt {p q : Polynomial ℝ} {d k : ℕ}
    (hq : ∀ j < d, q.coeff j = 0) (hk : k < d) :
    (p * q).coeff k = 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  have hsum : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [hq x.2 (by omega), mul_zero]

/-! ## Section 2: Recurrence form of `IsA375457` and initial values -/

noncomputable def bSeq (a : ℕ → ℝ) (j : ℕ) : ℝ := a j / (j : ℝ) ^ j

noncomputable def Pfull (a : ℕ → ℝ) (n : ℕ) : Polynomial ℝ :=
  truncPoly (fun j => a j / (n : ℝ) ^ j) n

noncomputable def Pprev (a : ℕ → ℝ) (n : ℕ) : Polynomial ℝ :=
  truncPoly (fun j => a j / (n : ℝ) ^ j) (n - 1)

lemma isA375457_poly {a : ℕ → ℝ} (ha : IsA375457 a) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range n, ((Pfull a n) ^ n).coeff k = (n : ℝ) := by
  have h := ha n hn
  rw [← h]
  apply Finset.sum_congr rfl
  intro k hk
  exact (powerSeries_coeff_pow_eq_truncPoly _ n n k (Finset.mem_range.mp hk)).symm

lemma a_zero_eq_one {a : ℕ → ℝ} (ha : IsA375457 a) : a 0 = 1 := by
  have h := isA375457_poly ha (n := 1) le_rfl
  simp [Pfull, truncPoly] at h
  exact h

lemma Pfull_eq_Pprev_add {a : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) :
    Pfull a n = Pprev a n + C (a (n - 1) / (n : ℝ) ^ (n - 1)) * X ^ (n - 1) := by
  unfold Pfull Pprev truncPoly
  have hn' : n = (n - 1) + 1 := by omega
  conv_lhs => rw [show Finset.range n = Finset.range ((n - 1) + 1) by rw [← hn']]
  rw [Finset.sum_range_succ]

lemma coeff_Pprev_zero {a : ℕ → ℝ} (ha : IsA375457 a) {n : ℕ} (hn : 2 ≤ n) :
    (Pprev a n).coeff 0 = 1 := by
  rw [Pprev, coeff_truncPoly, if_pos (by omega), pow_zero, div_one, a_zero_eq_one ha]

lemma coeff_Pfull_pow_eq {a : ℕ → ℝ} (ha : IsA375457 a) {n k : ℕ} (hn : 2 ≤ n) (hk : k < n) :
    ((Pfull a n) ^ n).coeff k =
      ((Pprev a n) ^ n).coeff k +
      if k = n - 1 then (n : ℝ) * (a (n - 1) / (n : ℝ) ^ (n - 1)) else 0 := by
  rw [Pfull_eq_Pprev_add (by omega), add_comm, add_pow, finsetSum_coeff]
  have h2zero : ∀ t ∈ Finset.range (n + 1), 2 ≤ t →
      ((C (a (n - 1) / (n : ℝ) ^ (n - 1)) * X ^ (n - 1)) ^ t * (Pprev a n) ^ (n - t) *
        (n.choose t : Polynomial ℝ)).coeff k = 0 := by
    intro t _ ht
    rw [mul_comm ((C _ * X ^ _) ^ t), mul_assoc, mul_comm ((C _ * X ^ _) ^ t), ← mul_assoc]
    apply coeff_mul_eq_zero_of_right_lt (d := t * (n - 1))
    · intro j hj
      exact coeff_pow_eq_zero_of_lt (d := n - 1) (fun i hi => by
        rw [coeff_C_mul_X_pow, if_neg (by omega)]) t j hj
    · have : 2 * (n - 1) ≤ t * (n - 1) := Nat.mul_le_mul_right _ ht
      omega
  have hsum : ∑ t ∈ Finset.range (n + 1),
        ((C (a (n - 1) / (n : ℝ) ^ (n - 1)) * X ^ (n - 1)) ^ t * (Pprev a n) ^ (n - t) *
          (n.choose t : Polynomial ℝ)).coeff k =
      ((Pprev a n) ^ n).coeff k +
      ((Pprev a n) ^ (n - 1) * (C (a (n - 1) / (n : ℝ) ^ (n - 1)) * X ^ (n - 1)) *
        (n : Polynomial ℝ)).coeff k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 0 < n + 1))]
    have h0 : ((C (a (n - 1) / (n : ℝ) ^ (n - 1)) * X ^ (n - 1)) ^ 0 * (Pprev a n) ^ (n - 0) *
        (n.choose 0 : Polynomial ℝ)).coeff k = ((Pprev a n) ^ n).coeff k := by simp
    rw [h0]
    congr 1
    have h1mem : (1 : ℕ) ∈ (Finset.range (n + 1)).erase 0 := by
      simp only [Finset.mem_erase, Finset.mem_range]; omega
    rw [← Finset.add_sum_erase _ _ h1mem]
    have h1 : ((C (a (n - 1) / (n : ℝ) ^ (n - 1)) * X ^ (n - 1)) ^ 1 * (Pprev a n) ^ (n - 1) *
        (n.choose 1 : Polynomial ℝ)).coeff k =
      ((Pprev a n) ^ (n - 1) * (C (a (n - 1) / (n : ℝ) ^ (n - 1)) * X ^ (n - 1)) *
        (n : Polynomial ℝ)).coeff k := by
      rw [pow_one, Nat.choose_one_right, mul_comm (C _ * X ^ _)]
    rw [h1]
    have hrest : ∑ t ∈ ((Finset.range (n + 1)).erase 0).erase 1,
        ((C (a (n - 1) / (n : ℝ) ^ (n - 1)) * X ^ (n - 1)) ^ t * (Pprev a n) ^ (n - t) *
          (n.choose t : Polynomial ℝ)).coeff k = 0 := by
      apply Finset.sum_eq_zero
      intro t ht
      simp only [Finset.mem_erase, Finset.mem_range] at ht
      exact h2zero t (Finset.mem_range.mpr ht.2.2) (by omega)
    rw [hrest, add_zero]
  rw [hsum]
  congr 1
  have hmul : (Pprev a n) ^ (n - 1) * (C (a (n - 1) / (n : ℝ) ^ (n - 1)) * X ^ (n - 1)) *
      (n : Polynomial ℝ) =
      C ((n : ℝ) * (a (n - 1) / (n : ℝ) ^ (n - 1))) * ((Pprev a n) ^ (n - 1) * X ^ (n - 1)) := by
    rw [show (n : Polynomial ℝ) = C (n : ℝ) from (map_natCast C n).symm, map_mul]
    ring
  rw [hmul, coeff_C_mul, coeff_mul_X_pow']
  split_ifs with hkn hkn'
  · have hsub : k - (n - 1) = 0 := by omega
    rw [hsub, coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero,
        coeff_Pprev_zero ha hn, one_pow, mul_one]
  · exfalso; omega
  · exfalso; omega
  · rw [mul_zero]

lemma recurrence_eq {a : ℕ → ℝ} (ha : IsA375457 a) {n : ℕ} (hn : 2 ≤ n) :
    a (n - 1) / (n : ℝ) ^ (n - 1) =
      1 - (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, ((Pprev a n) ^ n).coeff k := by
  have h := isA375457_poly ha (by omega : 1 ≤ n)
  have hsum : ∑ k ∈ Finset.range n, ((Pfull a n) ^ n).coeff k =
      (∑ k ∈ Finset.range n, ((Pprev a n) ^ n).coeff k) +
      (n : ℝ) * (a (n - 1) / (n : ℝ) ^ (n - 1)) := by
    calc ∑ k ∈ Finset.range n, ((Pfull a n) ^ n).coeff k
        = ∑ k ∈ Finset.range n, (((Pprev a n) ^ n).coeff k +
            if k = n - 1 then (n : ℝ) * (a (n - 1) / (n : ℝ) ^ (n - 1)) else 0) := by
          apply Finset.sum_congr rfl
          intro k hk
          exact coeff_Pfull_pow_eq ha hn (Finset.mem_range.mp hk)
      _ = (∑ k ∈ Finset.range n, ((Pprev a n) ^ n).coeff k) +
          ∑ k ∈ Finset.range n, (if k = n - 1 then (n : ℝ) * (a (n - 1) / (n : ℝ) ^ (n - 1)) else 0) :=
          Finset.sum_add_distrib
      _ = (∑ k ∈ Finset.range n, ((Pprev a n) ^ n).coeff k) +
          (n : ℝ) * (a (n - 1) / (n : ℝ) ^ (n - 1)) := by
          congr 1
          rw [Finset.sum_ite_eq' (Finset.range n) (n - 1)]
          rw [if_pos (Finset.mem_range.mpr (by omega))]
  rw [hsum] at h
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0] at h ⊢
  linarith

lemma a_one_eq_one {a : ℕ → ℝ} (ha : IsA375457 a) : a 1 = 1 := by
  have h := recurrence_eq ha (n := 2) le_rfl
  have hp : Pprev a 2 = 1 := by
    simp [Pprev, truncPoly, a_zero_eq_one ha]
  rw [hp, one_pow] at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Polynomial.coeff_one] at h
  norm_num at h
  linarith

lemma a_two_eq_two {a : ℕ → ℝ} (ha : IsA375457 a) : a 2 = 2 := by
  have h := recurrence_eq ha (n := 3) (by omega)
  have hp : Pprev a 3 = 1 + C (1 / 3 : ℝ) * X := by
    simp [Pprev, truncPoly, Finset.sum_range_succ, a_zero_eq_one ha, a_one_eq_one ha]
  rw [hp] at h
  have hp3 : (1 + C (1 / 3 : ℝ) * X) ^ 3 =
      C 1 + C (1 : ℝ) * X + C (1 / 3 : ℝ) * X ^ 2 + C (1 / 27 : ℝ) * X ^ 3 := by
    have h1 : (3 : Polynomial ℝ) = C (3 : ℝ) := (map_natCast C 3).symm
    have h2 : (1 : Polynomial ℝ) = C (1 : ℝ) := map_one C |>.symm
    calc (1 + C (1 / 3 : ℝ) * X) ^ 3
        = 1 + 3 * (C (1 / 3 : ℝ) * X) + 3 * (C (1 / 3 : ℝ) ^ 2 * X ^ 2) + C (1 / 3 : ℝ) ^ 3 * X ^ 3 := by ring
      _ = C 1 + C 3 * C (1 / 3 : ℝ) * X + C 3 * C ((1 / 3 : ℝ) ^ 2) * X ^ 2 + C ((1 / 3 : ℝ) ^ 3) * X ^ 3 := by
          rw [h1, h2, ← map_pow, ← map_pow]; ring
      _ = C 1 + C (1 : ℝ) * X + C (1 / 3 : ℝ) * X ^ 2 + C (1 / 27 : ℝ) * X ^ 3 := by
          simp only [← map_mul]; norm_num
  rw [hp3] at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    coeff_add, coeff_C, coeff_C_mul_X_pow, coeff_C_mul, coeff_X] at h
  norm_num at h
  linarith

lemma a_three_eq_eleven {a : ℕ → ℝ} (ha : IsA375457 a) : a 3 = 11 := by
  have h := recurrence_eq ha (n := 4) (by omega)
  have hp : Pprev a 4 = 1 + C (1 / 4 : ℝ) * X + C (1 / 8 : ℝ) * X ^ 2 := by
    simp only [Pprev, truncPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, pow_zero, div_one, pow_one, a_zero_eq_one ha, a_one_eq_one ha, a_two_eq_two ha]
    norm_num
  rw [hp] at h
  have hsq : (1 + C (1 / 4 : ℝ) * X + C (1 / 8 : ℝ) * X ^ 2) ^ 2 =
      C 1 + C (1 / 2 : ℝ) * X + C (5 / 16 : ℝ) * X ^ 2 + C (1 / 16 : ℝ) * X ^ 3 +
      C (1 / 64 : ℝ) * X ^ 4 := by
    have hc2 : (2 : Polynomial ℝ) = C (2 : ℝ) := (map_ofNat C 2).symm
    calc (1 + C (1 / 4 : ℝ) * X + C (1 / 8 : ℝ) * X ^ 2) ^ 2
        = 1 + (2 : Polynomial ℝ) * C (1 / 4 : ℝ) * X +
          (C (1 / 4 : ℝ) ^ 2 + (2 : Polynomial ℝ) * C (1 / 8 : ℝ)) * X ^ 2 +
          (2 : Polynomial ℝ) * C (1 / 4 : ℝ) * C (1 / 8 : ℝ) * X ^ 3 +
          C (1 / 8 : ℝ) ^ 2 * X ^ 4 := by ring
      _ = C 1 + C (1 / 2 : ℝ) * X + C (5 / 16 : ℝ) * X ^ 2 + C (1 / 16 : ℝ) * X ^ 3 +
          C (1 / 64 : ℝ) * X ^ 4 := by
          rw [hc2, ← map_one C]
          simp only [← map_pow, ← map_mul, ← map_add]
          norm_num
  have h4 : (1 + C (1 / 4 : ℝ) * X + C (1 / 8 : ℝ) * X ^ 2) ^ 4 =
      (C 1 + C (1 / 2 : ℝ) * X + C (5 / 16 : ℝ) * X ^ 2 + C (1 / 16 : ℝ) * X ^ 3 +
       C (1 / 64 : ℝ) * X ^ 4) ^ 2 := by rw [← hsq]; ring
  rw [h4] at h
  set p := C (1 : ℝ) + C (1 / 2 : ℝ) * X + C (5 / 16 : ℝ) * X ^ 2 + C (1 / 16 : ℝ) * X ^ 3 +
      C (1 / 64 : ℝ) * X ^ 4
  have hp0 : p.coeff 0 = 1 := by simp [p, Polynomial.coeff_one]
  have hp1 : p.coeff 1 = 1 / 2 := by simp [p, Polynomial.coeff_one]
  have hp2 : p.coeff 2 = 5 / 16 := by simp [p, Polynomial.coeff_one]
  have hp3 : p.coeff 3 = 1 / 16 := by simp [p, Polynomial.coeff_one]
  have hsum : ∑ k ∈ Finset.range 4, (p ^ 2).coeff k = 53 / 16 := by
    simp only [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hp0, hp1, hp2, hp3]
    norm_num
  rw [hsum] at h
  norm_num at h
  linarith

/-! ## Section 3: Exact unconditional upper bound `b (n - 1) ≤ (n/(n-1))^(n-1) - n/(n-1) ≤ e - 1` -/

lemma coeff_truncPoly_scale (f : ℕ → ℝ) (m : ℕ) (r : ℝ) :
    ∀ e k : ℕ,
      ((truncPoly (fun j => f j * r ^ j) m) ^ e).coeff k =
        ((truncPoly f m) ^ e).coeff k * r ^ k := by
  intro e
  induction e with
  | zero =>
    intro k
    rw [pow_zero, pow_zero, Polynomial.coeff_one]
    split_ifs with h
    · subst h; simp
    · simp
  | succ e ih =>
    intro k
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    have hsum : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [ih x.1, coeff_truncPoly, coeff_truncPoly]
    split_ifs
    · rw [← hsum, pow_add]; ring
    · ring

lemma upper_bound_exact {a : ℕ → ℝ} (ha : IsA375457 a) {n : ℕ} (hn : 3 ≤ n)
    (hnn : ∀ j < n - 1, 0 ≤ a j) :
    bSeq a (n - 1) ≤ ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (n - 1) - (n : ℝ) / ((n - 1 : ℕ) : ℝ) := by
  let Q : Polynomial ℝ := truncPoly (fun j => if j = 0 then 0 else a j) (n - 1)
  have hQ0 : Q.coeff 0 = 0 := by rw [coeff_truncPoly, if_pos (by omega)]; simp
  have hQnn : PolyNonneg Q := polyNonneg_truncPoly fun j hj => by
    split_ifs
    · exact le_rfl
    · exact hnn j hj
  have h1Q : truncPoly a (n - 1) = 1 + Q := by
    ext k
    rw [coeff_truncPoly, coeff_add, Polynomial.coeff_one, coeff_truncPoly]
    by_cases hk0 : k = 0
    · subst hk0; simp [show 0 < n - 1 by omega, a_zero_eq_one ha]
    · simp [hk0]
  have hPprev_scale : ∀ k, ((Pprev a n) ^ n).coeff k =
      ((1 + Q) ^ n).coeff k * ((n : ℝ)⁻¹) ^ k := by
    intro k
    have hpeq : Pprev a n = truncPoly (fun j => a j * ((n : ℝ)⁻¹) ^ j) (n - 1) := by
      unfold Pprev truncPoly
      apply Finset.sum_congr rfl
      intro j _; dsimp only; rw [div_eq_mul_inv, inv_pow]
    rw [hpeq, coeff_truncPoly_scale, h1Q]
  have hPfull_scale : ∀ k, ((Pfull a (n - 1)) ^ (n - 1)).coeff k =
      ((1 + Q) ^ (n - 1)).coeff k * (((n - 1 : ℕ) : ℝ)⁻¹) ^ k := by
    intro k
    have hpeq : Pfull a (n - 1) = truncPoly (fun j => a j * (((n - 1 : ℕ) : ℝ)⁻¹) ^ j) (n - 1) := by
      unfold Pfull truncPoly
      apply Finset.sum_congr rfl
      intro j _; dsimp only; rw [div_eq_mul_inv, inv_pow]
    rw [hpeq, coeff_truncPoly_scale, h1Q]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio_le : ((n - 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn_pos]; exact_mod_cast Nat.sub_le n 1
  have hratio_nn : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) / (n : ℝ) := div_nonneg hn1_pos.le hn_pos.le
  -- Termwise lower bound for 0 ≤ k < n - 1
  have hterm : ∀ k ∈ Finset.range (n - 1),
      (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (n - 2) *
        ((1 / ((n - 1 : ℕ) : ℝ)) * ((Pfull a (n - 1)) ^ (n - 1)).coeff k) ≤
      (1 / (n : ℝ)) * ((Pprev a n) ^ n).coeff k := by
    intro k hk
    have hkn : k ≤ n - 2 := by have := Finset.mem_range.mp hk; omega
    rw [hPprev_scale k, hPfull_scale k]
    by_cases hk0 : k = 0
    · subst hk0
      have hc0 : ∀ m : ℕ, ((1 + Q) ^ m).coeff 0 = 1 := fun m => by
        rw [coeff_zero_eq_eval_zero, eval_pow, eval_add, eval_one,
            ← coeff_zero_eq_eval_zero, hQ0, add_zero, one_pow]
      rw [hc0 n, hc0 (n - 1), pow_zero, mul_one, mul_one]
      have hpow_le : (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (n - 3) ≤ 1 :=
        pow_le_one₀ hratio_nn hratio_le
      have hexp : n - 2 = (n - 3) + 1 := by omega
      rw [hexp, pow_succ]
      have hcalc : (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (n - 3) * (((n - 1 : ℕ) : ℝ) / (n : ℝ)) *
          (1 / ((n - 1 : ℕ) : ℝ)) = (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (n - 3) * (1 / (n : ℝ)) := by
        field_simp [hn_pos.ne', hn1_pos.ne']
      rw [hcalc]
      nlinarith [div_nonneg zero_le_one hn_pos.le]
    · -- k ≥ 1: compare binomial coefficients in (1 + Q)^n vs (1 + Q)^(n - 1)
      have hpow_k : (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (n - 2) ≤
          (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ k :=
        pow_le_pow_of_le_one hratio_nn hratio_le hkn
      have hcoeff_cmp : (1 / ((n - 1 : ℕ) : ℝ)) * ((1 + Q) ^ (n - 1)).coeff k ≤
          (1 / (n : ℝ)) * ((1 + Q) ^ n).coeff k := by
        rw [add_comm (1 : Polynomial ℝ) Q, add_pow, add_pow, finsetSum_coeff, finsetSum_coeff,
            Finset.mul_sum, Finset.mul_sum]
        have hsum_eq : ∀ m : ℕ, k ≤ m →
            ∑ t ∈ Finset.range (m + 1),
              (1 / (m : ℝ)) * (Q ^ t * (1 : Polynomial ℝ) ^ (m - t) * (m.choose t : Polynomial ℝ)).coeff k =
            ∑ t ∈ Finset.Icc 1 k,
              ((m.choose t : ℝ) / (m : ℝ)) * (Q ^ t).coeff k := by
          intro m hm
          have hsub : Finset.Icc 1 k ⊆ Finset.range (m + 1) := by
            intro t ht; simp only [Finset.mem_Icc, Finset.mem_range] at ht ⊢; omega
          rw [← Finset.sum_subset hsub]
          · apply Finset.sum_congr rfl
            intro t _
            rw [one_pow, mul_one, show (m.choose t : Polynomial ℝ) = C (m.choose t : ℝ) from
                (map_natCast C _).symm, mul_comm (Q ^ t), coeff_C_mul]
            ring
          · intro t ht hnot
            simp only [Finset.mem_range, Finset.mem_Icc, not_and_or, not_le] at ht hnot
            rcases hnot with ht0 | htk
            · have ht0' : t = 0 := by omega
              subst ht0'
              simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
                Polynomial.coeff_one, if_neg hk0, mul_zero]
            · have hz : (Q ^ t).coeff k = 0 :=
                coeff_pow_eq_zero_of_lt (d := 1) (fun j hj => by
                  have : j = 0 := by omega
                  subst this; exact hQ0) t k (by omega)
              rw [one_pow, mul_one, show (m.choose t : Polynomial ℝ) = C (m.choose t : ℝ) from
                  (map_natCast C _).symm, mul_comm (Q ^ t), coeff_C_mul, hz, mul_zero, mul_zero]
        rw [hsum_eq (n - 1) (by omega), hsum_eq n (by omega)]
        apply Finset.sum_le_sum
        intro t ht
        have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
        have hQtnn : 0 ≤ (Q ^ t).coeff k := polyNonneg_pow hQnn t k
        apply mul_le_mul_of_nonneg_right _ hQtnn
        -- (n-1).choose t / (n-1) ≤ n.choose t / n  <=>  (n-2).choose (t-1) ≤ (n-1).choose (t-1)
        have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
        have hch1 : ((n - 1).choose t : ℝ) / ((n - 1 : ℕ) : ℝ) =
            ((n - 2).choose (t - 1) : ℝ) / (t : ℝ) := by
          have hid : t * (n - 1).choose t = (n - 1) * (n - 2).choose (t - 1) := by
            have h := Nat.add_one_mul_choose_eq (n - 2) (t - 1)
            rw [show n - 2 + 1 = n - 1 by omega, show t - 1 + 1 = t by omega] at h
            rw [mul_comm t]; exact h.symm
          have hidR : (t : ℝ) * ((n - 1).choose t : ℝ) =
              ((n - 1 : ℕ) : ℝ) * ((n - 2).choose (t - 1) : ℝ) := by exact_mod_cast hid
          field_simp [hn1_pos.ne', ht_pos.ne']
          linarith
        have hch2 : (n.choose t : ℝ) / (n : ℝ) = ((n - 1).choose (t - 1) : ℝ) / (t : ℝ) := by
          have hid : t * n.choose t = n * (n - 1).choose (t - 1) := by
            have h := Nat.add_one_mul_choose_eq (n - 1) (t - 1)
            rw [show n - 1 + 1 = n by omega, show t - 1 + 1 = t by omega] at h
            rw [mul_comm t]; exact h.symm
          have hidR : (t : ℝ) * (n.choose t : ℝ) =
              (n : ℝ) * ((n - 1).choose (t - 1) : ℝ) := by exact_mod_cast hid
          field_simp [hn_pos.ne', ht_pos.ne']
          linarith
        rw [hch1, hch2]
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose (t - 1) (by omega)))
          ht_pos.le
      have hnn1 : 0 ≤ (1 / ((n - 1 : ℕ) : ℝ)) * ((1 + Q) ^ (n - 1)).coeff k :=
        mul_nonneg (div_nonneg zero_le_one hn1_pos.le)
          (polyNonneg_pow (polyNonneg_add polyNonneg_one hQnn) (n - 1) k)
      calc (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (n - 2) *
              ((1 / ((n - 1 : ℕ) : ℝ)) * (((1 + Q) ^ (n - 1)).coeff k * (((n - 1 : ℕ) : ℝ)⁻¹) ^ k))
          = (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (n - 2) * (((n - 1 : ℕ) : ℝ)⁻¹) ^ k *
              ((1 / ((n - 1 : ℕ) : ℝ)) * ((1 + Q) ^ (n - 1)).coeff k) := by ring
        _ ≤ (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ k * (((n - 1 : ℕ) : ℝ)⁻¹) ^ k *
              ((1 / ((n - 1 : ℕ) : ℝ)) * ((1 + Q) ^ (n - 1)).coeff k) := by
            apply mul_le_mul_of_nonneg_right _ hnn1
            exact mul_le_mul_of_nonneg_right hpow_k (pow_nonneg (inv_nonneg.mpr hn1_pos.le) k)
        _ = ((n : ℝ)⁻¹) ^ k * ((1 / ((n - 1 : ℕ) : ℝ)) * ((1 + Q) ^ (n - 1)).coeff k) := by
            rw [← mul_pow]; congr 2; field_simp [hn_pos.ne', hn1_pos.ne']
        _ ≤ ((n : ℝ)⁻¹) ^ k * ((1 / (n : ℝ)) * ((1 + Q) ^ n).coeff k) :=
            mul_le_mul_of_nonneg_left hcoeff_cmp (pow_nonneg (inv_nonneg.mpr hn_pos.le) k)
        _ = 1 / (n : ℝ) * (((1 + Q) ^ n).coeff k * ((n : ℝ)⁻¹) ^ k) := by ring
  -- Sum over k ∈ range (n - 1)
  have hsum_le : (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (n - 2) ≤
      (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, ((Pprev a n) ^ n).coeff k := by
    have h1 := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    rw [isA375457_poly ha (by omega : 1 ≤ n - 1)] at h1
    have hsimp : (1 / ((n - 1 : ℕ) : ℝ)) * ((n - 1 : ℕ) : ℝ) = 1 := by
      field_simp [hn1_pos.ne']
    rw [hsimp, mul_one] at h1
    have hlast_nn : 0 ≤ ((Pprev a n) ^ n).coeff (n - 1) :=
      polyNonneg_pow (polyNonneg_truncPoly fun j hj =>
        div_nonneg (hnn j hj) (pow_nonneg hn_pos.le j)) n (n - 1)
    have hsplit : ∑ k ∈ Finset.range n, ((Pprev a n) ^ n).coeff k =
        (∑ k ∈ Finset.range (n - 1), ((Pprev a n) ^ n).coeff k) +
        ((Pprev a n) ^ n).coeff (n - 1) := by
      have hn' : n = (n - 1) + 1 := by omega
      conv_lhs => rw [show Finset.range n = Finset.range ((n - 1) + 1) by rw [← hn']]
      rw [Finset.sum_range_succ]
    rw [hsplit]
    nlinarith [div_nonneg zero_le_one hn_pos.le]
  have hrec := recurrence_eq ha (by omega : 2 ≤ n)
  have ha_le : a (n - 1) / (n : ℝ) ^ (n - 1) ≤ 1 - (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (n - 2) := by
    linarith
  have hfac_pos : (0 : ℝ) < ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (n - 1) :=
    pow_pos (div_pos hn_pos hn1_pos) (n - 1)
  have hb_eq : bSeq a (n - 1) =
      (a (n - 1) / (n : ℝ) ^ (n - 1)) * ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (n - 1) := by
    unfold bSeq; rw [div_pow]; field_simp [hn_pos.ne', hn1_pos.ne']
  rw [hb_eq]
  have hmul_le := mul_le_mul_of_nonneg_right ha_le hfac_pos.le
  refine le_trans hmul_le (le_of_eq ?_)
  rw [sub_mul, one_mul]
  congr 1
  have hpow_split : ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (n - 1) =
      ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (n - 2) * ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
    rw [← pow_succ, show (n - 2) + 1 = n - 1 by omega]
  rw [hpow_split, ← mul_assoc, ← mul_pow]
  have h1 : (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) = 1 := by
    field_simp [hn_pos.ne', hn1_pos.ne']
  rw [h1, one_pow, one_mul]

lemma upper_bound_exp_sub_one {a : ℕ → ℝ} (ha : IsA375457 a) {n : ℕ} (hn : 3 ≤ n)
    (hnn : ∀ j < n - 1, 0 ≤ a j) :
    bSeq a (n - 1) ≤ Real.exp 1 - 1 := by
  have h1 := upper_bound_exact ha hn hnn
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrew : (n : ℝ) / ((n - 1 : ℕ) : ℝ) = 1 + 1 / ((n - 1 : ℕ) : ℝ) := by
    have : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show n = (n - 1) + 1 by omega)
    rw [this]; field_simp [hn1_pos.ne']
  have hexp : (1 + 1 / ((n - 1 : ℕ) : ℝ)) ^ (n - 1) ≤ Real.exp 1 := by
    have hstep : 1 + 1 / ((n - 1 : ℕ) : ℝ) ≤ Real.exp (1 / ((n - 1 : ℕ) : ℝ)) := by
      linarith [Real.add_one_le_exp (1 / ((n - 1 : ℕ) : ℝ))]
    calc (1 + 1 / ((n - 1 : ℕ) : ℝ)) ^ (n - 1)
        ≤ (Real.exp (1 / ((n - 1 : ℕ) : ℝ))) ^ (n - 1) :=
          pow_le_pow_left₀ (by positivity) hstep (n - 1)
      _ = Real.exp (((n - 1 : ℕ) : ℝ) * (1 / ((n - 1 : ℕ) : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp 1 := by congr 1; field_simp [hn1_pos.ne']
  have hge1 : 1 ≤ (n : ℝ) / ((n - 1 : ℕ) : ℝ) := by
    rw [hrew]; linarith [div_nonneg zero_le_one hn1_pos.le]
  rw [hrew] at h1
  linarith [hrew ▸ hge1]

/-! ## Section 4: Exact split at `H = n / 2` -/

noncomputable def Psmall (a : ℕ → ℝ) (n : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.Icc 2 (n / 2), C (a j / (n : ℝ) ^ j) * X ^ j

noncomputable def Qpoly (a : ℕ → ℝ) (n : ℕ) : Polynomial ℝ :=
  1 + C (1 / (n : ℝ)) * X + Psmall a n

noncomputable def Bpoly (n : ℕ) : Polynomial ℝ :=
  1 + C (1 / (n : ℝ)) * X

lemma Psmall_coeff_lt_two (a : ℕ → ℝ) (n k : ℕ) (hk : k < 2) :
    (Psmall a n).coeff k = 0 := by
  simp only [Psmall, finset_sum_coeff, coeff_C_mul_X_pow]
  apply Finset.sum_eq_zero
  intro j hj
  have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [if_neg (by omega)]

lemma Qpoly_pow_coeff_eq_Bpoly_pow_of_lt_two (a : ℕ → ℝ) (n e k : ℕ) (hk : k < 2) :
    ((Qpoly a n) ^ e).coeff k = ((Bpoly n) ^ e).coeff k := by
  have hq : Qpoly a n = Psmall a n + Bpoly n := add_comm (Bpoly n) (Psmall a n)
  rw [hq, add_pow, finsetSum_coeff]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro t _ ht0
    have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
    rw [mul_comm ((Psmall a n) ^ t), mul_assoc, mul_comm ((Psmall a n) ^ t), ← mul_assoc]
    apply coeff_mul_eq_zero_of_right_lt (d := t * 2)
    · intro j hj
      exact coeff_pow_eq_zero_of_lt (d := 2) (Psmall_coeff_lt_two a n) t j hj
    · omega
  · intro h; exact (h (Finset.mem_range.mpr (Nat.succ_pos e))).elim

lemma Bpoly_pow_coeff (n e s : ℕ) :
    ((Bpoly n) ^ e).coeff s = (e.choose s : ℝ) / (n : ℝ) ^ s := by
  rw [Bpoly, add_comm, add_pow, finsetSum_coeff]
  by_cases hse : s ≤ e
  · rw [Finset.sum_eq_single s]
    · rw [one_pow, mul_one, mul_pow, ← map_pow,
          show (e.choose s : Polynomial ℝ) = C (e.choose s : ℝ) from (map_natCast C _).symm,
          mul_comm _ (C (e.choose s : ℝ)), ← mul_assoc, ← map_mul, coeff_C_mul_X_pow, if_pos rfl]
      rw [one_div, inv_pow, div_eq_mul_inv, mul_comm]
    · intro t _ hts
      rw [one_pow, mul_one, mul_pow, ← map_pow,
          show (e.choose t : Polynomial ℝ) = C (e.choose t : ℝ) from (map_natCast C _).symm,
          mul_comm _ (C (e.choose t : ℝ)), ← mul_assoc, ← map_mul, coeff_C_mul_X_pow,
          if_neg (Ne.symm hts)]
    · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_div]
    apply Finset.sum_eq_zero
    intro t ht
    have hte : t ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [one_pow, mul_one, mul_pow, ← map_pow,
        show (e.choose t : Polynomial ℝ) = C (e.choose t : ℝ) from (map_natCast C _).symm,
        mul_comm _ (C (e.choose t : ℝ)), ← mul_assoc, ← map_mul, coeff_C_mul_X_pow,
        if_neg (by omega)]

/-- Exact polynomial split at `H = n / 2` for `Pprev` (degrees `< n - 1`). -/
lemma split_Pprev_identity {a : ℕ → ℝ} (ha : IsA375457 a) {n : ℕ} (hn : 4 ≤ n) :
    (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, ((Pprev a n) ^ n).coeff k =
      (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, ((Qpoly a n) ^ n).coeff k +
      ∑ j ∈ Finset.Icc (n / 2 + 1) (n - 2),
        (a j / (n : ℝ) ^ j) * ∑ s ∈ Finset.range (n - j), ((Qpoly a n) ^ (n - 1)).coeff s := by
  let Pbig : Polynomial ℝ := ∑ j ∈ Finset.Icc (n / 2 + 1) (n - 2), C (a j / (n : ℝ) ^ j) * X ^ j
  have hPprev_eq : Pprev a n = Qpoly a n + Pbig := by
    ext k
    rw [Pprev, coeff_truncPoly, coeff_add, Qpoly, coeff_add, coeff_add,
        Polynomial.coeff_one, coeff_C_mul, coeff_X]
    simp only [Psmall, Pbig, finset_sum_coeff, coeff_C_mul_X_pow]
    by_cases hk0 : k = 0
    · subst hk0
      have h1 : ∑ j ∈ Finset.Icc 2 (n / 2), (if (0 : ℕ) = j then a j / (n : ℝ) ^ j else 0) = 0 :=
        Finset.sum_eq_zero fun j hj => if_neg (by have := (Finset.mem_Icc.mp hj).1; omega)
      have h2 : ∑ j ∈ Finset.Icc (n / 2 + 1) (n - 2), (if (0 : ℕ) = j then a j / (n : ℝ) ^ j else 0) = 0 :=
        Finset.sum_eq_zero fun j hj => if_neg (by have := (Finset.mem_Icc.mp hj).1; omega)
      rw [if_pos (by omega), h1, h2, a_zero_eq_one ha]; simp
    · by_cases hk1 : k = 1
      · subst hk1
        have h1 : ∑ j ∈ Finset.Icc 2 (n / 2), (if (1 : ℕ) = j then a j / (n : ℝ) ^ j else 0) = 0 :=
          Finset.sum_eq_zero fun j hj => if_neg (by have := (Finset.mem_Icc.mp hj).1; omega)
        have h2 : ∑ j ∈ Finset.Icc (n / 2 + 1) (n - 2), (if (1 : ℕ) = j then a j / (n : ℝ) ^ j else 0) = 0 :=
          Finset.sum_eq_zero fun j hj => if_neg (by have := (Finset.mem_Icc.mp hj).1; omega)
        rw [if_pos (by omega), h1, h2, a_one_eq_one ha]; simp
      · by_cases hk2 : k ≤ n / 2
        · have h1 : ∑ j ∈ Finset.Icc 2 (n / 2), (if k = j then a j / (n : ℝ) ^ j else 0) = a k / (n : ℝ) ^ k := by
            rw [Finset.sum_eq_single k]
            · simp
            · intro j _ hjk; exact if_neg (Ne.symm hjk)
            · intro h; exact (h (Finset.mem_Icc.mpr ⟨by omega, hk2⟩)).elim
          have h2 : ∑ j ∈ Finset.Icc (n / 2 + 1) (n - 2), (if k = j then a j / (n : ℝ) ^ j else 0) = 0 :=
            Finset.sum_eq_zero fun j hj => if_neg (by have := (Finset.mem_Icc.mp hj).1; omega)
          rw [if_pos (by omega), if_neg hk0, if_neg (Ne.symm hk1), h1, h2]; ring
        · by_cases hk3 : k < n - 1
          · have h1 : ∑ j ∈ Finset.Icc 2 (n / 2), (if k = j then a j / (n : ℝ) ^ j else 0) = 0 :=
              Finset.sum_eq_zero fun j hj => if_neg (by have := (Finset.mem_Icc.mp hj).2; omega)
            have h2 : ∑ j ∈ Finset.Icc (n / 2 + 1) (n - 2), (if k = j then a j / (n : ℝ) ^ j else 0) = a k / (n : ℝ) ^ k := by
              rw [Finset.sum_eq_single k]
              · simp
              · intro j _ hjk; exact if_neg (Ne.symm hjk)
              · intro h; exact (h (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).elim
            rw [if_pos hk3, if_neg hk0, if_neg (Ne.symm hk1), h1, h2]; ring
          · have h1 : ∑ j ∈ Finset.Icc 2 (n / 2), (if k = j then a j / (n : ℝ) ^ j else 0) = 0 :=
              Finset.sum_eq_zero fun j hj => if_neg (by have := (Finset.mem_Icc.mp hj).2; omega)
            have h2 : ∑ j ∈ Finset.Icc (n / 2 + 1) (n - 2), (if k = j then a j / (n : ℝ) ^ j else 0) = 0 :=
              Finset.sum_eq_zero fun j hj => if_neg (by have := (Finset.mem_Icc.mp hj).2; omega)
            rw [if_neg hk3, if_neg hk0, if_neg (Ne.symm hk1), h1, h2]; ring
  have hPbig_low : ∀ k < n / 2 + 1, Pbig.coeff k = 0 := by
    intro k hk
    simp only [Pbig, finsetSum_coeff, coeff_C_mul_X_pow]
    exact Finset.sum_eq_zero fun j hj => if_neg (by have := (Finset.mem_Icc.mp hj).1; omega)
  -- For k < n, ((Q + Pbig)^n).coeff k = (Q^n).coeff k + n * (Q^(n-1) * Pbig).coeff k
  have hcoeff : ∀ k < n, ((Pprev a n) ^ n).coeff k =
      ((Qpoly a n) ^ n).coeff k + (n : ℝ) * (((Qpoly a n) ^ (n - 1) * Pbig).coeff k) := by
    intro k hk
    rw [hPprev_eq, add_comm, add_pow, finsetSum_coeff]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 0 < n + 1))]
    have h0 : (Pbig ^ 0 * (Qpoly a n) ^ (n - 0) * (n.choose 0 : Polynomial ℝ)).coeff k =
        ((Qpoly a n) ^ n).coeff k := by simp
    rw [h0]
    congr 1
    have h1mem : (1 : ℕ) ∈ (Finset.range (n + 1)).erase 0 := by
      simp only [Finset.mem_erase, Finset.mem_range]; omega
    rw [← Finset.add_sum_erase _ _ h1mem]
    have h1 : (Pbig ^ 1 * (Qpoly a n) ^ (n - 1) * (n.choose 1 : Polynomial ℝ)).coeff k =
        (n : ℝ) * ((Qpoly a n) ^ (n - 1) * Pbig).coeff k := by
      rw [pow_one, Nat.choose_one_right, mul_comm Pbig, show (n : Polynomial ℝ) = C (n : ℝ) from
          (map_natCast C n).symm, mul_comm, coeff_C_mul]
    rw [h1]
    have hrest : ∑ t ∈ ((Finset.range (n + 1)).erase 0).erase 1,
        (Pbig ^ t * (Qpoly a n) ^ (n - t) * (n.choose t : Polynomial ℝ)).coeff k = 0 := by
      apply Finset.sum_eq_zero
      intro t ht
      simp only [Finset.mem_erase, Finset.mem_range] at ht
      have ht2 : 2 ≤ t := by omega
      rw [mul_comm (Pbig ^ t), mul_assoc, mul_comm (Pbig ^ t), ← mul_assoc]
      apply coeff_mul_eq_zero_of_right_lt (d := t * (n / 2 + 1))
      · intro j hj; exact coeff_pow_eq_zero_of_lt hPbig_low t j hj
      · have : 2 * (n / 2 + 1) ≤ t * (n / 2 + 1) := Nat.mul_le_mul_right _ ht2
        omega
    rw [hrest, add_zero]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, ((Pprev a n) ^ n).coeff k
      = (1 / (n : ℝ)) * ∑ k ∈ Finset.range n,
          (((Qpoly a n) ^ n).coeff k + (n : ℝ) * (((Qpoly a n) ^ (n - 1) * Pbig).coeff k)) := by
        congr 1; apply Finset.sum_congr rfl
        intro k hk; exact hcoeff k (Finset.mem_range.mp hk)
    _ = (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, ((Qpoly a n) ^ n).coeff k +
        ∑ k ∈ Finset.range n, (((Qpoly a n) ^ (n - 1) * Pbig).coeff k) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
        congr 1; field_simp [hn0]
    _ = (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, ((Qpoly a n) ^ n).coeff k +
        ∑ j ∈ Finset.Icc (n / 2 + 1) (n - 2),
          (a j / (n : ℝ) ^ j) * ∑ s ∈ Finset.range (n - j), ((Qpoly a n) ^ (n - 1)).coeff s := by
        congr 1
        simp only [Pbig, Finset.mul_sum, finset_sum_coeff]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j hj
        have hjn : j ≤ n - 2 := (Finset.mem_Icc.mp hj).2
        have hrew : ∀ k, ((Qpoly a n) ^ (n - 1) * (C (a j / (n : ℝ) ^ j) * X ^ j)).coeff k =
            (a j / (n : ℝ) ^ j) * (if j ≤ k then ((Qpoly a n) ^ (n - 1)).coeff (k - j) else 0) := by
          intro k
          rw [mul_left_comm, coeff_C_mul, coeff_mul_X_pow']
        simp_rw [hrew, ← Finset.mul_sum]
        congr 1
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun k _ => k - j) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ h
          simp only [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂; omega
        · intro s hs
          refine ⟨s + j, ?_, by omega⟩
          simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢; omega
        · intro k _; rfl

/-- Exact polynomial split at `H = n / 2` for `IsA375457` (including `j = n - 1`). -/
lemma split_full_identity {a : ℕ → ℝ} (ha : IsA375457 a) {n : ℕ} (hn : 4 ≤ n) :
    (1 : ℝ) = (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, ((Qpoly a n) ^ n).coeff k +
      ∑ j ∈ Finset.Icc (n / 2 + 1) (n - 1),
        bSeq a j * ((j : ℝ) / (n : ℝ)) ^ j *
          ∑ s ∈ Finset.range (n - j), ((Qpoly a n) ^ (n - 1)).coeff s := by
  have hrec := recurrence_eq ha (by omega : 2 ≤ n)
  have hsp := split_Pprev_identity ha hn
  have hQ0 : ((Qpoly a n) ^ (n - 1)).coeff 0 = 1 := by
    rw [Qpoly_pow_coeff_eq_Bpoly_pow_of_lt_two a n (n - 1) 0 (by omega),
        Bpoly_pow_coeff, Nat.choose_zero_right, pow_zero, Nat.cast_one, div_one]
  have hlast : a (n - 1) / (n : ℝ) ^ (n - 1) =
      bSeq a (n - 1) * (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (n - 1) *
        ∑ s ∈ Finset.range (n - (n - 1)), ((Qpoly a n) ^ (n - 1)).coeff s := by
    rw [show n - (n - 1) = 1 by omega, Finset.sum_range_one, hQ0, mul_one]
    unfold bSeq
    have hne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [div_pow]; field_simp [hne]
  have hIcc : Finset.Icc (n / 2 + 1) (n - 1) =
      insert (n - 1) (Finset.Icc (n / 2 + 1) (n - 2)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  have hsum_eq : ∑ j ∈ Finset.Icc (n / 2 + 1) (n - 2),
        bSeq a j * ((j : ℝ) / (n : ℝ)) ^ j *
          ∑ s ∈ Finset.range (n - j), ((Qpoly a n) ^ (n - 1)).coeff s =
      ∑ j ∈ Finset.Icc (n / 2 + 1) (n - 2),
        (a j / (n : ℝ) ^ j) * ∑ s ∈ Finset.range (n - j), ((Qpoly a n) ^ (n - 1)).coeff s := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj_pos : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hj).1; omega)
    congr 1; unfold bSeq; rw [div_pow]; field_simp [hj_pos]
  rw [hsum_eq, ← hlast]
  linarith

/-! ## Section 5: Finite base case `j < 65` via verified `Nat` interval arithmetic -/

def scaleS : ℕ := 2 ^ 30

lemma scaleS_pos : (0 : ℝ) < (scaleS : ℝ) := by unfold scaleS; positivity

def addScaled (c : ℕ) (xs ys : List ℕ) : List ℕ :=
  if c == 0 then ys
  else go xs ys
where
  go : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | _, [] => []
  | x :: xs, y :: ys => (y + c * x) :: go xs ys

def polyMulRaw : List ℕ → List ℕ → List ℕ → List ℕ
  | [], _, acc => acc
  | _, _, [] => []
  | a :: as, bs, c :: acc =>
    match addScaled a bs (c :: acc) with
    | [] => []
    | h :: t => h :: polyMulRaw as bs t

def mulLo (L : ℕ) (u v : List ℕ) : List ℕ :=
  (polyMulRaw u v (List.replicate L 0)).map (· / scaleS)

def mulHi (L : ℕ) (u v : List ℕ) : List ℕ :=
  (polyMulRaw u v (List.replicate L 0)).map (fun x => (x + scaleS - 1) / scaleS)

def powLoFuel (L : ℕ) : ℕ → ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, _, acc => acc
  | f + 1, e, base, acc =>
    if e == 0 then acc
    else if e == 1 then mulLo L acc base
    else
      let acc' := if e % 2 == 1 then mulLo L acc base else acc
      powLoFuel L f (e / 2) (mulLo L base base) acc'

def powHiFuel (L : ℕ) : ℕ → ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, _, acc => acc
  | f + 1, e, base, acc =>
    if e == 0 then acc
    else if e == 1 then mulHi L acc base
    else
      let acc' := if e % 2 == 1 then mulHi L acc base else acc
      powHiFuel L f (e / 2) (mulHi L base base) acc'

def powLo (L e : ℕ) (u : List ℕ) : List ℕ :=
  powLoFuel L 6 e u (scaleS :: List.replicate (L - 1) 0)

def powHi (L e : ℕ) (u : List ℕ) : List ℕ :=
  powHiFuel L 6 e u (scaleS :: List.replicate (L - 1) 0)

def stepBounds (N : ℕ) (lo hi : List ℕ) : Option (ℕ × ℕ) :=
  let pLo := scaleS :: (lo.tail.zipIdx 1).map (fun (v, j) => (v * j ^ j) / N ^ j) ++ [0]
  let pHi := scaleS :: (hi.tail.zipIdx 1).map (fun (v, j) => (v * j ^ j + N ^ j - 1) / N ^ j) ++ [0]
  let sLo := (powLo N N pLo).foldl (· + ·) 0
  let sHi := (powHi N N pHi).foldl (· + ·) 0
  if sHi ≤ N * scaleS && sLo ≤ N * scaleS then
    let den := (N - 1) ^ (N - 1)
    let newLo := ((N * scaleS - sHi) * N ^ (N - 2)) / den
    let newHi := ((N * scaleS - sLo) * N ^ (N - 2) + den - 1) / den
    some (newLo, newHi)
  else none

def runSteps : ℕ → List ℕ → List ℕ → Option (List ℕ × List ℕ)
  | 0, lo, hi => some (lo, hi)
  | k + 1, lo, hi =>
    let N := lo.length + 1
    match stepBounds N lo hi with
    | none => none
    | some (nl, nh) => runSteps k (lo ++ [nl]) (hi ++ [nh])

def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

def powHiNatFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | f + 1, e, base, acc =>
    if e == 0 then acc
    else if e == 1 then ceilDiv (acc * base) scaleS
    else
      let acc' := if e % 2 == 1 then ceilDiv (acc * base) scaleS else acc
      powHiNatFuel f (e / 2) (ceilDiv (base * base) scaleS) acc'

def powLoNatFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | f + 1, e, base, acc =>
    if e == 0 then acc
    else if e == 1 then (acc * base) / scaleS
    else
      let acc' := if e % 2 == 1 then (acc * base) / scaleS else acc
      powLoNatFuel f (e / 2) ((base * base) / scaleS) acc'

def powHiNat (x e : ℕ) : ℕ := powHiNatFuel 8 e x scaleS
def powLoNat (x e : ℕ) : ℕ := powLoNatFuel 8 e x scaleS

def hiTableAt (hi : List ℕ) (j : ℕ) : ℕ :=
  if j < hi.length then hi.getD j 0
  else ceilDiv (scaleS * ((j + 1) ^ j - (j + 1) * j ^ (j - 1))) (j ^ j)

def checkZeroPolyStep (hi : List ℕ) (N : ℕ) : Bool :=
  let H := N / 2
  let Ssm := ((List.range (H - 1)).map (fun i =>
    let j := i + 2
    ceilDiv (hiTableAt hi j * j ^ j) (N ^ j))).foldl (· + ·) 0
  let onePlusHi := scaleS + ceilDiv scaleS N
  let onePlusLo := scaleS + scaleS / N
  let q1Hi := onePlusHi + Ssm
  let t1Hi := ceilDiv (powHiNat q1Hi N) N
  let pQ := powHiNat q1Hi (N - 1)
  let pB := powLoNat onePlusLo (N - 1)
  let diffHi := pQ - pB
  let bigSum := ((List.range (N - 2 - H)).map (fun i =>
    let j := H + 1 + i
    let r := N - 1 - j
    let facHi := ceilDiv (hiTableAt hi j * j ^ j) (N ^ j)
    let psHi := ((List.range (r + 1)).map (fun s =>
      ceilDiv ((N - 1).choose s * scaleS) (N ^ s))).foldl (· + ·) 0
    let psTot := if 2 ≤ r then psHi + diffHi else psHi
    ceilDiv (facHi * psTot) scaleS)).foldl (· + ·) 0
  t1Hi + bigSum ≤ scaleS

def checkFullBase : Bool :=
  match runSteps 26 [scaleS] [scaleS] with
  | none => false
  | some (_, hi) =>
    (List.range 38).all (fun i => checkZeroPolyStep hi (28 + i))

set_option maxRecDepth 200000 in
theorem checkFullBase_eq_true : checkFullBase = true := by decide

-- Soundness of Nat arithmetic helpers

lemma nat_div_cast_le (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  by_cases hb : b = 0
  · subst hb; simp
  · rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb))]
    exact_mod_cast Nat.div_mul_le_self a b

lemma le_ceilDiv_cast (a b : ℕ) (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ ((ceilDiv a b : ℕ) : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  unfold ceilDiv
  have h : a ≤ ((a + b - 1) / b) * b := by
    have hdiv := Nat.div_add_mod (a + b - 1) b
    have hcomm : ((a + b - 1) / b) * b = b * ((a + b - 1) / b) := mul_comm _ _
    have hmod : (a + b - 1) % b ≤ b - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ hb)
    omega
  exact_mod_cast h

lemma addScaled_go_length (c : ℕ) : ∀ xs ys : List ℕ, (addScaled.go c xs ys).length = ys.length
  | [], ys => rfl
  | _ :: _, [] => rfl
  | _ :: xs, _ :: ys => by simp [addScaled.go, addScaled_go_length c xs ys]

lemma addScaled_length (c : ℕ) (xs ys : List ℕ) : (addScaled c xs ys).length = ys.length := by
  unfold addScaled
  split_ifs
  · rfl
  · exact addScaled_go_length c xs ys

lemma addScaled_go_getD (c : ℕ) : ∀ (xs ys : List ℕ) (k : ℕ),
    (addScaled.go c xs ys).getD k 0 =
      if k < ys.length then ys.getD k 0 + c * xs.getD k 0 else 0
  | [], ys, k => by
    simp only [addScaled.go, List.getD_nil, mul_zero, add_zero]
    by_cases hk : k < ys.length
    · rw [if_pos hk]
    · rw [if_neg hk, List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]
  | _ :: _, [], k => by simp [addScaled.go]
  | x :: xs, y :: ys, 0 => by simp [addScaled.go]
  | x :: xs, y :: ys, k + 1 => by
    simp only [addScaled.go, List.getD_cons_succ, List.length_cons, Nat.add_lt_add_iff_right]
    exact addScaled_go_getD c xs ys k

lemma addScaled_getD (c : ℕ) (xs ys : List ℕ) (k : ℕ) :
    (addScaled c xs ys).getD k 0 =
      if k < ys.length then ys.getD k 0 + c * xs.getD k 0 else 0 := by
  unfold addScaled
  by_cases hc : c = 0
  · subst hc; simp only [beq_self_eq_true, ↓reduceIte, zero_mul, add_zero]
    by_cases hk : k < ys.length
    · rw [if_pos hk]
    · rw [if_neg hk, List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]
  · rw [if_neg (by simp [hc])]
    exact addScaled_go_getD c xs ys k

lemma polyMulRaw_length : ∀ (as bs acc : List ℕ), (polyMulRaw as bs acc).length = acc.length
  | [], _, acc => rfl
  | _ :: _, _, [] => rfl
  | a :: as, bs, c :: acc => by
    unfold polyMulRaw
    have hlen : (addScaled a bs (c :: acc)).length = acc.length + 1 := addScaled_length a bs (c :: acc)
    cases h : addScaled a bs (c :: acc) with
    | nil => rw [h] at hlen; simp at hlen
    | cons hd tl =>
      rw [h] at hlen
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen ⊢
      rw [polyMulRaw_length as bs tl, hlen]

lemma polyMulRaw_getD : ∀ (as bs acc : List ℕ) (k : ℕ),
    (polyMulRaw as bs acc).getD k 0 =
      if k < acc.length then
        acc.getD k 0 + ∑ i ∈ Finset.range (k + 1), as.getD i 0 * bs.getD (k - i) 0
      else 0
  | [], bs, acc, k => by
    simp only [polyMulRaw, List.getD_nil, zero_mul, Finset.sum_const_zero, add_zero]
    by_cases hk : k < acc.length
    · rw [if_pos hk]
    · rw [if_neg hk, List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]
  | _ :: _, _, [], k => by simp [polyMulRaw]
  | a :: as, bs, c :: acc, k => by
    unfold polyMulRaw
    have hlen : (addScaled a bs (c :: acc)).length = acc.length + 1 := addScaled_length a bs (c :: acc)
    cases h : addScaled a bs (c :: acc) with
    | nil => rw [h] at hlen; simp at hlen
    | cons hd tl =>
      have htl_len : tl.length = acc.length := by
        rw [h] at hlen; simpa using hlen
      have hhd : hd = c + a * bs.getD 0 0 := by
        have := addScaled_getD a bs (c :: acc) 0
        rw [h] at this; simpa using this
      have htl : ∀ j, tl.getD j 0 =
          if j < acc.length then acc.getD j 0 + a * bs.getD (j + 1) 0 else 0 := by
        intro j
        have := addScaled_getD a bs (c :: acc) (j + 1)
        rw [h] at this; simpa using this
      cases k with
      | zero =>
        simp [hhd]
      | succ k =>
        simp only [List.getD_cons_succ, List.length_cons, Nat.add_lt_add_iff_right]
        rw [polyMulRaw_getD as bs tl k, htl_len, htl k]
        by_cases hk : k < acc.length
        · rw [if_pos hk, if_pos hk, if_pos hk]
          conv_rhs => rw [Finset.sum_range_succ']
          simp only [Nat.sub_zero, List.getD_cons_zero, List.getD_cons_succ,
            Nat.succ_sub_succ_eq_sub]
          ring
        · rw [if_neg hk, if_neg hk]

lemma list_getD_map_of_lt {α β : Type*} (xs : List α) (f : α → β) (d₁ : α) (d₂ : β)
    {k : ℕ} (hk : k < xs.length) :
    (xs.map f).getD k d₂ = f (xs.getD k d₁) := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.map_cons, List.getD_cons_succ]
      exact ih (by simpa using hk)

def ListLoOf (L : ℕ) (u : List ℕ) (p : Polynomial ℝ) : Prop :=
  u.length = L ∧ ∀ k < L, ((u.getD k 0 : ℕ) : ℝ) / (scaleS : ℝ) ≤ p.coeff k

def ListHiOf (L : ℕ) (u : List ℕ) (p : Polynomial ℝ) : Prop :=
  u.length = L ∧ ∀ k < L, p.coeff k ≤ ((u.getD k 0 : ℕ) : ℝ) / (scaleS : ℝ)

lemma mulLo_sound {L : ℕ} {u v : List ℕ} {p q : Polynomial ℝ}
    (hu : ListLoOf L u p) (hv : ListLoOf L v q) :
    ListLoOf L (mulLo L u v) (p * q) := by
  refine ⟨?_, ?_⟩
  · simp [mulLo, polyMulRaw_length]
  · intro k hk
    have hlen : (polyMulRaw u v (List.replicate L 0)).length = L := by
      rw [polyMulRaw_length, List.length_replicate]
    have hrep : (List.replicate L 0).getD k 0 = 0 := by simp
    rw [mulLo, list_getD_map_of_lt _ _ 0 0 (by omega)]
    rw [polyMulRaw_getD, List.length_replicate, if_pos hk, hrep, zero_add]
    have h1 : (((∑ i ∈ Finset.range (k + 1), u.getD i 0 * v.getD (k - i) 0) / scaleS : ℕ) : ℝ) /
        (scaleS : ℝ) ≤
        ((∑ i ∈ Finset.range (k + 1), u.getD i 0 * v.getD (k - i) 0 : ℕ) : ℝ) /
        ((scaleS : ℝ) * (scaleS : ℝ)) := by
      rw [← div_div]
      exact div_le_div_of_nonneg_right (nat_div_cast_le _ _) scaleS_pos.le
    refine le_trans h1 ?_
    rw [Nat.cast_sum, Finset.sum_div, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_le_sum
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.cast_mul, show ((u.getD i 0 : ℝ) * (v.getD (k - i) 0 : ℝ)) / ((scaleS : ℝ) * (scaleS : ℝ)) =
        ((u.getD i 0 : ℝ) / (scaleS : ℝ)) * ((v.getD (k - i) 0 : ℝ) / (scaleS : ℝ)) by ring]
    have hpu : 0 ≤ p.coeff i := le_trans (by positivity) (hu.2 i (by omega))
    exact mul_le_mul (hu.2 i (by omega)) (hv.2 (k - i) (by omega)) (by positivity) hpu

lemma mulHi_sound {L : ℕ} {u v : List ℕ} {p q : Polynomial ℝ}
    (hp : PolyNonneg p) (hq : PolyNonneg q)
    (hu : ListHiOf L u p) (hv : ListHiOf L v q) :
    ListHiOf L (mulHi L u v) (p * q) := by
  refine ⟨?_, ?_⟩
  · simp [mulHi, polyMulRaw_length]
  · intro k hk
    have hlen : (polyMulRaw u v (List.replicate L 0)).length = L := by
      rw [polyMulRaw_length, List.length_replicate]
    have hrep : (List.replicate L 0).getD k 0 = 0 := by simp
    rw [mulHi, list_getD_map_of_lt _ _ 0 0 (by omega)]
    rw [polyMulRaw_getD, List.length_replicate, if_pos hk, hrep, zero_add]
    have hSpos : 0 < scaleS := by unfold scaleS; positivity
    have hceil : ((∑ i ∈ Finset.range (k + 1), u.getD i 0 * v.getD (k - i) 0 : ℕ) : ℝ) /
        ((scaleS : ℝ) * (scaleS : ℝ)) ≤
        (((∑ i ∈ Finset.range (k + 1), u.getD i 0 * v.getD (k - i) 0 + scaleS - 1) / scaleS : ℕ) : ℝ) /
        (scaleS : ℝ) := by
      rw [← div_div]
      exact div_le_div_of_nonneg_right (le_ceilDiv_cast _ scaleS hSpos) scaleS_pos.le
    refine le_trans ?_ hceil
    rw [Nat.cast_sum, Finset.sum_div, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_le_sum
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.cast_mul, show ((u.getD i 0 : ℝ) * (v.getD (k - i) 0 : ℝ)) / ((scaleS : ℝ) * (scaleS : ℝ)) =
        ((u.getD i 0 : ℝ) / (scaleS : ℝ)) * ((v.getD (k - i) 0 : ℝ) / (scaleS : ℝ)) by ring]
    exact mul_le_mul (hu.2 i (by omega)) (hv.2 (k - i) (by omega)) (hq (k - i)) (by positivity)

lemma powLoFuel_sound (L : ℕ) : ∀ (f e : ℕ) (u acc : List ℕ) (p q : Polynomial ℝ),
    e < 2 ^ f → ListLoOf L u p → ListLoOf L acc q →
    ListLoOf L (powLoFuel L f e u acc) (q * p ^ e) := by
  intro f
  induction f with
  | zero =>
    intro e u acc p q he _ hacc
    have he0 : e = 0 := by omega
    subst he0; simp [powLoFuel, hacc]
  | succ f ih =>
    intro e u acc p q he hu hacc
    unfold powLoFuel
    by_cases he0 : e = 0
    · subst he0; simp [hacc]
    · rw [if_neg (by simp [he0])]
      by_cases he1 : e = 1
      · subst he1; simp only [beq_self_eq_true, ↓reduceIte, pow_one]
        exact mulLo_sound hacc hu
      · rw [if_neg (by simp [he1])]
        have hdiv_lt : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
        by_cases hodd : e % 2 = 1
        · rw [if_pos (by simp [hodd])]
          have hgoal : q * p ^ e = (q * p) * (p * p) ^ (e / 2) := by
            rw [← sq, ← pow_mul, mul_assoc, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
          rw [hgoal]
          exact ih (e / 2) _ _ (p * p) (q * p) hdiv_lt (mulLo_sound hu hu) (mulLo_sound hacc hu)
        · rw [if_neg (by simp [hodd])]
          have hgoal : q * p ^ e = q * (p * p) ^ (e / 2) := by
            rw [← sq, ← pow_mul, show 2 * (e / 2) = e by omega]
          rw [hgoal]
          exact ih (e / 2) _ _ (p * p) q hdiv_lt (mulLo_sound hu hu) hacc

lemma powHiFuel_sound (L : ℕ) : ∀ (f e : ℕ) (u acc : List ℕ) (p q : Polynomial ℝ),
    e < 2 ^ f → PolyNonneg p → PolyNonneg q → ListHiOf L u p → ListHiOf L acc q →
    ListHiOf L (powHiFuel L f e u acc) (q * p ^ e) := by
  intro f
  induction f with
  | zero =>
    intro e u acc p q he _ _ _ hacc
    have he0 : e = 0 := by omega
    subst he0; simp [powHiFuel, hacc]
  | succ f ih =>
    intro e u acc p q he hp hq hu hacc
    unfold powHiFuel
    by_cases he0 : e = 0
    · subst he0; simp [hacc]
    · rw [if_neg (by simp [he0])]
      by_cases he1 : e = 1
      · subst he1; simp only [beq_self_eq_true, ↓reduceIte, pow_one]
        exact mulHi_sound hq hp hacc hu
      · rw [if_neg (by simp [he1])]
        have hdiv_lt : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
        by_cases hodd : e % 2 = 1
        · rw [if_pos (by simp [hodd])]
          have hgoal : q * p ^ e = (q * p) * (p * p) ^ (e / 2) := by
            rw [← sq, ← pow_mul, mul_assoc, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
          rw [hgoal]
          exact ih (e / 2) _ _ (p * p) (q * p) hdiv_lt
            (polyNonneg_mul hp hp) (polyNonneg_mul hq hp)
            (mulHi_sound hp hp hu hu) (mulHi_sound hq hp hacc hu)
        · rw [if_neg (by simp [hodd])]
          have hgoal : q * p ^ e = q * (p * p) ^ (e / 2) := by
            rw [← sq, ← pow_mul, show 2 * (e / 2) = e by omega]
          rw [hgoal]
          exact ih (e / 2) _ _ (p * p) q hdiv_lt
            (polyNonneg_mul hp hp) hq (mulHi_sound hp hp hu hu) hacc

lemma one_list_lo (L : ℕ) (hL : 1 ≤ L) :
    ListLoOf L (scaleS :: List.replicate (L - 1) 0) 1 := by
  refine ⟨by simp; omega, ?_⟩
  intro k hk
  cases k with
  | zero => simp [div_self scaleS_pos.ne']
  | succ k => simp [List.getD_replicate, Polynomial.coeff_one]

lemma one_list_hi (L : ℕ) (hL : 1 ≤ L) :
    ListHiOf L (scaleS :: List.replicate (L - 1) 0) 1 := by
  refine ⟨by simp; omega, ?_⟩
  intro k hk
  cases k with
  | zero => simp [div_self scaleS_pos.ne']
  | succ k => simp [List.getD_replicate, Polynomial.coeff_one]

lemma foldl_add_eq_sum (xs : List ℕ) :
    xs.foldl (· + ·) 0 = ∑ k ∈ Finset.range xs.length, xs.getD k 0 := by
  have hgen : ∀ (ys : List ℕ) (init : ℕ),
      ys.foldl (· + ·) init = init + ∑ k ∈ Finset.range ys.length, ys.getD k 0 := by
    intro ys
    induction ys with
    | nil => intro init; simp
    | cons y ys ih =>
      intro init
      simp only [List.foldl_cons, List.length_cons, Finset.sum_range_succ',
        List.getD_cons_zero, List.getD_cons_succ]
      rw [ih (init + y)]
      ring
  simpa using hgen xs 0

lemma zipIdx_getD_of_lt (xs : List ℕ) (i k : ℕ) (hk : k < xs.length) :
    (xs.zipIdx i).getD k (0, 0) = (xs.getD k 0, i + k) := by
  induction xs generalizing i k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.zipIdx_cons, List.getD_cons_succ]
      rw [ih (i + 1) k (by simpa using hk)]
      congr 1; omega

lemma stepBounds_sound {a : ℕ → ℝ} (ha : IsA375457 a)
    {N : ℕ} (hN2 : 2 ≤ N) (hN64 : N < 64)
    {lo hi : List ℕ} (hlo_len : lo.length = N - 1) (hhi_len : hi.length = N - 1)
    (hlo : ∀ j, 1 ≤ j → j < N - 1 → ((lo.getD j 0 : ℕ) : ℝ) / (scaleS : ℝ) ≤ bSeq a j)
    (hhi : ∀ j, 1 ≤ j → j < N - 1 → bSeq a j ≤ ((hi.getD j 0 : ℕ) : ℝ) / (scaleS : ℝ))
    {nl nh : ℕ} (hstep : stepBounds N lo hi = some (nl, nh)) :
    ((nl : ℝ) / (scaleS : ℝ) ≤ bSeq a (N - 1)) ∧
    (bSeq a (N - 1) ≤ (nh : ℝ) / (scaleS : ℝ)) := by
  have hPprev_nn : PolyNonneg (Pprev a N) := polyNonneg_truncPoly fun j hj => by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    apply div_nonneg _ (pow_nonneg hNpos.le j)
    by_cases hj0 : j = 0
    · subst hj0; rw [a_zero_eq_one ha]; norm_num
    · have hbj : 0 ≤ bSeq a j := le_trans (by positivity) (hlo j (by omega) hj)
      unfold bSeq at hbj
      have hjpow : (0 : ℝ) < (j : ℝ) ^ j := pow_pos (Nat.cast_pos.mpr (by omega)) j
      exact (div_nonneg_iff.mp hbj).resolve_right (fun h => not_lt.mpr h.2 hjpow) |>.1
  let pLo := scaleS :: (lo.tail.zipIdx 1).map (fun (v, j) => (v * j ^ j) / N ^ j) ++ [0]
  let pHi := scaleS :: (hi.tail.zipIdx 1).map (fun (v, j) => (v * j ^ j + N ^ j - 1) / N ^ j) ++ [0]
  have hlen_lo : pLo.length = N := by
    simp [pLo, hlo_len]; omega
  have hlen_hi : pHi.length = N := by
    simp [pHi, hhi_len]; omega
  have hpLo : ListLoOf N pLo (Pprev a N) := by
    refine ⟨hlen_lo, fun k hk => ?_⟩
    rw [Pprev, coeff_truncPoly]
    by_cases hk0 : k = 0
    · subst hk0
      simp [pLo, show 0 < N - 1 by omega, a_zero_eq_one ha, div_self scaleS_pos.ne']
    · by_cases hkN : k < N - 1
      · rw [if_pos hkN]
        have hk1 : k - 1 < lo.tail.length := by simp [hlo_len]; omega
        have hget : pLo.getD k 0 = (lo.getD k 0 * k ^ k) / N ^ k := by
          have hk' : k = (k - 1) + 1 := by omega
          have hcons : pLo = scaleS :: (((lo.tail.zipIdx 1).map (fun (v, j) => (v * j ^ j) / N ^ j)) ++ [0]) := rfl
          rw [hcons, hk', List.getD_cons_succ]
          have hlt_map : k - 1 < ((lo.tail.zipIdx 1).map (fun (v, j) => (v * j ^ j) / N ^ j)).length := by
            simp [hlo_len]; omega
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt_map]
          rw [← List.getD_eq_getElem _ 0 hlt_map]
          rw [list_getD_map_of_lt _ _ (0, 0) 0 (by simp [hlo_len]; omega)]
          rw [zipIdx_getD_of_lt _ 1 (k - 1) hk1]
          have htail : lo.tail.getD (k - 1) 0 = lo.getD k 0 := by
            cases lo with
            | nil => simp at hlo_len; omega
            | cons _ tl =>
              conv_rhs => rw [hk']
              simp
          rw [htail, show 1 + (k - 1) = k by omega, ← hk']
        rw [hget]
        have h1 : (((lo.getD k 0 * k ^ k) / N ^ k : ℕ) : ℝ) / (scaleS : ℝ) ≤
            (((lo.getD k 0 : ℝ) / (scaleS : ℝ)) * ((k : ℝ) ^ k / (N : ℝ) ^ k)) := by
          have hdiv := nat_div_cast_le (lo.getD k 0 * k ^ k) (N ^ k)
          push_cast at hdiv
          have := div_le_div_of_nonneg_right hdiv scaleS_pos.le
          refine le_trans this (le_of_eq ?_); ring
        refine le_trans h1 ?_
        have hbk := hlo k (by omega) hkN
        have hmul := mul_le_mul_of_nonneg_right hbk (div_nonneg (pow_nonneg (Nat.cast_nonneg k) k) (pow_nonneg (Nat.cast_nonneg N) k))
        refine le_trans hmul (le_of_eq ?_)
        unfold bSeq
        have hkpos : (k : ℝ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hk0)
        field_simp [hkpos]
      · rw [if_neg hkN]
        have hkeq : k = N - 1 := by omega
        have hget : pLo.getD k 0 = 0 := by
          have hcons : pLo = (scaleS :: (lo.tail.zipIdx 1).map (fun (v, j) => (v * j ^ j) / N ^ j)) ++ [0] := rfl
          rw [hcons, List.getD_eq_getElem _ _ (by simp [hlo_len]; omega)]
          rw [List.getElem_append_right (by simp [hlo_len]; omega)]
          simp [show k - (1 + (N - 1 - 1)) = 0 by omega]
        rw [hget]; simp
  have hpHi : ListHiOf N pHi (Pprev a N) := by
    refine ⟨hlen_hi, fun k hk => ?_⟩
    rw [Pprev, coeff_truncPoly]
    by_cases hk0 : k = 0
    · subst hk0
      simp [pHi, show 0 < N - 1 by omega, a_zero_eq_one ha, div_self scaleS_pos.ne']
    · by_cases hkN : k < N - 1
      · rw [if_pos hkN]
        have hk1 : k - 1 < hi.tail.length := by simp [hhi_len]; omega
        have hget : pHi.getD k 0 = ceilDiv (hi.getD k 0 * k ^ k) (N ^ k) := by
          have hk' : k = (k - 1) + 1 := by omega
          have hcons : pHi = scaleS :: (((hi.tail.zipIdx 1).map (fun (v, j) => (v * j ^ j + N ^ j - 1) / N ^ j)) ++ [0]) := rfl
          rw [hcons, hk', List.getD_cons_succ]
          have hlt_map : k - 1 < ((hi.tail.zipIdx 1).map (fun (v, j) => (v * j ^ j + N ^ j - 1) / N ^ j)).length := by
            simp [hhi_len]; omega
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt_map]
          rw [← List.getD_eq_getElem _ 0 hlt_map]
          rw [list_getD_map_of_lt _ _ (0, 0) 0 (by simp [hhi_len]; omega)]
          rw [zipIdx_getD_of_lt _ 1 (k - 1) hk1]
          have htail : hi.tail.getD (k - 1) 0 = hi.getD k 0 := by
            cases hi with
            | nil => simp at hhi_len; omega
            | cons _ tl =>
              conv_rhs => rw [hk']
              simp
          rw [htail, show 1 + (k - 1) = k by omega, ← hk']; rfl
        rw [hget]
        have hbk := hhi k (by omega) hkN
        have hmul := mul_le_mul_of_nonneg_right hbk (div_nonneg (pow_nonneg (Nat.cast_nonneg k) k) (pow_nonneg (Nat.cast_nonneg N) k))
        have heq : bSeq a k * ((k : ℝ) ^ k / (N : ℝ) ^ k) = a k / (N : ℝ) ^ k := by
          unfold bSeq
          have hkpos : (k : ℝ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hk0)
          field_simp [hkpos]
        rw [heq] at hmul
        refine le_trans hmul ?_
        have hceil := le_ceilDiv_cast (hi.getD k 0 * k ^ k) (N ^ k) (Nat.pow_pos (by omega))
        push_cast at hceil
        have := div_le_div_of_nonneg_right hceil scaleS_pos.le
        refine le_trans (le_of_eq ?_) this; ring
      · rw [if_neg hkN]; positivity
  have hpowLo := powLoFuel_sound N 6 N pLo _ (Pprev a N) 1 (by omega) hpLo (one_list_lo N (by omega))
  have hpowHi := powHiFuel_sound N 6 N pHi _ (Pprev a N) 1 (by omega) hPprev_nn polyNonneg_one hpHi (one_list_hi N (by omega))
  rw [one_mul] at hpowLo hpowHi
  -- Extract stepBounds inequalities
  unfold stepBounds at hstep
  dsimp only [powLo, powHi] at hstep
  change (let sLo := (powLoFuel N 6 N pLo (scaleS :: List.replicate (N - 1) 0)).foldl (· + ·) 0
          let sHi := (powHiFuel N 6 N pHi (scaleS :: List.replicate (N - 1) 0)).foldl (· + ·) 0
          if sHi ≤ N * scaleS && sLo ≤ N * scaleS then
            let den := (N - 1) ^ (N - 1)
            let newLo := ((N * scaleS - sHi) * N ^ (N - 2)) / den
            let newHi := ((N * scaleS - sLo) * N ^ (N - 2) + den - 1) / den
            some (newLo, newHi)
          else none) = some (nl, nh) at hstep
  set sLo := (powLoFuel N 6 N pLo (scaleS :: List.replicate (N - 1) 0)).foldl (· + ·) 0
  set sHi := (powHiFuel N 6 N pHi (scaleS :: List.replicate (N - 1) 0)).foldl (· + ·) 0
  dsimp only at hstep
  split_ifs at hstep with hcond
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨hLeHi, hLeLo⟩ := hcond
    simp only [Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨hnl, hnh⟩ := hstep
    have hsum_lo : (sLo : ℝ) / (scaleS : ℝ) ≤ ∑ k ∈ Finset.range N, ((Pprev a N) ^ N).coeff k := by
      have hfold : sLo = ∑ k ∈ Finset.range N, (powLoFuel N 6 N pLo (scaleS :: List.replicate (N - 1) 0)).getD k 0 := by
        have h := foldl_add_eq_sum (powLoFuel N 6 N pLo (scaleS :: List.replicate (N - 1) 0))
        rwa [hpowLo.1] at h
      rw [hfold, Nat.cast_sum, Finset.sum_div]
      exact Finset.sum_le_sum fun k hk => hpowLo.2 k (Finset.mem_range.mp hk)
    have hsum_hi : ∑ k ∈ Finset.range N, ((Pprev a N) ^ N).coeff k ≤ (sHi : ℝ) / (scaleS : ℝ) := by
      have hfold : sHi = ∑ k ∈ Finset.range N, (powHiFuel N 6 N pHi (scaleS :: List.replicate (N - 1) 0)).getD k 0 := by
        have h := foldl_add_eq_sum (powHiFuel N 6 N pHi (scaleS :: List.replicate (N - 1) 0))
        rwa [hpowHi.1] at h
      rw [hfold, Nat.cast_sum, Finset.sum_div]
      exact Finset.sum_le_sum fun k hk => hpowHi.2 k (Finset.mem_range.mp hk)
    have hrec := recurrence_eq ha hN2
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN1pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hb_eq : bSeq a (N - 1) =
        ((N : ℝ) - ∑ k ∈ Finset.range N, ((Pprev a N) ^ N).coeff k) * (N : ℝ) ^ (N - 2) /
        ((N - 1 : ℕ) : ℝ) ^ (N - 1) := by
      unfold bSeq
      have h1 : a (N - 1) = (1 - (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, ((Pprev a N) ^ N).coeff k) *
          (N : ℝ) ^ (N - 1) := by
        rw [← hrec]; field_simp [pow_ne_zero (N - 1) hNpos.ne']
      rw [h1, show N - 1 = (N - 2) + 1 by omega, pow_succ]
      field_simp [hNpos.ne', (pow_pos hN1pos _).ne']
    constructor
    · rw [← hnl, hb_eq]
      have h1 := nat_div_cast_le ((N * scaleS - sHi) * N ^ (N - 2)) ((N - 1) ^ (N - 1))
      have hsub : ((N * scaleS - sHi : ℕ) : ℝ) = (N : ℝ) * (scaleS : ℝ) - (sHi : ℝ) := by
        rw [Nat.cast_sub hLeHi, Nat.cast_mul]
      rw [Nat.cast_mul, hsub, Nat.cast_pow, Nat.cast_pow] at h1
      have h2 := div_le_div_of_nonneg_right h1 scaleS_pos.le
      refine le_trans h2 ?_
      rw [div_div, mul_comm (((N - 1 : ℕ) : ℝ) ^ (N - 1)), ← div_div,
          div_le_div_iff_of_pos_right (pow_pos hN1pos (N - 1))]
      have h3 : ((N : ℝ) * (scaleS : ℝ) - (sHi : ℝ)) / (scaleS : ℝ) =
          (N : ℝ) - (sHi : ℝ) / (scaleS : ℝ) := by field_simp [scaleS_pos.ne']
      rw [mul_div_right_comm, h3]
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hNpos.le (N - 2))
    · rw [← hnh, hb_eq]
      have hden_pos : 0 < (N - 1) ^ (N - 1) := Nat.pow_pos (by omega)
      have h1 := le_ceilDiv_cast ((N * scaleS - sLo) * N ^ (N - 2)) ((N - 1) ^ (N - 1)) hden_pos
      have hsub : ((N * scaleS - sLo : ℕ) : ℝ) = (N : ℝ) * (scaleS : ℝ) - (sLo : ℝ) := by
        rw [Nat.cast_sub hLeLo, Nat.cast_mul]
      rw [Nat.cast_mul, hsub, Nat.cast_pow, Nat.cast_pow] at h1
      have h2 := div_le_div_of_nonneg_right h1 scaleS_pos.le
      refine le_trans ?_ h2
      rw [div_div, mul_comm (((N - 1 : ℕ) : ℝ) ^ (N - 1)), ← div_div,
          div_le_div_iff_of_pos_right (pow_pos hN1pos (N - 1))]
      have h3 : ((N : ℝ) * (scaleS : ℝ) - (sLo : ℝ)) / (scaleS : ℝ) =
          (N : ℝ) - (sLo : ℝ) / (scaleS : ℝ) := by field_simp [scaleS_pos.ne']
      rw [mul_div_right_comm, h3]
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hNpos.le (N - 2))

lemma runSteps_sound {a : ℕ → ℝ} (ha : IsA375457 a) :
    ∀ (k : ℕ) (lo hi lo' hi' : List ℕ),
      lo.length = hi.length → 1 ≤ lo.length → lo.length + k < 64 →
      (∀ j, 1 ≤ j → j < lo.length → ((lo.getD j 0 : ℕ) : ℝ) / (scaleS : ℝ) ≤ bSeq a j) →
      (∀ j, 1 ≤ j → j < hi.length → bSeq a j ≤ ((hi.getD j 0 : ℕ) : ℝ) / (scaleS : ℝ)) →
      runSteps k lo hi = some (lo', hi') →
      lo'.length = lo.length + k ∧ hi'.length = hi.length + k ∧
      (∀ j, 1 ≤ j → j < lo'.length → ((lo'.getD j 0 : ℕ) : ℝ) / (scaleS : ℝ) ≤ bSeq a j) ∧
      (∀ j, 1 ≤ j → j < hi'.length → bSeq a j ≤ ((hi'.getD j 0 : ℕ) : ℝ) / (scaleS : ℝ)) := by
  intro k
  induction k with
  | zero =>
    intro lo hi lo' hi' _ _ _ hlo hhi hrun
    simp only [runSteps, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl⟩
    exact ⟨by omega, by omega, hlo, hhi⟩
  | succ k ih =>
    intro lo hi lo' hi' hlen h1 hlt hlo hhi hrun
    unfold runSteps at hrun
    dsimp only at hrun
    cases hs : stepBounds (lo.length + 1) lo hi with
    | none => rw [hs] at hrun; simp at hrun
    | some p =>
      rw [hs] at hrun
      obtain ⟨nl, nh⟩ := p
      have hstep := stepBounds_sound ha (N := lo.length + 1) (by omega) (by omega)
        (by omega) (by omega) (by simpa using hlo) (by simpa [hlen] using hhi) hs
      simp only [Nat.add_sub_cancel] at hstep
      have hlo' : ∀ j, 1 ≤ j → j < (lo ++ [nl]).length →
          (((lo ++ [nl]).getD j 0 : ℕ) : ℝ) / (scaleS : ℝ) ≤ bSeq a j := by
        intro j hj1 hjlt
        simp only [List.length_append, List.length_singleton] at hjlt
        by_cases hj : j < lo.length
        · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hj,
              ← List.getD_eq_getElem _ _ hj]
          exact hlo j hj1 hj
        · have hjeq : j = lo.length := by omega
          subst hjeq
          rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]
          simp [hstep.1]
      have hhi' : ∀ j, 1 ≤ j → j < (hi ++ [nh]).length →
          bSeq a j ≤ (((hi ++ [nh]).getD j 0 : ℕ) : ℝ) / (scaleS : ℝ) := by
        intro j hj1 hjlt
        simp only [List.length_append, List.length_singleton] at hjlt
        by_cases hj : j < hi.length
        · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hj,
              ← List.getD_eq_getElem _ _ hj]
          exact hhi j hj1 hj
        · have hjeq : j = hi.length := by omega
          rw [hjeq, List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]
          simp [← hlen, hstep.2]
      have hrec := ih (lo ++ [nl]) (hi ++ [nh]) lo' hi'
        (by simp [hlen]) (by simp) (by simp; omega) hlo' hhi' hrun
      refine ⟨?_, ?_, hrec.2.2.1, hrec.2.2.2⟩
      · rw [hrec.1]; simp; omega
      · rw [hrec.2.1]; simp; omega

-- Soundness of scalar powHiNat / powLoNat and checkZeroPolyStep

lemma powHiNatFuel_sound : ∀ (f e x acc : ℕ) (rx racc : ℝ),
    e < 2 ^ f → 0 ≤ rx → 0 ≤ racc →
    rx ≤ (x : ℝ) / (scaleS : ℝ) → racc ≤ (acc : ℝ) / (scaleS : ℝ) →
    racc * rx ^ e ≤ ((powHiNatFuel f e x acc : ℕ) : ℝ) / (scaleS : ℝ) := by
  intro f
  induction f with
  | zero =>
    intro e x acc rx racc he _ _ _ hacc
    have he0 : e = 0 := by omega
    subst he0; simpa [powHiNatFuel] using hacc
  | succ f ih =>
    intro e x acc rx racc he hrx hracc hx hacc
    have hSpos : 0 < scaleS := by unfold scaleS; positivity
    have hmul_hi : ∀ (u v : ℕ) (ru rv : ℝ), 0 ≤ ru → 0 ≤ rv →
        ru ≤ (u : ℝ) / (scaleS : ℝ) → rv ≤ (v : ℝ) / (scaleS : ℝ) →
        ru * rv ≤ ((ceilDiv (u * v) scaleS : ℕ) : ℝ) / (scaleS : ℝ) := by
      intro u v ru rv hru hrv hu hv
      have h1 := mul_le_mul hu hv hrv (by positivity)
      have h2 := div_le_div_of_nonneg_right (le_ceilDiv_cast (u * v) scaleS hSpos) scaleS_pos.le
      push_cast at h2
      refine le_trans h1 (le_trans (le_of_eq ?_) h2); ring
    unfold powHiNatFuel
    by_cases he0 : e = 0
    · subst he0; simpa using hacc
    · rw [if_neg (by simp [he0])]
      by_cases he1 : e = 1
      · subst he1; simp only [beq_self_eq_true, ↓reduceIte, pow_one]
        exact hmul_hi acc x racc rx hracc hrx hacc hx
      · rw [if_neg (by simp [he1])]
        have hdiv_lt : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
        by_cases hodd : e % 2 = 1
        · rw [if_pos (by simp [hodd])]
          rw [show racc * rx ^ e = (racc * rx) * (rx * rx) ^ (e / 2) by
            rw [← sq, ← pow_mul, mul_assoc, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]]
          exact ih (e / 2) _ _ (rx * rx) (racc * rx) hdiv_lt (mul_nonneg hrx hrx)
            (mul_nonneg hracc hrx) (hmul_hi x x rx rx hrx hrx hx hx)
            (hmul_hi acc x racc rx hracc hrx hacc hx)
        · rw [if_neg (by simp [hodd])]
          rw [show racc * rx ^ e = racc * (rx * rx) ^ (e / 2) by
            rw [← sq, ← pow_mul, show 2 * (e / 2) = e by omega]]
          exact ih (e / 2) _ _ (rx * rx) racc hdiv_lt (mul_nonneg hrx hrx) hracc
            (hmul_hi x x rx rx hrx hrx hx hx) hacc

lemma powLoNatFuel_sound : ∀ (f e x acc : ℕ) (rx racc : ℝ),
    e < 2 ^ f →
    (x : ℝ) / (scaleS : ℝ) ≤ rx → (acc : ℝ) / (scaleS : ℝ) ≤ racc →
    ((powLoNatFuel f e x acc : ℕ) : ℝ) / (scaleS : ℝ) ≤ racc * rx ^ e := by
  intro f
  induction f with
  | zero =>
    intro e x acc rx racc he _ hacc
    have he0 : e = 0 := by omega
    subst he0; simpa [powLoNatFuel] using hacc
  | succ f ih =>
    intro e x acc rx racc he hx hacc
    have hmul_lo : ∀ (u v : ℕ) (ru rv : ℝ),
        (u : ℝ) / (scaleS : ℝ) ≤ ru → (v : ℝ) / (scaleS : ℝ) ≤ rv →
        (((u * v) / scaleS : ℕ) : ℝ) / (scaleS : ℝ) ≤ ru * rv := by
      intro u v ru rv hu hv
      have h1 := div_le_div_of_nonneg_right (nat_div_cast_le (u * v) scaleS) scaleS_pos.le
      push_cast at h1
      have hru : 0 ≤ ru := le_trans (by positivity) hu
      refine le_trans h1 (le_trans (le_of_eq ?_) (mul_le_mul hu hv (by positivity) hru)); ring
    unfold powLoNatFuel
    by_cases he0 : e = 0
    · subst he0; simpa using hacc
    · rw [if_neg (by simp [he0])]
      by_cases he1 : e = 1
      · subst he1; simp only [beq_self_eq_true, ↓reduceIte, pow_one]
        exact hmul_lo acc x racc rx hacc hx
      · rw [if_neg (by simp [he1])]
        have hdiv_lt : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
        by_cases hodd : e % 2 = 1
        · rw [if_pos (by simp [hodd])]
          rw [show racc * rx ^ e = (racc * rx) * (rx * rx) ^ (e / 2) by
            rw [← sq, ← pow_mul, mul_assoc, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]]
          exact ih (e / 2) _ _ (rx * rx) (racc * rx) hdiv_lt
            (hmul_lo x x rx rx hx hx) (hmul_lo acc x racc rx hacc hx)
        · rw [if_neg (by simp [hodd])]
          rw [show racc * rx ^ e = racc * (rx * rx) ^ (e / 2) by
            rw [← sq, ← pow_mul, show 2 * (e / 2) = e by omega]]
          exact ih (e / 2) _ _ (rx * rx) racc hdiv_lt
            (hmul_lo x x rx rx hx hx) hacc

lemma powHiNat_sound {x e : ℕ} {rx : ℝ} (he : e < 256) (hrx : 0 ≤ rx)
    (hx : rx ≤ (x : ℝ) / (scaleS : ℝ)) :
    rx ^ e ≤ ((powHiNat x e : ℕ) : ℝ) / (scaleS : ℝ) := by
  have h := powHiNatFuel_sound 8 e x scaleS rx 1 (by omega) hrx zero_le_one hx
    (by rw [div_self scaleS_pos.ne'])
  simpa [powHiNat] using h

lemma powLoNat_sound {x e : ℕ} {rx : ℝ} (he : e < 256)
    (hx : (x : ℝ) / (scaleS : ℝ) ≤ rx) :
    ((powLoNat x e : ℕ) : ℝ) / (scaleS : ℝ) ≤ rx ^ e := by
  have h := powLoNatFuel_sound 8 e x scaleS rx 1 (by omega) hx
    (by rw [div_self scaleS_pos.ne'])
  simpa [powLoNat] using h

lemma checkZeroPolyStep_sound {a : ℕ → ℝ} (ha : IsA375457 a)
    {hi : List ℕ} {N : ℕ} (hN4 : 4 ≤ N) (hN200 : N < 200)
    (hnn : ∀ j < N - 1, 0 ≤ a j)
    (hhi : ∀ j, 1 ≤ j → j < N - 1 → bSeq a j ≤ ((hiTableAt hi j : ℕ) : ℝ) / (scaleS : ℝ))
    (hchk : checkZeroPolyStep hi N = true) :
    0 ≤ a (N - 1) := by
  have hSpos : 0 < scaleS := by unfold scaleS; positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN0 : 0 < N := by omega
  have hPsm_nn : PolyNonneg (Psmall a N) := polyNonneg_sum _ _ fun j hj => by
    have hjN : j < N - 1 := by have := (Finset.mem_Icc.mp hj).2; omega
    exact polyNonneg_mul (polyNonneg_C (div_nonneg (hnn j hjN) (pow_nonneg hNpos.le j)))
      (polyNonneg_X_pow j)
  have hB_nn : PolyNonneg (Bpoly N) :=
    polyNonneg_add polyNonneg_one (polyNonneg_mul (polyNonneg_C (by positivity)) polyNonneg_X)
  have hQ_nn : PolyNonneg (Qpoly a N) := polyNonneg_add hB_nn hPsm_nn
  have hB_le_Q : PolyLe (Bpoly N) (Qpoly a N) := fun k => by
    change (Bpoly N).coeff k ≤ (Bpoly N + Psmall a N).coeff k
    rw [coeff_add]; linarith [hPsm_nn k]
  -- Bound Psmall.eval 1 by Ssm / scaleS
  set H := N / 2
  set Ssm := ((List.range (H - 1)).map (fun i =>
    let j := i + 2
    ceilDiv (hiTableAt hi j * j ^ j) (N ^ j))).foldl (· + ·) 0
  have hPsm_eval : (Psmall a N).eval 1 ≤ (Ssm : ℝ) / (scaleS : ℝ) := by
    have hev : (Psmall a N).eval 1 = ∑ j ∈ Finset.Icc 2 H, a j / (N : ℝ) ^ j := by
      simp [Psmall, eval_finsetSum, H]
    rw [hev]
    have hfold : Ssm = ∑ i ∈ Finset.range (H - 1),
        ceilDiv (hiTableAt hi (i + 2) * (i + 2) ^ (i + 2)) (N ^ (i + 2)) := by
      dsimp only [Ssm]
      rw [foldl_add_eq_sum]
      simp only [List.length_map, List.length_range]
      apply Finset.sum_congr rfl
      intro i hi_mem
      rw [list_getD_map_of_lt _ _ 0 0 (by simp [Finset.mem_range.mp hi_mem])]
      have hget : (List.range (H - 1)).getD i 0 = i := by
        rw [List.getD_eq_getElem _ _ (by simp [Finset.mem_range.mp hi_mem])]
        simp
      rw [hget]
    rw [hfold, Nat.cast_sum, Finset.sum_div]
    rw [show Finset.Icc 2 H = (Finset.range (H - 1)).map ⟨fun i => i + 2, add_left_injective 2⟩ by
      ext j; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨j - 2, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩; omega]
    rw [Finset.sum_map]
    apply Finset.sum_le_sum
    intro i hi_mem
    change a (i + 2) / (N : ℝ) ^ (i + 2) ≤ _
    set j := i + 2
    have hjN : j < N - 1 := by have := Finset.mem_range.mp hi_mem; omega
    have hbj := hhi j (by omega) hjN
    have haj : a j / (N : ℝ) ^ j = bSeq a j * ((j : ℝ) ^ j / (N : ℝ) ^ j) := by
      unfold bSeq; field_simp [pow_ne_zero j (Nat.cast_ne_zero.mpr (by omega : j ≠ 0) : (j : ℝ) ≠ 0)]
    rw [haj]
    have hmul := mul_le_mul_of_nonneg_right hbj
      (div_nonneg (pow_nonneg (Nat.cast_nonneg j) j) (pow_nonneg hNpos.le j))
    refine le_trans hmul ?_
    have hceil := le_ceilDiv_cast (hiTableAt hi j * j ^ j) (N ^ j) (Nat.pow_pos hN0)
    push_cast at hceil
    have := div_le_div_of_nonneg_right hceil scaleS_pos.le
    refine le_trans (le_of_eq ?_) this; ring
  set onePlusHi := scaleS + ceilDiv scaleS N
  set onePlusLo := scaleS + scaleS / N
  set q1Hi := onePlusHi + Ssm
  have hB1_eq : (Bpoly N).eval 1 = 1 + 1 / (N : ℝ) := by simp [Bpoly]
  have hQ1_eq : (Qpoly a N).eval 1 = 1 + 1 / (N : ℝ) + (Psmall a N).eval 1 := by
    simp [Qpoly]
  have hPsm_eval_nn : 0 ≤ (Psmall a N).eval 1 := by
    have h := sum_coeff_le_eval_one hPsm_nn 0
    simpa using h
  have hQ1_le : (Qpoly a N).eval 1 ≤ (q1Hi : ℝ) / (scaleS : ℝ) := by
    rw [hQ1_eq]
    have h1 : 1 + 1 / (N : ℝ) ≤ (onePlusHi : ℝ) / (scaleS : ℝ) := by
      simp only [onePlusHi, Nat.cast_add, add_div, div_self scaleS_pos.ne']
      have hceil := le_ceilDiv_cast scaleS N hN0
      have hdiv := div_le_div_of_nonneg_right hceil scaleS_pos.le
      have hrew : (1 : ℝ) / (N : ℝ) = ((scaleS : ℝ) / (N : ℝ)) / (scaleS : ℝ) := by
        field_simp [scaleS_pos.ne', hNpos.ne']
      linarith
    simp only [q1Hi, Nat.cast_add, add_div]; linarith
  have hB1_ge : (onePlusLo : ℝ) / (scaleS : ℝ) ≤ (Bpoly N).eval 1 := by
    rw [hB1_eq]
    simp only [onePlusLo, Nat.cast_add, add_div, div_self scaleS_pos.ne']
    have hdiv := nat_div_cast_le scaleS N
    have hdiv2 := div_le_div_of_nonneg_right hdiv scaleS_pos.le
    have hrew : (1 : ℝ) / (N : ℝ) = ((scaleS : ℝ) / (N : ℝ)) / (scaleS : ℝ) := by
      field_simp [scaleS_pos.ne', hNpos.ne']
    linarith
  have hQ1_nn : 0 ≤ (Qpoly a N).eval 1 := by
    rw [hQ1_eq]; linarith [div_nonneg zero_le_one hNpos.le]
  -- Bound term 1: (1/N) * sum ((Qpoly a N)^N).coeff k
  set t1Hi := ceilDiv (powHiNat q1Hi N) N
  have ht1 : (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, ((Qpoly a N) ^ N).coeff k ≤
      (t1Hi : ℝ) / (scaleS : ℝ) := by
    have h1 := sum_coeff_le_eval_one (polyNonneg_pow hQ_nn N) N
    rw [eval_pow] at h1
    have h2 := powHiNat_sound (e := N) (by omega) hQ1_nn hQ1_le
    have h3 : (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, ((Qpoly a N) ^ N).coeff k ≤
        (((powHiNat q1Hi N : ℕ) : ℝ) / (N : ℝ)) / (scaleS : ℝ) := by
      have := mul_le_mul_of_nonneg_left (le_trans h1 h2) (div_nonneg zero_le_one hNpos.le)
      refine le_trans this (le_of_eq ?_); ring
    exact le_trans h3 (div_le_div_of_nonneg_right (le_ceilDiv_cast _ N hN0) scaleS_pos.le)
  -- Bound diff = (Qpoly a N).eval 1 ^ (N-1) - (Bpoly N).eval 1 ^ (N-1)
  set pQ := powHiNat q1Hi (N - 1)
  set pB := powLoNat onePlusLo (N - 1)
  set diffHi := pQ - pB
  have hdiff_le : (Qpoly a N).eval 1 ^ (N - 1) - (Bpoly N).eval 1 ^ (N - 1) ≤
      (diffHi : ℝ) / (scaleS : ℝ) := by
    have hQpow := powHiNat_sound (e := N - 1) (by omega) hQ1_nn hQ1_le
    have hBpow := powLoNat_sound (e := N - 1) (by omega) hB1_ge
    have hpB_le_pQ : pB ≤ pQ := by
      have h1 : (pB : ℝ) / (scaleS : ℝ) ≤ (pQ : ℝ) / (scaleS : ℝ) := by
        have hBQ : (Bpoly N).eval 1 ≤ (Qpoly a N).eval 1 := by
          rw [hB1_eq, hQ1_eq]; linarith
        exact le_trans hBpow (le_trans (pow_le_pow_left₀ (by rw [hB1_eq]; positivity) hBQ _) hQpow)
      have h2 : (pB : ℝ) ≤ (pQ : ℝ) := (div_le_div_iff_of_pos_right scaleS_pos).mp h1
      exact_mod_cast h2
    have hsub : ((pQ - pB : ℕ) : ℝ) = (pQ : ℝ) - (pB : ℝ) := Nat.cast_sub hpB_le_pQ
    rw [show diffHi = pQ - pB from rfl, hsub, sub_div]
    linarith
  -- Bound bigSum
  set bigSum := ((List.range (N - 2 - H)).map (fun i =>
    let j := H + 1 + i
    let r := N - 1 - j
    let facHi := ceilDiv (hiTableAt hi j * j ^ j) (N ^ j)
    let psHi := ((List.range (r + 1)).map (fun s =>
      ceilDiv ((N - 1).choose s * scaleS) (N ^ s))).foldl (· + ·) 0
    let psTot := if 2 ≤ r then psHi + diffHi else psHi
    ceilDiv (facHi * psTot) scaleS)).foldl (· + ·) 0
  have hbig : ∑ j ∈ Finset.Icc (H + 1) (N - 2),
      (a j / (N : ℝ) ^ j) * ∑ s ∈ Finset.range (N - j), ((Qpoly a N) ^ (N - 1)).coeff s ≤
      (bigSum : ℝ) / (scaleS : ℝ) := by
    have hfold : bigSum = ∑ i ∈ Finset.range (N - 2 - H),
        (let j := H + 1 + i
         let r := N - 1 - j
         let facHi := ceilDiv (hiTableAt hi j * j ^ j) (N ^ j)
         let psHi := ((List.range (r + 1)).map (fun s =>
           ceilDiv ((N - 1).choose s * scaleS) (N ^ s))).foldl (· + ·) 0
         let psTot := if 2 ≤ r then psHi + diffHi else psHi
         ceilDiv (facHi * psTot) scaleS) := by
      dsimp only [bigSum]
      rw [foldl_add_eq_sum]
      simp only [List.length_map, List.length_range]
      apply Finset.sum_congr rfl
      intro i hi_mem
      rw [list_getD_map_of_lt _ _ 0 0 (by simp [Finset.mem_range.mp hi_mem])]
      have hget : (List.range (N - 2 - H)).getD i 0 = i := by
        rw [List.getD_eq_getElem _ _ (by simp [Finset.mem_range.mp hi_mem])]; simp
      rw [hget]
    rw [hfold, Nat.cast_sum, Finset.sum_div]
    rw [show Finset.Icc (H + 1) (N - 2) =
        (Finset.range (N - 2 - H)).map ⟨fun i => H + 1 + i, add_right_injective (H + 1)⟩ by
      ext j; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨j - (H + 1), by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩; omega]
    rw [Finset.sum_map]
    apply Finset.sum_le_sum
    intro i hi_mem
    dsimp only [Function.Embedding.coeFn_mk]
    set j := H + 1 + i
    set r := N - 1 - j
    have hjN : j < N - 1 := by have := Finset.mem_range.mp hi_mem; omega
    have hj1 : 1 ≤ j := by omega
    have hNj : N - j = r + 1 := by omega
    -- Bound factor a j / N^j
    have hfac : a j / (N : ℝ) ^ j ≤
        ((ceilDiv (hiTableAt hi j * j ^ j) (N ^ j) : ℕ) : ℝ) / (scaleS : ℝ) := by
      have hbj := hhi j hj1 hjN
      have haj : a j / (N : ℝ) ^ j = bSeq a j * ((j : ℝ) ^ j / (N : ℝ) ^ j) := by
        unfold bSeq; field_simp [pow_ne_zero j (Nat.cast_ne_zero.mpr (by omega : j ≠ 0) : (j : ℝ) ≠ 0)]
      rw [haj]
      have hmul := mul_le_mul_of_nonneg_right hbj
        (div_nonneg (pow_nonneg (Nat.cast_nonneg j) j) (pow_nonneg hNpos.le j))
      refine le_trans hmul ?_
      have hceil := le_ceilDiv_cast (hiTableAt hi j * j ^ j) (N ^ j) (Nat.pow_pos hN0)
      push_cast at hceil
      have := div_le_div_of_nonneg_right hceil scaleS_pos.le
      refine le_trans (le_of_eq ?_) this; ring
    -- Bound inner sum ∑ s ∈ range (r + 1), ((Qpoly a N)^(N-1)).coeff s
    set psHi := ((List.range (r + 1)).map (fun s =>
      ceilDiv ((N - 1).choose s * scaleS) (N ^ s))).foldl (· + ·) 0
    have hps_B : ∑ s ∈ Finset.range (r + 1), ((Bpoly N) ^ (N - 1)).coeff s ≤
        (psHi : ℝ) / (scaleS : ℝ) := by
      have hfp : psHi = ∑ s ∈ Finset.range (r + 1), ceilDiv ((N - 1).choose s * scaleS) (N ^ s) := by
        dsimp only [psHi]
        rw [foldl_add_eq_sum]; simp only [List.length_map, List.length_range]
        apply Finset.sum_congr rfl; intro s hs
        rw [list_getD_map_of_lt _ _ 0 0 (by simp [Finset.mem_range.mp hs])]
        have hget : (List.range (r + 1)).getD s 0 = s := by
          rw [List.getD_eq_getElem _ _ (by simp [Finset.mem_range.mp hs])]; simp
        rw [hget]
      rw [hfp, Nat.cast_sum, Finset.sum_div]
      apply Finset.sum_le_sum; intro s _
      rw [Bpoly_pow_coeff]
      have hceil := le_ceilDiv_cast ((N - 1).choose s * scaleS) (N ^ s) (Nat.pow_pos hN0)
      push_cast at hceil
      have := div_le_div_of_nonneg_right hceil scaleS_pos.le
      refine le_trans (le_of_eq ?_) this; field_simp [scaleS_pos.ne']
    have hps_Q : ∑ s ∈ Finset.range (N - j), ((Qpoly a N) ^ (N - 1)).coeff s ≤
        ((if 2 ≤ r then psHi + diffHi else psHi : ℕ) : ℝ) / (scaleS : ℝ) := by
      rw [hNj]
      by_cases hr2 : 2 ≤ r
      · rw [if_pos hr2, Nat.cast_add, add_div]
        have hsub := sum_coeff_sub_le_eval_one (polyLe_pow hB_nn hB_le_Q (N - 1)) (r + 1)
        rw [Finset.sum_sub_distrib, eval_pow, eval_pow] at hsub
        linarith
      · rw [if_neg hr2]
        have heq : ∑ s ∈ Finset.range (r + 1), ((Qpoly a N) ^ (N - 1)).coeff s =
            ∑ s ∈ Finset.range (r + 1), ((Bpoly N) ^ (N - 1)).coeff s := by
          apply Finset.sum_congr rfl; intro s hs
          exact Qpoly_pow_coeff_eq_Bpoly_pow_of_lt_two a N (N - 1) s (by have := Finset.mem_range.mp hs; omega)
        rw [heq]; exact hps_B
    have hQsum_nn : 0 ≤ ∑ s ∈ Finset.range (N - j), ((Qpoly a N) ^ (N - 1)).coeff s :=
      Finset.sum_nonneg fun s _ => polyNonneg_pow hQ_nn (N - 1) s
    have hprod := mul_le_mul hfac hps_Q hQsum_nn (by positivity)
    refine le_trans hprod ?_
    have hceil := le_ceilDiv_cast
      (ceilDiv (hiTableAt hi j * j ^ j) (N ^ j) * (if 2 ≤ r then psHi + diffHi else psHi))
      scaleS hSpos
    rw [Nat.cast_mul] at hceil
    have := div_le_div_of_nonneg_right hceil scaleS_pos.le
    refine le_trans (le_of_eq ?_) this; ring
  -- Combine with checkZeroPolyStep hi N = true
  have hsum_le_S : t1Hi + bigSum ≤ scaleS := by
    unfold checkZeroPolyStep at hchk
    simpa [H, Ssm, onePlusHi, onePlusLo, q1Hi, t1Hi, pQ, pB, diffHi, bigSum] using hchk
  have htot_le_one : (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, ((Pprev a N) ^ N).coeff k ≤ 1 := by
    rw [split_Pprev_identity ha hN4]
    have hcast : ((t1Hi + bigSum : ℕ) : ℝ) / (scaleS : ℝ) ≤ 1 := by
      rw [div_le_one scaleS_pos]; exact_mod_cast hsum_le_S
    rw [Nat.cast_add, add_div] at hcast
    linarith
  have hrec := recurrence_eq ha (by omega : 2 ≤ N)
  have hdiv_nn : 0 ≤ a (N - 1) / (N : ℝ) ^ (N - 1) := by linarith
  have hpow_pos : (0 : ℝ) < (N : ℝ) ^ (N - 1) := pow_pos hNpos (N - 1)
  exact (div_nonneg_iff.mp hdiv_nn).resolve_right (fun h => not_lt.mpr h.2 hpow_pos) |>.1

lemma base_nonneg_lt_65 {a : ℕ → ℝ} (ha : IsA375457 a) :
    ∀ j < 65, 0 ≤ a j := by
  have hchk := checkFullBase_eq_true
  unfold checkFullBase at hchk
  cases hrun : runSteps 26 [scaleS] [scaleS] with
  | none => rw [hrun] at hchk; simp at hchk
  | some p =>
    rw [hrun] at hchk
    obtain ⟨lo, hi⟩ := p
    have hsound := runSteps_sound ha 26 [scaleS] [scaleS] lo hi rfl le_rfl (by simp)
      (fun j hj1 hjlt => by simp at hjlt; omega)
      (fun j hj1 hjlt => by simp at hjlt; omega) hrun
    obtain ⟨hlo_len, hhi_len, hlo_b, hhi_b⟩ := hsound
    simp only [List.length_singleton] at hlo_len hhi_len
    have hzero : ∀ i < 38, checkZeroPolyStep hi (28 + i) = true := by
      intro i hi_lt
      simp only [List.all_eq_true] at hchk
      exact hchk i (List.mem_range.mpr hi_lt)
    -- Strong induction on j < 65
    intro j hj
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases hj0 : j = 0
      · subst hj0; rw [a_zero_eq_one ha]; norm_num
      · by_cases hj27 : j < 27
        · have hbj : 0 ≤ bSeq a j := le_trans (by positivity) (hlo_b j (by omega) (by omega))
          unfold bSeq at hbj
          have hpow : (0 : ℝ) < (j : ℝ) ^ j := pow_pos (Nat.cast_pos.mpr (by omega)) j
          exact (div_nonneg_iff.mp hbj).resolve_right (fun h => not_lt.mpr h.2 hpow) |>.1
        · -- 27 ≤ j < 65, apply checkZeroPolyStep at N = j + 1 ∈ [28, 65]
          have hstep := checkZeroPolyStep_sound ha (hi := hi) (N := j + 1) (by omega) (by omega)
            (fun m hm => ih m (by omega) (by omega))
            (fun m hm1 hmj => by
              unfold hiTableAt
              split_ifs with hmlen
              · exact hhi_b m hm1 hmlen
              · -- m ≥ 27: use exact upper bound bSeq a m ≤ ((m+1)/m)^m - (m+1)/m
                have hub := upper_bound_exact ha (n := m + 1) (by omega)
                  (fun t ht => ih t (by omega) (by omega))
                simp only [Nat.add_sub_cancel] at hub
                refine le_trans hub ?_
                have hmp : 0 < m ^ m := Nat.pow_pos (by omega)
                have hceil := le_ceilDiv_cast
                  (scaleS * ((m + 1) ^ m - (m + 1) * m ^ (m - 1))) (m ^ m) hmp
                have hle_sub : (m + 1) * m ^ (m - 1) ≤ (m + 1) ^ m := by
                  have h1 : (m + 1) * m ^ (m - 1) ≤ (m + 1) * (m + 1) ^ (m - 1) :=
                    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ m) _)
                  rwa [← Nat.pow_succ', show (m - 1).succ = m by omega] at h1
                rw [Nat.cast_mul, Nat.cast_sub hle_sub, Nat.cast_mul, Nat.cast_pow,
                    Nat.cast_pow, Nat.cast_pow, Nat.cast_add, Nat.cast_one] at hceil
                have hdiv := div_le_div_of_nonneg_right hceil scaleS_pos.le
                refine le_trans (le_of_eq ?_) hdiv
                have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                have hexp : (m : ℝ) ^ m = (m : ℝ) * (m : ℝ) ^ (m - 1) := by
                  rw [← pow_succ', show (m - 1) + 1 = m by omega]
                rw [div_pow, Nat.cast_add, Nat.cast_one]
                field_simp [scaleS_pos.ne', hmR, pow_ne_zero (m - 1) hmR]
                rw [hexp]; ring)
            (by simpa [show 28 + (j - 27) = j + 1 by omega] using hzero (j - 27) (by omega))
          simpa using hstep

/-! ## Section 6: Analytic induction for `n ≥ 65` -/

lemma exp_one_gt_271828 : (2.71828 : ℝ) < Real.exp 1 := by
  linarith [Real.exp_one_gt_d9]

lemma exp_one_lt_271829 : Real.exp 1 < (2.71829 : ℝ) := by
  linarith [Real.exp_one_lt_d9]

lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hpos : 0 < 1 - x := by linarith
  rw [Real.exp_neg] at h1
  rw [le_div_iff₀ hpos]
  have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
  rw [mul_inv_cancel₀ (Real.exp_pos x).ne'] at this
  linarith

lemma one_sub_le_exp_sub_sq_div_two {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - t ≤ Real.exp (-t - t ^ 2 / 2) := by
  let f : ℝ → ℝ := fun x => (1 - x) * Real.exp (x + x ^ 2 / 2)
  have hf_deriv : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (-x ^ 2 * Real.exp (x + x ^ 2 / 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun y : ℝ => y + y ^ 2 / 2) (1 + x) x := by
      have hp : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have hdiv : HasDerivAt (fun y : ℝ => y ^ 2 / 2) ((2 * x) / 2) x := hp.div_const 2
      have hadd := (hasDerivAt_id x).add hdiv
      have heq : (1 : ℝ) + (2 * x) / 2 = 1 + x := by ring
      rw [← heq]; exact hadd
    have h3 : HasDerivAt (fun y : ℝ => Real.exp (y + y ^ 2 / 2))
        (Real.exp (x + x ^ 2 / 2) * (1 + x)) x := h2.exp
    have hmul := h1.mul h3
    have heq : (-1 : ℝ) * Real.exp (x + x ^ 2 / 2) + (1 - x) * (Real.exp (x + x ^ 2 / 2) * (1 + x)) =
        -x ^ 2 * Real.exp (x + x ^ 2 / 2) := by ring
    rw [← heq]; exact hmul
  have hanti : AntitoneOn f (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact fun x hx => (hf_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hf_deriv x (interior_subset hx)).deriv]
      have : 0 ≤ x ^ 2 * Real.exp (x + x ^ 2 / 2) := by positivity
      linarith
  have hle : f t ≤ f 0 := hanti ⟨le_rfl, zero_le_one⟩ ⟨ht0, ht1⟩ ht0
  simp only [f, sub_zero, zero_pow two_ne_zero, zero_div, add_zero, Real.exp_zero, mul_one] at hle
  rw [show -t - t ^ 2 / 2 = -(t + t ^ 2 / 2) by ring]
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-(t + t ^ 2 / 2))).le
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, one_mul] at hmul
  exact hmul

lemma j_div_N_pow_le_four {j N : ℕ} (hj4 : 4 ≤ j) (hjH : j ≤ N / 2) (hN : 16 ≤ N) :
    ((j : ℝ) / (N : ℝ)) ^ j ≤ (4 / (N : ℝ)) ^ 4 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_pow, div_pow, div_le_div_iff₀ (pow_pos hNpos j) (pow_pos hNpos 4)]
  -- Need j^j * N^4 ≤ 4^4 * N^j, i.e., j^j ≤ 256 * N^(j - 4)
  suffices hnat : j ^ j ≤ 4 ^ 4 * N ^ (j - 4) by
    have hR : (j : ℝ) ^ j ≤ (4 : ℝ) ^ 4 * (N : ℝ) ^ (j - 4) := by exact_mod_cast hnat
    have hmul := mul_le_mul_of_nonneg_right hR (pow_nonneg hNpos.le 4)
    refine le_trans hmul (le_of_eq ?_)
    rw [mul_assoc, ← pow_add, show j - 4 + 4 = j by omega]
  by_cases hj8 : j < 8
  · interval_cases j
    · norm_num
    · have : 5 ^ 5 ≤ 4 ^ 4 * 16 ^ 1 := by norm_num
      exact le_trans this (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN 1))
    · have : 6 ^ 6 ≤ 4 ^ 4 * 16 ^ 2 := by norm_num
      exact le_trans this (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN 2))
    · have : 7 ^ 7 ≤ 4 ^ 4 * 16 ^ 3 := by norm_num
      exact le_trans this (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN 3))
  · -- j ≥ 8: since N ≥ 2 * j, need j^4 ≤ 256 * 2^(j - 4)
    have h2j : 2 * j ≤ N := by omega
    have hpow_N : (2 * j) ^ (j - 4) ≤ N ^ (j - 4) := Nat.pow_le_pow_left h2j (j - 4)
    have hpow4_all : ∀ m : ℕ, 8 ≤ m → m ^ 4 ≤ 4 ^ 4 * 2 ^ (m - 4) := by
      intro m hm8
      induction m, hm8 using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        have hstep : (m + 1) ^ 4 ≤ 2 * m ^ 4 := by
          have hmZ : (8 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
          have hZ : ((m : ℤ) + 1) ^ 4 ≤ 2 * (m : ℤ) ^ 4 := by
            nlinarith [sq_nonneg ((m : ℤ) - 8), sq_nonneg ((m : ℤ) * (m : ℤ) - 64)]
          exact_mod_cast hZ
        calc (m + 1) ^ 4 ≤ 2 * m ^ 4 := hstep
          _ ≤ 2 * (4 ^ 4 * 2 ^ (m - 4)) := Nat.mul_le_mul_left 2 ih
          _ = 4 ^ 4 * 2 ^ (m + 1 - 4) := by
            rw [show m + 1 - 4 = (m - 4) + 1 by omega, pow_succ]; ring
    have hpow4 : j ^ 4 ≤ 4 ^ 4 * 2 ^ (j - 4) := hpow4_all j (by omega)
    calc j ^ j = j ^ 4 * j ^ (j - 4) := by rw [← pow_add, show 4 + (j - 4) = j by omega]
      _ ≤ (4 ^ 4 * 2 ^ (j - 4)) * j ^ (j - 4) := Nat.mul_le_mul_right _ hpow4
      _ = 4 ^ 4 * (2 * j) ^ (j - 4) := by rw [mul_pow]; ring
      _ ≤ 4 ^ 4 * N ^ (j - 4) := Nat.mul_le_mul_left _ hpow_N

lemma choose_div_pow_le_inv_fact (N s : ℕ) :
    ((N - 1).choose s : ℝ) / (N : ℝ) ^ s ≤ 1 / (s.factorial : ℝ) := by
  by_cases hN0 : N = 0
  · subst hN0
    cases s with
    | zero => simp
    | succ s => simp
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
    have hfac_pos : (0 : ℝ) < (s.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos s)
    rw [div_le_div_iff₀ (pow_pos hNpos s) hfac_pos, one_mul]
    have hnat : (N - 1).choose s * s.factorial ≤ N ^ s := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact le_trans (Nat.descFactorial_le_pow (N - 1) s) (Nat.pow_le_pow_left (Nat.sub_le N 1) s)
    exact_mod_cast hnat

lemma exp_neg_three_fourths_lt : Real.exp (-(3 / 4 : ℝ)) < (0.473 : ℝ) := by
  have h4 : (Real.exp (-(3 / 4 : ℝ))) ^ 4 < (0.473 : ℝ) ^ 4 := by
    rw [← Real.exp_nat_mul]
    have h3 : (4 : ℕ) * (-(3 / 4 : ℝ)) = -((3 : ℕ) * (1 : ℝ)) := by norm_num
    rw [h3, Real.exp_neg, Real.exp_nat_mul]
    have he := exp_one_gt_271828
    have hpow : (2.71828 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    have hinv : ((Real.exp 1) ^ 3)⁻¹ < ((2.71828 : ℝ) ^ 3)⁻¹ :=
      inv_strictAnti₀ (by positivity) hpow
    linarith [show ((2.71828 : ℝ) ^ 3)⁻¹ < (0.473 : ℝ) ^ 4 by norm_num]
  by_contra h
  push Not at h
  have := pow_le_pow_left₀ (by norm_num) h 4
  linarith

lemma pow_sub_pow_le_mul {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (m : ℕ) :
    x ^ m - y ^ m ≤ (m : ℝ) * (x - y) * x ^ (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      have hx : 0 ≤ x := le_trans hy hxy
      simp only [Nat.add_sub_cancel] at ih ⊢
      have h1 : x ^ (m + 2) - y ^ (m + 2) =
          (x - y) * x ^ (m + 1) + y * (x ^ (m + 1) - y ^ (m + 1)) := by ring
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_left ih hy
      have hstep : y * x ^ m ≤ x ^ (m + 1) := by
        rw [pow_succ']; exact mul_le_mul_of_nonneg_right hxy (pow_nonneg hx m)
      have h3 : y * ((m + 1 : ℕ) * (x - y) * x ^ m) ≤ (m + 1 : ℕ) * (x - y) * x ^ (m + 1) := by
        have hfac : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (x - y) :=
          mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hxy)
        calc y * (((m + 1 : ℕ) : ℝ) * (x - y) * x ^ m)
            = (((m + 1 : ℕ) : ℝ) * (x - y)) * (y * x ^ m) := by ring
          _ ≤ (((m + 1 : ℕ) : ℝ) * (x - y)) * x ^ (m + 1) := mul_le_mul_of_nonneg_left hstep hfac
          _ = ((m + 1 : ℕ) : ℝ) * (x - y) * x ^ (m + 1) := by ring
      push_cast at h2 h3 ⊢
      linarith

lemma geom_sum_tail_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (a b : ℕ) :
    ∑ k ∈ Finset.Icc a b, r ^ k ≤ r ^ a / (1 - r) := by
  by_cases hab : a ≤ b
  · have heq : Finset.Icc a b = (Finset.range (b + 1 - a)).map ⟨fun i => a + i, add_right_injective a⟩ := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨k - a, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩; omega
    rw [heq, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, pow_add, ← Finset.mul_sum]
    rw [geom_sum_eq hr1.ne]
    have hden : 0 < 1 - r := by linarith
    have hnum : (r ^ (b + 1 - a) - 1) / (r - 1) = (1 - r ^ (b + 1 - a)) / (1 - r) := by
      field_simp [hden.ne', (sub_ne_zero.mpr hr1.ne)]
      ring
    rw [hnum, mul_div_assoc']
    apply div_le_div_of_nonneg_right _ hden.le
    nlinarith [pow_nonneg hr0 a, pow_nonneg hr0 (b + 1 - a)]
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    exact div_nonneg (pow_nonneg hr0 a) (by linarith)

lemma nat_mul_three_fourths_pow_le {N : ℕ} (hN : 65 ≤ N) :
    (N : ℝ) * (3 / 4 : ℝ) ^ (N / 2) ≤ (65 : ℝ) * (3 / 4 : ℝ) ^ 32 := by
  have hk : 32 ≤ N / 2 := by omega
  have hNle : (N : ℝ) ≤ 2 * ((N / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (show N ≤ 2 * (N / 2) + 1 by omega)
  have hmono : ∀ k : ℕ, 32 ≤ k → (2 * (k : ℝ) + 1) * (3 / 4 : ℝ) ^ k ≤ 65 * (3 / 4 : ℝ) ^ 32 := by
    intro k hk32
    induction k, hk32 using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have hstep : (2 * ((m + 1 : ℕ) : ℝ) + 1) * (3 / 4 : ℝ) ≤ 2 * (m : ℝ) + 1 := by
        push_cast
        have hmR : (32 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      calc (2 * ((m + 1 : ℕ) : ℝ) + 1) * (3 / 4 : ℝ) ^ (m + 1)
          = ((2 * ((m + 1 : ℕ) : ℝ) + 1) * (3 / 4 : ℝ)) * (3 / 4 : ℝ) ^ m := by rw [pow_succ]; ring
        _ ≤ (2 * (m : ℝ) + 1) * (3 / 4 : ℝ) ^ m := mul_le_mul_of_nonneg_right hstep (by positivity)
        _ ≤ 65 * (3 / 4 : ℝ) ^ 32 := ih
  exact le_trans (mul_le_mul_of_nonneg_right hNle (by positivity)) (hmono (N / 2) hk)

lemma Ssmall_bound {a : ℕ → ℝ} (ha : IsA375457 a) {N : ℕ} (hN : 16 ≤ N)
    (hnn : ∀ j < N - 1, 0 ≤ a j) (hb : ∀ j, 1 ≤ j → j < N - 1 → bSeq a j ≤ Real.exp 1 - 1) :
    (Psmall a N).eval 1 ≤ 2 / (N : ℝ) ^ 2 + 231 / (N : ℝ) ^ 3 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hev : (Psmall a N).eval 1 = ∑ j ∈ Finset.Icc 2 (N / 2), a j / (N : ℝ) ^ j := by
    simp [Psmall, eval_finsetSum]
  rw [hev]
  have hsplit : Finset.Icc 2 (N / 2) = insert 2 (insert 3 (Finset.Icc 4 (N / 2))) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  rw [a_two_eq_two ha, a_three_eq_eleven ha]
  have htail : ∑ j ∈ Finset.Icc 4 (N / 2), a j / (N : ℝ) ^ j ≤ 220 / (N : ℝ) ^ 3 := by
    have hM : Real.exp 1 - 1 ≤ (1.71829 : ℝ) := by linarith [exp_one_lt_271829]
    have hterm : ∀ j ∈ Finset.Icc 4 (N / 2), a j / (N : ℝ) ^ j ≤ (1.71829 : ℝ) * (4 / (N : ℝ)) ^ 4 := by
      intro j hj
      have hj4 : 4 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjH : j ≤ N / 2 := (Finset.mem_Icc.mp hj).2
      have haj : a j / (N : ℝ) ^ j = bSeq a j * ((j : ℝ) / (N : ℝ)) ^ j := by
        unfold bSeq; rw [div_pow]; field_simp [pow_ne_zero j (Nat.cast_ne_zero.mpr (by omega : j ≠ 0) : (j : ℝ) ≠ 0)]
      rw [haj]
      have hbj : bSeq a j ≤ 1.71829 := le_trans (hb j (by omega) (by omega)) hM
      have hbj_nn : 0 ≤ bSeq a j := div_nonneg (hnn j (by omega)) (by positivity)
      exact mul_le_mul hbj (j_div_N_pow_le_four hj4 hjH hN) (by positivity) (by norm_num)
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hcard : ((Finset.Icc 4 (N / 2)).card : ℝ) ≤ (N : ℝ) / 2 := by
      have : (Finset.Icc 4 (N / 2)).card ≤ N / 2 := by rw [Nat.card_Icc]; omega
      have h1 : ((Finset.Icc 4 (N / 2)).card : ℝ) ≤ ((N / 2 : ℕ) : ℝ) := by exact_mod_cast this
      exact le_trans h1 (nat_div_cast_le N 2)
    calc ∑ j ∈ Finset.Icc 4 (N / 2), a j / (N : ℝ) ^ j
        ≤ ((Finset.Icc 4 (N / 2)).card : ℝ) * ((1.71829 : ℝ) * (4 / (N : ℝ)) ^ 4) := hsum
      _ ≤ ((N : ℝ) / 2) * ((1.71829 : ℝ) * (4 / (N : ℝ)) ^ 4) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (1.71829 * 128 : ℝ) / (N : ℝ) ^ 3 := by field_simp [hNpos.ne']; norm_num
      _ ≤ 220 / (N : ℝ) ^ 3 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  linarith [show (11 : ℝ) / (N : ℝ) ^ 3 + 220 / (N : ℝ) ^ 3 = 231 / (N : ℝ) ^ 3 by ring]

private lemma analytic_head_num_le :
    ∑ r ∈ Finset.Icc 1 6,
      (1.71829 : ℝ) *
        (((2.71828 : ℝ) ^ (r + 1))⁻¹ /
          (1 - (((r + 1 : ℕ) : ℝ) ^ 2 / (2 * 65) + ((r + 1 : ℕ) : ℝ) ^ 3 / (2 * 65 ^ 2)))) *
        ((∑ s ∈ Finset.range (r + 1), (1 : ℝ) / (s.factorial : ℝ)) +
          if 2 ≤ r then (0.255 : ℝ) else 0) ≤ 0.910 := by
  have hIcc6 : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
  rw [hIcc6]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add]
  norm_num [Nat.factorial]

private lemma analytic_tail_num_le :
    (1.71829 * 2.973 : ℝ) *
      ((0.473 : ℝ) ^ 8 / (1 - 0.473) + (65 / 2 : ℝ) * (3 / 4 : ℝ) ^ 32) ≤ 0.042 := by
  norm_num

set_option maxHeartbeats 600000 in
lemma analytic_step_ge_65 {a : ℕ → ℝ} (ha : IsA375457 a) {N : ℕ} (hN : 65 ≤ N)
    (hnn : ∀ j < N - 1, 0 ≤ a j) (hb : ∀ j, 1 ≤ j → j < N - 1 → bSeq a j ≤ Real.exp 1 - 1) :
    0 ≤ a (N - 1) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN65 : (65 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have he_lo := exp_one_gt_271828
  have he_hi := exp_one_lt_271829
  have hM : Real.exp 1 - 1 ≤ (1.71829 : ℝ) := by linarith
  have hPsm_nn : PolyNonneg (Psmall a N) := polyNonneg_sum _ _ fun j hj => by
    exact polyNonneg_mul (polyNonneg_C (div_nonneg (hnn j (by have := (Finset.mem_Icc.mp hj).2; omega))
      (pow_nonneg hNpos.le j))) (polyNonneg_X_pow j)
  have hB_nn : PolyNonneg (Bpoly N) :=
    polyNonneg_add polyNonneg_one (polyNonneg_mul (polyNonneg_C (by positivity)) polyNonneg_X)
  have hQ_nn : PolyNonneg (Qpoly a N) := polyNonneg_add hB_nn hPsm_nn
  have hB_le_Q : PolyLe (Bpoly N) (Qpoly a N) := fun k => by
    change (Bpoly N).coeff k ≤ (Bpoly N + Psmall a N).coeff k
    rw [coeff_add]; linarith [hPsm_nn k]
  -- Bound Ssm and exp(1 + N * Ssm)
  have hSsm := Ssmall_bound ha (by omega) hnn hb
  have hSsm_nn : 0 ≤ (Psmall a N).eval 1 := by
    have := sum_coeff_le_eval_one hPsm_nn 0; simpa using this
  have hNSsm : (N : ℝ) * (Psmall a N).eval 1 ≤ 2 / (N : ℝ) + 231 / (N : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hSsm hNpos.le
    refine le_trans this (le_of_eq ?_); field_simp [hNpos.ne']
  have hNSsm_num : (N : ℝ) * (Psmall a N).eval 1 ≤ (0.0855 : ℝ) := by
    have h1 : 2 / (N : ℝ) ≤ 2 / 65 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN65
    have h2 : 231 / (N : ℝ) ^ 2 ≤ 231 / 65 ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) hN65 2)
    linarith [show (2 : ℝ) / 65 + 231 / 65 ^ 2 ≤ 0.0855 by norm_num]
  have hQ1_eq : (Qpoly a N).eval 1 = 1 + 1 / (N : ℝ) + (Psmall a N).eval 1 := by simp [Qpoly, Bpoly]
  have hQ1_pow_le : ∀ m ≤ N, ((Qpoly a N).eval 1) ^ m ≤ (2.973 : ℝ) := by
    intro m hm
    have h1 : (Qpoly a N).eval 1 ≤ Real.exp (1 / (N : ℝ) + (Psmall a N).eval 1) := by
      rw [hQ1_eq]; linarith [Real.add_one_le_exp (1 / (N : ℝ) + (Psmall a N).eval 1)]
    have hQ1_ge1 : 1 ≤ (Qpoly a N).eval 1 := by rw [hQ1_eq]; linarith [div_nonneg zero_le_one hNpos.le]
    calc ((Qpoly a N).eval 1) ^ m
        ≤ ((Qpoly a N).eval 1) ^ N := pow_le_pow_right₀ hQ1_ge1 hm
      _ ≤ (Real.exp (1 / (N : ℝ) + (Psmall a N).eval 1)) ^ N :=
          pow_le_pow_left₀ (by linarith) h1 N
      _ = Real.exp (1 + (N : ℝ) * (Psmall a N).eval 1) := by
          rw [← Real.exp_nat_mul]; congr 1; field_simp [hNpos.ne']
      _ = Real.exp 1 * Real.exp ((N : ℝ) * (Psmall a N).eval 1) := Real.exp_add _ _
      _ ≤ 2.71829 * (1 / (1 - 0.0855)) := by
          have hexp2 : Real.exp ((N : ℝ) * (Psmall a N).eval 1) ≤ 1 / (1 - 0.0855) :=
            le_trans (Real.exp_le_exp.mpr hNSsm_num) (exp_le_inv_one_sub (by norm_num))
          exact mul_le_mul he_hi.le hexp2 (Real.exp_pos _).le (by norm_num)
      _ ≤ 2.973 := by norm_num
  -- Term 1 bound: ≤ 2.973 / 65 ≤ 0.0458
  have ht1 : (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, ((Qpoly a N) ^ N).coeff k ≤ 0.0458 := by
    have h1 := sum_coeff_le_eval_one (polyNonneg_pow hQ_nn N) N
    rw [eval_pow] at h1
    have h2 : (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, ((Qpoly a N) ^ N).coeff k ≤ 2.973 / (N : ℝ) := by
      have := mul_le_mul_of_nonneg_left (le_trans h1 (hQ1_pow_le N le_rfl)) (div_nonneg zero_le_one hNpos.le)
      linarith [show (1 / (N : ℝ)) * 2.973 = 2.973 / (N : ℝ) by ring]
    have h3 : 2.973 / (N : ℝ) ≤ 2.973 / 65 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN65
    linarith [show (2.973 : ℝ) / 65 ≤ 0.0458 by norm_num]
  -- Diff bound: (Q1^(N-1) - B1^(N-1)) ≤ 0.255
  have hdiff : ((Qpoly a N).eval 1) ^ (N - 1) - ((Bpoly N).eval 1) ^ (N - 1) ≤ (0.255 : ℝ) := by
    have hB1_nn : 0 ≤ (Bpoly N).eval 1 := by simp [Bpoly]; positivity
    have hBQ : (Bpoly N).eval 1 ≤ (Qpoly a N).eval 1 := by simp [Qpoly, Bpoly]; linarith
    have hsub := pow_sub_pow_le_mul hB1_nn hBQ (N - 1)
    have hdiff_eval : (Qpoly a N).eval 1 - (Bpoly N).eval 1 = (Psmall a N).eval 1 := by
      simp [Qpoly, Bpoly]
    rw [hdiff_eval] at hsub
    have hN1_le : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
    have h1 : ((N - 1 : ℕ) : ℝ) * (Psmall a N).eval 1 ≤ 0.0855 :=
      le_trans (mul_le_mul_of_nonneg_right hN1_le hSsm_nn) hNSsm_num
    have h2 := hQ1_pow_le (N - 2) (by omega)
    have h3 := mul_le_mul h1 h2 (pow_nonneg (by rw [hQ1_eq]; positivity) _) (by norm_num)
    refine le_trans hsub (le_trans ?_ (by norm_num : (0.0855 : ℝ) * 2.973 ≤ 0.255))
    simpa [show N - 1 - 1 = N - 2 by omega] using h3
  -- Bound (j / N)^j for j = N - 1 - r
  have hfac_small_r : ∀ r : ℕ, 1 ≤ r → r ≤ 6 →
      (((N - 1 - r : ℕ) : ℝ) / (N : ℝ)) ^ (N - 1 - r) ≤
        ((2.71828 : ℝ) ^ (r + 1))⁻¹ /
          (1 - (((r + 1 : ℕ) : ℝ) ^ 2 / (2 * 65) + ((r + 1 : ℕ) : ℝ) ^ 3 / (2 * 65 ^ 2))) := by
    intro r hr1 hr6
    set x := r + 1
    have hx_le : x ≤ 7 := by omega
    have hxN : (x : ℝ) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hNpos]; exact_mod_cast (show x ≤ N by omega)
    have h1sub : ((N - 1 - r : ℕ) : ℝ) / (N : ℝ) = 1 - (x : ℝ) / (N : ℝ) := by
      have : ((N - 1 - r : ℕ) : ℝ) = (N : ℝ) - (x : ℝ) := by
        have hnat : (N - 1 - r) + x = N := by omega
        have hR : ((N - 1 - r : ℕ) : ℝ) + (x : ℝ) = (N : ℝ) := by exact_mod_cast hnat
        linarith
      rw [this, sub_div, div_self hNpos.ne']
    rw [h1sub]
    have hstep := one_sub_le_exp_sub_sq_div_two (t := (x : ℝ) / (N : ℝ)) (by positivity) hxN
    have hpow := pow_le_pow_left₀ (by linarith) hstep (N - 1 - r)
    rw [← Real.exp_nat_mul] at hpow
    have hexp_eq : ((N - 1 - r : ℕ) : ℝ) * (-((x : ℝ) / (N : ℝ)) - ((x : ℝ) / (N : ℝ)) ^ 2 / 2) =
        -(x : ℝ) + ((x : ℝ) ^ 2 / (2 * (N : ℝ)) + (x : ℝ) ^ 3 / (2 * (N : ℝ) ^ 2)) := by
      have hR : ((N - 1 - r : ℕ) : ℝ) = (N : ℝ) - (x : ℝ) := by
        have hnat : (N - 1 - r) + x = N := by omega
        have : ((N - 1 - r : ℕ) : ℝ) + (x : ℝ) = (N : ℝ) := by exact_mod_cast hnat
        linarith
      rw [hR]; field_simp [hNpos.ne']; ring
    rw [hexp_eq, Real.exp_add] at hpow
    have hA : Real.exp (-(x : ℝ)) ≤ ((2.71828 : ℝ) ^ x)⁻¹ := by
      rw [Real.exp_neg, show (x : ℝ) = (x : ℕ) * 1 by ring, Real.exp_nat_mul]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) he_lo.le x)
    have herr_le : (x : ℝ) ^ 2 / (2 * (N : ℝ)) + (x : ℝ) ^ 3 / (2 * (N : ℝ) ^ 2) ≤
        (x : ℝ) ^ 2 / (2 * 65) + (x : ℝ) ^ 3 / (2 * 65 ^ 2) := by
      have h1 : (x : ℝ) ^ 2 / (2 * (N : ℝ)) ≤ (x : ℝ) ^ 2 / (2 * 65) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      have h2 : (x : ℝ) ^ 3 / (2 * (N : ℝ) ^ 2) ≤ (x : ℝ) ^ 3 / (2 * 65 ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num)
          (by nlinarith [pow_le_pow_left₀ (by norm_num) hN65 2])
      linarith
    have herr_lt1 : (x : ℝ) ^ 2 / (2 * 65) + (x : ℝ) ^ 3 / (2 * 65 ^ 2) < 1 := by
      have hxR : (x : ℝ) ≤ 7 := by exact_mod_cast hx_le
      nlinarith [sq_nonneg ((x : ℝ) - 7), pow_le_pow_left₀ (Nat.cast_nonneg x) hxR 2,
                 pow_le_pow_left₀ (Nat.cast_nonneg x) hxR 3]
    have hB : Real.exp ((x : ℝ) ^ 2 / (2 * (N : ℝ)) + (x : ℝ) ^ 3 / (2 * (N : ℝ) ^ 2)) ≤
        1 / (1 - ((x : ℝ) ^ 2 / (2 * 65) + (x : ℝ) ^ 3 / (2 * 65 ^ 2))) :=
      le_trans (Real.exp_le_exp.mpr herr_le) (exp_le_inv_one_sub herr_lt1)
    have hmul := mul_le_mul hA hB (Real.exp_pos _).le (by positivity)
    exact le_trans hpow (by simpa [div_eq_mul_inv] using hmul)
  -- Reindex the big sum by r = N - 1 - j ∈ [1, N - 2 - N/2]
  have hbig_reindex :
      ∑ j ∈ Finset.Icc (N / 2 + 1) (N - 2),
        (a j / (N : ℝ) ^ j) * ∑ s ∈ Finset.range (N - j), ((Qpoly a N) ^ (N - 1)).coeff s =
      ∑ r ∈ Finset.Icc 1 (N - 2 - N / 2),
        bSeq a (N - 1 - r) * (((N - 1 - r : ℕ) : ℝ) / (N : ℝ)) ^ (N - 1 - r) *
          ∑ s ∈ Finset.range (r + 1), ((Qpoly a N) ^ (N - 1)).coeff s := by
    refine Finset.sum_bij (fun j _ => N - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hr2 : r ≤ N - 2 - N / 2 := (Finset.mem_Icc.mp hr).2
      refine ⟨N - 1 - r, ?_, by omega⟩
      simp only [Finset.mem_Icc]; omega
    · intro j hj
      have hjN : j ≤ N - 2 := (Finset.mem_Icc.mp hj).2
      have hj1 : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
      rw [show N - 1 - (N - 1 - j) = j by omega, show N - 1 - j + 1 = N - j by omega]
      congr 1; unfold bSeq; rw [div_pow]
      field_simp [pow_ne_zero j (Nat.cast_ne_zero.mpr (by omega : j ≠ 0) : (j : ℝ) ≠ 0)]
  -- Bound each term for r = 1..6 and tail r ≥ 7
  have hsum_big_le :
      ∑ r ∈ Finset.Icc 1 (N - 2 - N / 2),
        bSeq a (N - 1 - r) * (((N - 1 - r : ℕ) : ℝ) / (N : ℝ)) ^ (N - 1 - r) *
          ∑ s ∈ Finset.range (r + 1), ((Qpoly a N) ^ (N - 1)).coeff s ≤ 0.952 := by
    have hsplit : Finset.Icc 1 (N - 2 - N / 2) =
        Finset.Icc 1 6 ∪ Finset.Icc 7 (N - 2 - N / 2) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 6) (Finset.Icc 7 (N - 2 - N / 2)) := by
      rw [Finset.disjoint_left]; intro r hr1 hr2
      simp only [Finset.mem_Icc] at hr1 hr2; omega
    rw [hsplit, Finset.sum_union hdisj]
    -- Head: r = 1..6
    have hhead : ∑ r ∈ Finset.Icc 1 6,
        bSeq a (N - 1 - r) * (((N - 1 - r : ℕ) : ℝ) / (N : ℝ)) ^ (N - 1 - r) *
          ∑ s ∈ Finset.range (r + 1), ((Qpoly a N) ^ (N - 1)).coeff s ≤ 0.910 := by
      have hterm : ∀ r ∈ Finset.Icc 1 6,
          bSeq a (N - 1 - r) * (((N - 1 - r : ℕ) : ℝ) / (N : ℝ)) ^ (N - 1 - r) *
            ∑ s ∈ Finset.range (r + 1), ((Qpoly a N) ^ (N - 1)).coeff s ≤
          (1.71829 : ℝ) *
            (((2.71828 : ℝ) ^ (r + 1))⁻¹ /
              (1 - (((r + 1 : ℕ) : ℝ) ^ 2 / (2 * 65) + ((r + 1 : ℕ) : ℝ) ^ 3 / (2 * 65 ^ 2)))) *
            ((∑ s ∈ Finset.range (r + 1), (1 : ℝ) / (s.factorial : ℝ)) +
              if 2 ≤ r then (0.255 : ℝ) else 0) := by
        intro r hr
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hr6 : r ≤ 6 := (Finset.mem_Icc.mp hr).2
        have hbj : bSeq a (N - 1 - r) ≤ 1.71829 :=
          le_trans (hb (N - 1 - r) (by omega) (by omega)) hM
        have hbj_nn : 0 ≤ bSeq a (N - 1 - r) := div_nonneg (hnn _ (by omega)) (by positivity)
        have hf := hfac_small_r r hr1 hr6
        have hinner : ∑ s ∈ Finset.range (r + 1), ((Qpoly a N) ^ (N - 1)).coeff s ≤
            (∑ s ∈ Finset.range (r + 1), (1 : ℝ) / (s.factorial : ℝ)) +
              if 2 ≤ r then (0.255 : ℝ) else 0 := by
          have hBsum : ∑ s ∈ Finset.range (r + 1), ((Bpoly N) ^ (N - 1)).coeff s ≤
              ∑ s ∈ Finset.range (r + 1), (1 : ℝ) / (s.factorial : ℝ) :=
            Finset.sum_le_sum fun s _ => by rw [Bpoly_pow_coeff]; exact choose_div_pow_le_inv_fact N s
          by_cases hr2 : 2 ≤ r
          · rw [if_pos hr2]
            have hsub := sum_coeff_sub_le_eval_one (polyLe_pow hB_nn hB_le_Q (N - 1)) (r + 1)
            rw [Finset.sum_sub_distrib, eval_pow, eval_pow] at hsub
            linarith
          · rw [if_neg hr2, add_zero]
            have heq : ∑ s ∈ Finset.range (r + 1), ((Qpoly a N) ^ (N - 1)).coeff s =
                ∑ s ∈ Finset.range (r + 1), ((Bpoly N) ^ (N - 1)).coeff s :=
              Finset.sum_congr rfl fun s hs =>
                Qpoly_pow_coeff_eq_Bpoly_pow_of_lt_two a N (N - 1) s
                  (by have := Finset.mem_range.mp hs; omega)
            rw [heq]; exact hBsum
        have hQnn : 0 ≤ ∑ s ∈ Finset.range (r + 1), ((Qpoly a N) ^ (N - 1)).coeff s :=
          Finset.sum_nonneg fun s _ => polyNonneg_pow hQ_nn (N - 1) s
        have hden_pos : 0 < 1 - (((r + 1 : ℕ) : ℝ) ^ 2 / (2 * 65) + ((r + 1 : ℕ) : ℝ) ^ 3 / (2 * 65 ^ 2)) := by
          interval_cases r <;> norm_num
        have hprod1 : bSeq a (N - 1 - r) * (((N - 1 - r : ℕ) : ℝ) / (N : ℝ)) ^ (N - 1 - r) ≤
            1.71829 * (((2.71828 : ℝ) ^ (r + 1))⁻¹ /
              (1 - (((r + 1 : ℕ) : ℝ) ^ 2 / (2 * 65) + ((r + 1 : ℕ) : ℝ) ^ 3 / (2 * 65 ^ 2)))) :=
          mul_le_mul hbj hf (by positivity) (by norm_num)
        exact mul_le_mul hprod1 hinner hQnn (by positivity)
      exact le_trans (Finset.sum_le_sum hterm) analytic_head_num_le
    -- Tail: r ≥ 7, split at N - 1 - r ≥ 3*N/4 vs < 3*N/4
    have htail : ∑ r ∈ Finset.Icc 7 (N - 2 - N / 2),
        bSeq a (N - 1 - r) * (((N - 1 - r : ℕ) : ℝ) / (N : ℝ)) ^ (N - 1 - r) *
          ∑ s ∈ Finset.range (r + 1), ((Qpoly a N) ^ (N - 1)).coeff s ≤ 0.042 := by
      -- Bound inner sum by Q1^(N-1) ≤ 2.973, and bSeq ≤ 1.71829
      have hterm1 : ∀ r ∈ Finset.Icc 7 (N - 2 - N / 2),
          bSeq a (N - 1 - r) * (((N - 1 - r : ℕ) : ℝ) / (N : ℝ)) ^ (N - 1 - r) *
            ∑ s ∈ Finset.range (r + 1), ((Qpoly a N) ^ (N - 1)).coeff s ≤
          (1.71829 * 2.973 : ℝ) * (((N - 1 - r : ℕ) : ℝ) / (N : ℝ)) ^ (N - 1 - r) := by
        intro r hr
        have hr1 : 7 ≤ r := (Finset.mem_Icc.mp hr).1
        have hr2 : r ≤ N - 2 - N / 2 := (Finset.mem_Icc.mp hr).2
        have hbj : bSeq a (N - 1 - r) ≤ 1.71829 :=
          le_trans (hb (N - 1 - r) (by omega) (by omega)) hM
        have hQsum : ∑ s ∈ Finset.range (r + 1), ((Qpoly a N) ^ (N - 1)).coeff s ≤ 2.973 := by
          have := sum_coeff_le_eval_one (polyNonneg_pow hQ_nn (N - 1)) (r + 1)
          rw [eval_pow] at this
          exact le_trans this (hQ1_pow_le (N - 1) (by omega))
        have hQsum_nn : 0 ≤ ∑ s ∈ Finset.range (r + 1), ((Qpoly a N) ^ (N - 1)).coeff s :=
          Finset.sum_nonneg fun s _ => polyNonneg_pow hQ_nn (N - 1) s
        have hfac_nn : 0 ≤ (((N - 1 - r : ℕ) : ℝ) / (N : ℝ)) ^ (N - 1 - r) := by positivity
        have hbj_nn : 0 ≤ bSeq a (N - 1 - r) := div_nonneg (hnn _ (by omega)) (by positivity)
        calc bSeq a (N - 1 - r) * (((N - 1 - r : ℕ) : ℝ) / (N : ℝ)) ^ (N - 1 - r) *
              ∑ s ∈ Finset.range (r + 1), ((Qpoly a N) ^ (N - 1)).coeff s
            ≤ (1.71829 * (((N - 1 - r : ℕ) : ℝ) / (N : ℝ)) ^ (N - 1 - r)) * 2.973 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hbj hfac_nn) hQsum hQsum_nn (by positivity)
          _ = (1.71829 * 2.973 : ℝ) * (((N - 1 - r : ℕ) : ℝ) / (N : ℝ)) ^ (N - 1 - r) := by ring
      have hsum1 := Finset.sum_le_sum hterm1
      rw [← Finset.mul_sum] at hsum1
      -- Split Icc 7 (N - 2 - N/2) into r + 1 ≤ N / 4 (so j/N ≥ 3/4) vs r + 1 > N / 4 (so j/N < 3/4)
      have hfac_bound : ∀ r ∈ Finset.Icc 7 (N - 2 - N / 2),
          (((N - 1 - r : ℕ) : ℝ) / (N : ℝ)) ^ (N - 1 - r) ≤
          (0.473 : ℝ) ^ (r + 1) + (3 / 4 : ℝ) ^ (N / 2) := by
        intro r hr
        have hr2 : r ≤ N - 2 - N / 2 := (Finset.mem_Icc.mp hr).2
        set j := N - 1 - r
        by_cases hj34 : (3 : ℝ) / 4 ≤ (j : ℝ) / (N : ℝ)
        · -- j / N ≥ 3/4: (1 - (r+1)/N)^j ≤ exp(-(r+1)*j/N) ≤ exp(-3/4 * (r+1)) ≤ 0.473^(r+1)
          have h1 : (j : ℝ) / (N : ℝ) = 1 - ((r + 1 : ℕ) : ℝ) / (N : ℝ) := by
            have hR : (j : ℝ) + ((r + 1 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast (show j + (r + 1) = N by omega)
            rw [show (j : ℝ) = (N : ℝ) - ((r + 1 : ℕ) : ℝ) by linarith, sub_div, div_self hNpos.ne']
          have h2 : ((j : ℝ) / (N : ℝ)) ^ j ≤ Real.exp (-(((r + 1 : ℕ) : ℝ) * ((j : ℝ) / (N : ℝ)))) := by
            have hle : (j : ℝ) / (N : ℝ) ≤ Real.exp (-(((r + 1 : ℕ) : ℝ) / (N : ℝ))) := by
              rw [h1]; linarith [Real.add_one_le_exp (-(((r + 1 : ℕ) : ℝ) / (N : ℝ)))]
            have hp := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg j) hNpos.le) hle j
            rw [← Real.exp_nat_mul] at hp
            refine le_trans hp (le_of_eq ?_); congr 1; ring
          have h3 : Real.exp (-(((r + 1 : ℕ) : ℝ) * ((j : ℝ) / (N : ℝ)))) ≤ (0.473 : ℝ) ^ (r + 1) := by
            have hle : -(((r + 1 : ℕ) : ℝ) * ((j : ℝ) / (N : ℝ))) ≤ ((r + 1 : ℕ) : ℝ) * (-(3 / 4 : ℝ)) := by
              nlinarith [Nat.cast_nonneg (α := ℝ) (r + 1)]
            calc Real.exp (-(((r + 1 : ℕ) : ℝ) * ((j : ℝ) / (N : ℝ))))
                ≤ Real.exp (((r + 1 : ℕ) : ℝ) * (-(3 / 4 : ℝ))) := Real.exp_le_exp.mpr hle
              _ = (Real.exp (-(3 / 4 : ℝ))) ^ (r + 1) := Real.exp_nat_mul _ _
              _ ≤ (0.473 : ℝ) ^ (r + 1) :=
                  pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_three_fourths_lt.le _
          linarith [pow_nonneg (show (0 : ℝ) ≤ 3 / 4 by norm_num) (N / 2)]
        · -- j / N < 3/4 and j ≥ N / 2: (j/N)^j ≤ (3/4)^j ≤ (3/4)^(N/2)
          push Not at hj34
          have hj_ge : N / 2 ≤ j := by omega
          have h1 : ((j : ℝ) / (N : ℝ)) ^ j ≤ (3 / 4 : ℝ) ^ j :=
            pow_le_pow_left₀ (by positivity) hj34.le j
          have h2 : (3 / 4 : ℝ) ^ j ≤ (3 / 4 : ℝ) ^ (N / 2) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hj_ge
          linarith [pow_nonneg (show (0 : ℝ) ≤ 0.473 by norm_num) (r + 1)]
      have hsum2 : ∑ r ∈ Finset.Icc 7 (N - 2 - N / 2),
            (((N - 1 - r : ℕ) : ℝ) / (N : ℝ)) ^ (N - 1 - r) ≤
          (0.473 : ℝ) ^ 8 / (1 - 0.473) + ((N : ℝ) / 2) * (3 / 4 : ℝ) ^ (N / 2) := by
        have h1 := Finset.sum_le_sum hfac_bound
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1
        have hgeom : ∑ r ∈ Finset.Icc 7 (N - 2 - N / 2), (0.473 : ℝ) ^ (r + 1) ≤
            (0.473 : ℝ) ^ 8 / (1 - 0.473) := by
          have hrew : ∑ r ∈ Finset.Icc 7 (N - 2 - N / 2), (0.473 : ℝ) ^ (r + 1) =
              ∑ k ∈ Finset.Icc 8 (N - 1 - N / 2), (0.473 : ℝ) ^ k := by
            refine Finset.sum_bij (fun r _ => r + 1) ?_ ?_ ?_ ?_
            · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
            · intro r₁ _ r₂ _ h; omega
            · intro k hk
              have hk1 : 8 ≤ k := (Finset.mem_Icc.mp hk).1
              have hk2 : k ≤ N - 1 - N / 2 := (Finset.mem_Icc.mp hk).2
              refine ⟨k - 1, ?_, by omega⟩
              simp only [Finset.mem_Icc]; omega
            · intro _ _; rfl
          rw [hrew]
          exact geom_sum_tail_le (by norm_num) (by norm_num) 8 (N - 1 - N / 2)
        have hcard : ((Finset.Icc 7 (N - 2 - N / 2)).card : ℝ) ≤ (N : ℝ) / 2 := by
          have : (Finset.Icc 7 (N - 2 - N / 2)).card ≤ N / 2 := by simp; omega
          exact le_trans (by exact_mod_cast this) (nat_div_cast_le N 2)
        have h2 := mul_le_mul_of_nonneg_right hcard (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (N / 2))
        linarith
      have h34 := nat_mul_three_fourths_pow_le hN
      have htail_num : (0.473 : ℝ) ^ 8 / (1 - 0.473) + ((N : ℝ) / 2) * (3 / 4 : ℝ) ^ (N / 2) ≤
          (0.473 : ℝ) ^ 8 / (1 - 0.473) + (65 / 2 : ℝ) * (3 / 4 : ℝ) ^ 32 := by linarith
      exact le_trans hsum1 (le_trans (mul_le_mul_of_nonneg_left (le_trans hsum2 htail_num) (by norm_num))
        analytic_tail_num_le)
    linarith
  have htot : (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, ((Pprev a N) ^ N).coeff k ≤ 1 := by
    rw [split_Pprev_identity ha (by omega), hbig_reindex]
    linarith
  have hrec := recurrence_eq ha (by omega : 2 ≤ N)
  have hdiv_nn : 0 ≤ a (N - 1) / (N : ℝ) ^ (N - 1) := by linarith
  have hpow_pos : (0 : ℝ) < (N : ℝ) ^ (N - 1) := pow_pos hNpos (N - 1)
  exact (div_nonneg_iff.mp hdiv_nn).resolve_right (fun h => not_lt.mpr h.2 hpow_pos) |>.1

theorem all_nonneg_and_bounded {a : ℕ → ℝ} (ha : IsA375457 a) :
    (∀ j, 0 ≤ a j) ∧ (∀ j, 1 ≤ j → bSeq a j ≤ Real.exp 1 - 1) := by
  have hmain : ∀ m : ℕ, (∀ j ≤ m, 0 ≤ a j) ∧ (∀ j, 1 ≤ j → j ≤ m → bSeq a j ≤ Real.exp 1 - 1) := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun j hj => ?_, fun j hj1 hj0 => by omega⟩
      have : j = 0 := by omega
      subst this; rw [a_zero_eq_one ha]; norm_num
    | succ m ih =>
      obtain ⟨ih_nn, ih_b⟩ := ih
      have hnext_nn : 0 ≤ a (m + 1) := by
        by_cases hm : m + 1 < 65
        · exact base_nonneg_lt_65 ha (m + 1) hm
        · have hstep := analytic_step_ge_65 ha (N := m + 2) (by omega)
            (fun j hj => ih_nn j (by omega))
            (fun j hj1 hj => ih_b j hj1 (by omega))
          simpa using hstep
      have hnext_b : bSeq a (m + 1) ≤ Real.exp 1 - 1 := by
        by_cases hm0 : m = 0
        · subst hm0
          unfold bSeq; rw [a_one_eq_one ha]; norm_num
          linarith [exp_one_gt_271828]
        · have hub := upper_bound_exp_sub_one ha (n := m + 2) (by omega)
            (fun j hj => ih_nn j (by omega))
          simpa using hub
      refine ⟨fun j hj => ?_, fun j hj1 hj => ?_⟩
      · by_cases hjm : j ≤ m
        · exact ih_nn j hjm
        · have : j = m + 1 := by omega
          subst this; exact hnext_nn
      · by_cases hjm : j ≤ m
        · exact ih_b j hj1 hjm
        · have : j = m + 1 := by omega
          subst this; exact hnext_b
  exact ⟨fun j => (hmain j).1 j le_rfl, fun j hj1 => (hmain j).2 j hj1 le_rfl⟩

/-! ## Section 7: Asymptotic limit `bSeq a n → (e - 1) / exp(exp(-1))` -/

noncomputable def kernK (r : ℕ) : ℝ :=
  Real.exp (-((r + 1 : ℕ) : ℝ)) * ∑ s ∈ Finset.range (r + 1), (1 : ℝ) / (s.factorial : ℝ)

noncomputable def kernW (r : ℕ) : ℝ :=
  (Real.exp (-1)) ^ r / (r.factorial : ℝ)

lemma kernW_nonneg (r : ℕ) : 0 ≤ kernW r := by
  unfold kernW; positivity

lemma hasSum_kernW : HasSum kernW (Real.exp (Real.exp (-1))) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (Real.exp (-1))
  rwa [← Real.exp_eq_exp_ℝ] at h

lemma summable_kernW : Summable kernW := hasSum_kernW.summable

lemma tsum_kernW : ∑' r, kernW r = Real.exp (Real.exp (-1)) := hasSum_kernW.tsum_eq

lemma kernK_zero : kernK 0 = Real.exp (-1) := by
  simp [kernK]

lemma kernK_diff (r : ℕ) :
    kernK (r + 1) - Real.exp (-1) * kernK r = Real.exp (-1) * kernW (r + 1) := by
  unfold kernK kernW
  rw [Finset.sum_range_succ]
  have hexp : Real.exp (-((r + 1 + 1 : ℕ) : ℝ)) = Real.exp (-1) * Real.exp (-((r + 1 : ℕ) : ℝ)) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have hexp2 : Real.exp (-((r + 1 + 1 : ℕ) : ℝ)) = Real.exp (-1) * (Real.exp (-1)) ^ (r + 1) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [mul_add, hexp]
  calc Real.exp (-1) * Real.exp (-((r + 1 : ℕ) : ℝ)) *
        ∑ x ∈ Finset.range (r + 1), (1 : ℝ) / (x.factorial : ℝ) +
        Real.exp (-1) * Real.exp (-((r + 1 : ℕ) : ℝ)) * (1 / ((r + 1).factorial : ℝ)) -
        Real.exp (-1) * (Real.exp (-((r + 1 : ℕ) : ℝ)) *
        ∑ x ∈ Finset.range (r + 1), (1 : ℝ) / (x.factorial : ℝ))
      = Real.exp (-1) * Real.exp (-((r + 1 : ℕ) : ℝ)) * (1 / ((r + 1).factorial : ℝ)) := by ring
    _ = Real.exp (-((r + 1 + 1 : ℕ) : ℝ)) * (1 / ((r + 1).factorial : ℝ)) := by rw [← hexp]
    _ = Real.exp (-1) * ((Real.exp (-1)) ^ (r + 1) / ((r + 1).factorial : ℝ)) := by rw [hexp2]; ring

lemma kernK_le_exp_neg (r : ℕ) : kernK r ≤ (Real.exp (-1)) ^ r := by
  unfold kernK
  have hsum : ∑ s ∈ Finset.range (r + 1), (1 : ℝ) / (s.factorial : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) (r + 1)
    simpa [one_pow] using h
  calc Real.exp (-((r + 1 : ℕ) : ℝ)) * ∑ s ∈ Finset.range (r + 1), (1 : ℝ) / (s.factorial : ℝ)
      ≤ Real.exp (-((r + 1 : ℕ) : ℝ)) * Real.exp 1 :=
        mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
    _ = (Real.exp (-1)) ^ r := by
        rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; push_cast; ring

lemma kernK_nonneg (r : ℕ) : 0 ≤ kernK r := by
  unfold kernK
  exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => by positivity)

lemma tendsto_one_add_div_pow_exp (x : ℝ) :
    Tendsto (fun N : ℕ => (1 + x / (N : ℝ)) ^ N) atTop (nhds (Real.exp x)) := by
  by_cases hx : x = 0
  · subst hx; simp [tendsto_const_nhds]
  · have hderiv : HasDerivAt (fun t : ℝ => Real.log (1 + t)) 1 0 := by
      have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
      have h2 := h1.log (by norm_num : (1 : ℝ) + 0 ≠ 0)
      simpa using h2
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hderiv
    simp only [add_zero, Real.log_one, sub_zero, smul_eq_mul] at hslope
    have hdiv0 : Tendsto (fun N : ℕ => x / (N : ℝ)) atTop (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop, ?_⟩
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      simp [div_ne_zero hx (Nat.cast_ne_zero.mpr (by omega : N ≠ 0))]
    have hcomp := (hslope.comp hdiv0).const_mul x
    rw [mul_one] at hcomp
    have hlog : Tendsto (fun N : ℕ => (N : ℝ) * Real.log (1 + x / (N : ℝ))) atTop (nhds x) := by
      refine hcomp.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      simp only [Function.comp_apply, zero_add]
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hx, hN0]
    have hexp := (Real.continuous_exp.continuousAt.tendsto).comp hlog
    refine hexp.congr' ?_
    obtain ⟨M, hM⟩ := exists_nat_gt |x|
    filter_upwards [Filter.eventually_ge_atTop (M + 1)] with N hN
    simp only [Function.comp_apply]
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1pos : 0 < 1 + x / (N : ℝ) := by
      have hNM : (M : ℝ) < (N : ℝ) := by exact_mod_cast (show M < N by omega)
      have habs : |x| < (N : ℝ) := lt_trans hM hNM
      have hneg : -(N : ℝ) < x := neg_lt_of_abs_lt habs
      rw [show (1 : ℝ) + x / (N : ℝ) = ((N : ℝ) + x) / (N : ℝ) by field_simp [hNpos.ne']]
      exact div_pos (by linarith) hNpos
    rw [Real.exp_nat_mul, Real.exp_log h1pos]

/-- Pointwise limit for each fixed `r : ℕ` of the finite-`N` kernel entry. -/
lemma tendsto_KN_entry {a : ℕ → ℝ} (ha : IsA375457 a)
    (hnn : ∀ j, 0 ≤ a j) (hb : ∀ j, 1 ≤ j → bSeq a j ≤ Real.exp 1 - 1) (r : ℕ) :
    Tendsto (fun N : ℕ =>
      (((N - 1 - r : ℕ) : ℝ) / (N : ℝ)) ^ (N - 1 - r) *
        ∑ s ∈ Finset.range (r + 1), ((Qpoly a N) ^ (N - 1)).coeff s)
      atTop (nhds (kernK r)) := by
  unfold kernK
  apply Tendsto.mul
  · -- Part 1: ((N - 1 - r) / N)^(N - 1 - r) → exp (-(r + 1))
    have h1 : Tendsto (fun N : ℕ => (1 + (-((r + 1 : ℕ) : ℝ)) / (N : ℝ)) ^ N)
        atTop (nhds (Real.exp (-((r + 1 : ℕ) : ℝ)))) :=
      tendsto_one_add_div_pow_exp (-((r + 1 : ℕ) : ℝ))
    have h2 : Tendsto (fun N : ℕ => (1 + (-((r + 1 : ℕ) : ℝ)) / (N : ℝ)) ^ (r + 1))
        atTop (nhds ((1 + 0) ^ (r + 1))) := by
      apply Tendsto.pow
      exact tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    simp only [add_zero, one_pow] at h2
    have hdiv := h1.div h2 one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (r + 2)] with N hN
    dsimp only [Pi.div_apply]
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hbase : ((N - 1 - r : ℕ) : ℝ) / (N : ℝ) = 1 + (-((r + 1 : ℕ) : ℝ)) / (N : ℝ) := by
      have hR : ((N - 1 - r : ℕ) : ℝ) + ((r + 1 : ℕ) : ℝ) = (N : ℝ) := by
        exact_mod_cast (show (N - 1 - r) + (r + 1) = N by omega)
      rw [show ((N - 1 - r : ℕ) : ℝ) = (N : ℝ) - ((r + 1 : ℕ) : ℝ) by linarith]
      field_simp [hNpos.ne']; ring
    have hbase_ne : (1 + (-((r + 1 : ℕ) : ℝ)) / (N : ℝ)) ≠ 0 := by
      rw [← hbase]
      exact div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hNpos.ne'
    rw [hbase, div_eq_iff (pow_ne_zero (r + 1) hbase_ne), ← pow_add,
        show N - 1 - r + (r + 1) = N by omega]
  · -- Part 2: ∑ s ∈ range (r + 1), ((Qpoly a N)^(N-1)).coeff s → ∑ s ∈ range (r + 1), 1 / s!
    have hB : Tendsto (fun N : ℕ => ∑ s ∈ Finset.range (r + 1), ((Bpoly N) ^ (N - 1)).coeff s)
        atTop (nhds (∑ s ∈ Finset.range (r + 1), (1 : ℝ) / (s.factorial : ℝ))) := by
      apply tendsto_finset_sum
      intro s _
      have hterm : Tendsto (fun N : ℕ =>
          (∏ i ∈ Finset.range s, ((N : ℝ) - (1 : ℝ) - (i : ℝ)) / (N : ℝ)) / (s.factorial : ℝ))
          atTop (nhds ((∏ _i ∈ Finset.range s, (1 : ℝ)) / (s.factorial : ℝ))) := by
        apply Tendsto.div_const
        apply tendsto_finset_prod
        intro i _
        have hrew : (fun N : ℕ => ((N : ℝ) - 1 - (i : ℝ)) / (N : ℝ)) =ᶠ[atTop]
            (fun N : ℕ => 1 - (1 + (i : ℝ)) / (N : ℝ)) := by
          filter_upwards [Filter.eventually_ge_atTop 1] with N hN
          have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hN0]; ring
        refine Tendsto.congr' hrew.symm ?_
        have hsub1 : Tendsto (fun N : ℕ => (1 : ℝ) - (1 + (i : ℝ)) / (N : ℝ)) atTop (nhds (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        simpa using hsub1
      simp only [Finset.prod_const_one] at hterm
      refine hterm.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (s + 2)] with N hN
      rw [Bpoly_pow_coeff]
      have hfac_pos : (s.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
      have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hchoose : ((N - 1).choose s : ℝ) =
          (∏ i ∈ Finset.range s, ((N : ℝ) - 1 - (i : ℝ))) / (s.factorial : ℝ) := by
        have hnat : (N - 1).descFactorial s = s.factorial * (N - 1).choose s :=
          Nat.descFactorial_eq_factorial_mul_choose (N - 1) s
        have hprod : ((N - 1).descFactorial s : ℝ) =
            ∏ i ∈ Finset.range s, ((N : ℝ) - 1 - (i : ℝ)) := by
          rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
          apply Finset.prod_congr rfl
          intro i hi
          have his : i < s := Finset.mem_range.mp hi
          have hsub : ((N - 1 - i : ℕ) : ℝ) = (N : ℝ) - 1 - (i : ℝ) := by
            have h1 : (N - 1 - i) + (1 + i) = N := by omega
            have hR : ((N - 1 - i : ℕ) : ℝ) + (1 + (i : ℝ)) = (N : ℝ) := by exact_mod_cast h1
            linarith
          exact hsub
        have hR : ((N - 1).descFactorial s : ℝ) = (s.factorial : ℝ) * ((N - 1).choose s : ℝ) := by
          exact_mod_cast hnat
        rw [← hprod, hR]; field_simp [hfac_pos]
      rw [hchoose, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
      ring
    -- Difference ∑ ((Qpoly a N)^(N-1) - (Bpoly N)^(N-1)).coeff s → 0
    have hdiff0 : Tendsto (fun N : ℕ =>
        ∑ s ∈ Finset.range (r + 1), (((Qpoly a N) ^ (N - 1)).coeff s - ((Bpoly N) ^ (N - 1)).coeff s))
        atTop (nhds 0) := by
      refine squeeze_zero' ?_ ?_ (show Tendsto (fun N : ℕ => (800 : ℝ) / (N : ℝ)) atTop (nhds 0) by
        exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      · filter_upwards [Filter.eventually_ge_atTop 4] with N hN
        have hPsm_nn : PolyNonneg (Psmall a N) := polyNonneg_sum _ _ fun j _ =>
          polyNonneg_mul (polyNonneg_C (div_nonneg (hnn j) (by positivity))) (polyNonneg_X_pow j)
        have hB_nn : PolyNonneg (Bpoly N) :=
          polyNonneg_add polyNonneg_one (polyNonneg_mul (polyNonneg_C (by positivity)) polyNonneg_X)
        have hB_le_Q : PolyLe (Bpoly N) (Qpoly a N) := fun k => by
          change (Bpoly N).coeff k ≤ (Bpoly N + Psmall a N).coeff k
          rw [coeff_add]; linarith [hPsm_nn k]
        exact Finset.sum_nonneg fun s _ => sub_nonneg.mpr (polyLe_pow hB_nn hB_le_Q (N - 1) s)
      · filter_upwards [Filter.eventually_ge_atTop 65] with N hN
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
        have hPsm_nn : PolyNonneg (Psmall a N) := polyNonneg_sum _ _ fun j _ =>
          polyNonneg_mul (polyNonneg_C (div_nonneg (hnn j) (by positivity))) (polyNonneg_X_pow j)
        have hB_nn : PolyNonneg (Bpoly N) :=
          polyNonneg_add polyNonneg_one (polyNonneg_mul (polyNonneg_C (by positivity)) polyNonneg_X)
        have hB_le_Q : PolyLe (Bpoly N) (Qpoly a N) := fun k => by
          change (Bpoly N).coeff k ≤ (Bpoly N + Psmall a N).coeff k
          rw [coeff_add]; linarith [hPsm_nn k]
        have hsub := sum_coeff_sub_le_eval_one (polyLe_pow hB_nn hB_le_Q (N - 1)) (r + 1)
        rw [eval_pow, eval_pow] at hsub
        have hSsm := Ssmall_bound ha (N := N) (by omega) (fun j _ => hnn j) (fun j hj1 _ => hb j hj1)
        have hSsm_nn : 0 ≤ (Psmall a N).eval 1 := by
          have := sum_coeff_le_eval_one hPsm_nn 0; simpa using this
        have hNSsm : (N : ℝ) * (Psmall a N).eval 1 ≤ 233 / (N : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left hSsm hNpos.le
          have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
          have h2 : 231 / (N : ℝ) ^ 2 ≤ 231 / (N : ℝ) :=
            div_le_div_of_nonneg_left (by norm_num) hNpos (by nlinarith)
          have h3 : (N : ℝ) * (2 / (N : ℝ) ^ 2 + 231 / (N : ℝ) ^ 3) =
              2 / (N : ℝ) + 231 / (N : ℝ) ^ 2 := by field_simp [hNpos.ne']
          have h4 : 2 / (N : ℝ) + 231 / (N : ℝ) = 233 / (N : ℝ) := by ring
          linarith
        have hQ1_le : ((Qpoly a N).eval 1) ^ (N - 2) ≤ 3 := by
          have hQ1_eq : (Qpoly a N).eval 1 = 1 + 1 / (N : ℝ) + (Psmall a N).eval 1 := by simp [Qpoly, Bpoly]
          have h1 : (Qpoly a N).eval 1 ≤ Real.exp (1 / (N : ℝ) + (Psmall a N).eval 1) := by
            rw [hQ1_eq]; linarith [Real.add_one_le_exp (1 / (N : ℝ) + (Psmall a N).eval 1)]
          have hge1 : 1 ≤ (Qpoly a N).eval 1 := by rw [hQ1_eq]; linarith [div_nonneg zero_le_one hNpos.le]
          have hNSsm_small : (N : ℝ) * (Psmall a N).eval 1 ≤ 233 / 65 / 40 := by
            -- wait: 233/65 is 3.58, use 2/65 + 231/65^2 ≤ 0.086!
            have hN65 : (65 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
            have h1' : (N : ℝ) * (Psmall a N).eval 1 ≤ 2 / (N : ℝ) + 231 / (N : ℝ) ^ 2 := by
              have := mul_le_mul_of_nonneg_left hSsm hNpos.le
              refine le_trans this (le_of_eq ?_); field_simp [hNpos.ne']
            have ha1 : 2 / (N : ℝ) ≤ 2 / 65 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN65
            have ha2 : 231 / (N : ℝ) ^ 2 ≤ 231 / 65 ^ 2 :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) hN65 2)
            linarith [show (2 : ℝ) / 65 + 231 / 65 ^ 2 ≤ 0.086 by norm_num,
                      show (0.086 : ℝ) ≤ 233 / 65 / 40 by norm_num]
          calc ((Qpoly a N).eval 1) ^ (N - 2)
              ≤ ((Qpoly a N).eval 1) ^ N := pow_le_pow_right₀ hge1 (by omega)
            _ ≤ (Real.exp (1 / (N : ℝ) + (Psmall a N).eval 1)) ^ N :=
                pow_le_pow_left₀ (by linarith) h1 N
            _ = Real.exp 1 * Real.exp ((N : ℝ) * (Psmall a N).eval 1) := by
                rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; field_simp [hNpos.ne']
            _ ≤ 2.71829 * (1 / (1 - 233 / 65 / 40)) := by
                have he2 := le_trans (Real.exp_le_exp.mpr hNSsm_small) (exp_le_inv_one_sub (by norm_num))
                exact mul_le_mul exp_one_lt_271829.le he2 (Real.exp_pos _).le (by norm_num)
            _ ≤ 3 := by norm_num
        have hB1_nn : 0 ≤ (Bpoly N).eval 1 := by simp [Bpoly]; positivity
        have hBQ : (Bpoly N).eval 1 ≤ (Qpoly a N).eval 1 := by simp [Qpoly, Bpoly]; linarith
        have hpow_sub := pow_sub_pow_le_mul hB1_nn hBQ (N - 1)
        have hde : (Qpoly a N).eval 1 - (Bpoly N).eval 1 = (Psmall a N).eval 1 := by simp [Qpoly, Bpoly]
        rw [hde, show N - 1 - 1 = N - 2 by omega] at hpow_sub
        have hN1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
        calc ∑ s ∈ Finset.range (r + 1), (((Qpoly a N) ^ (N - 1)).coeff s - ((Bpoly N) ^ (N - 1)).coeff s)
            ≤ ((Qpoly a N).eval 1) ^ (N - 1) - ((Bpoly N).eval 1) ^ (N - 1) := hsub
          _ ≤ ((N - 1 : ℕ) : ℝ) * (Psmall a N).eval 1 * ((Qpoly a N).eval 1) ^ (N - 2) := hpow_sub
          _ ≤ ((N : ℝ) * (Psmall a N).eval 1) * 3 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hN1 hSsm_nn) hQ1_le
                (pow_nonneg (by linarith) _) (by positivity)
          _ ≤ (233 / (N : ℝ)) * 3 := mul_le_mul_of_nonneg_right hNSsm (by norm_num)
          _ ≤ 800 / (N : ℝ) := by
              rw [show (233 / (N : ℝ)) * 3 = 699 / (N : ℝ) by ring]
              exact div_le_div_of_nonneg_right (by norm_num) hNpos.le
    have hadd := hB.add hdiff0
    rw [add_zero] at hadd
    refine hadd.congr (fun N => ?_)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring

/-- Convolution with `kernK` tends to `1`. -/
lemma tendsto_conv_kernK {a : ℕ → ℝ} (ha : IsA375457 a)
    (hnn : ∀ j, 0 ≤ a j) (hb : ∀ j, 1 ≤ j → bSeq a j ≤ Real.exp 1 - 1) :
    Tendsto (fun m : ℕ => ∑ r ∈ Finset.range m, kernK r * bSeq a (m - r)) atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hM : Real.exp 1 - 1 ≤ 2 := by linarith [exp_one_lt_271829]
  -- Choose R so that both tails are < ε / 4
  have htail_K_tend : Tendsto (fun R : ℕ => 2 * ((Real.exp (-1)) ^ R / (1 - Real.exp (-1))))
      atTop (nhds 0) := by
    have he1 : Real.exp (-1) < 1 := by
      rw [Real.exp_neg]; exact inv_lt_one_of_one_lt₀ (by linarith [exp_one_gt_271828])
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le he1).div_const
      (1 - Real.exp (-1)) |>.const_mul 2
  have htail_N_tend : Tendsto (fun R : ℕ => 6 * ((Real.exp (-(1 / 2 : ℝ))) ^ (R + 1) /
      (1 - Real.exp (-(1 / 2 : ℝ))))) atTop (nhds 0) := by
    have he2 : Real.exp (-(1 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hpow : Tendsto (fun R : ℕ => (Real.exp (-(1 / 2 : ℝ))) ^ (R + 1)) atTop (nhds 0) := by
      simpa [pow_succ] using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le he2).mul_const
        (Real.exp (-(1 / 2 : ℝ)))
    simpa using (hpow.div_const (1 - Real.exp (-(1 / 2 : ℝ)))).const_mul 6
  obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp htail_K_tend) (ε / 4) (by linarith)
  obtain ⟨R₂, hR₂⟩ := (Metric.tendsto_atTop.mp htail_N_tend) (ε / 4) (by linarith)
  set R := max R₁ R₂
  have htailK : 2 * ((Real.exp (-1)) ^ R / (1 - Real.exp (-1))) < ε / 4 := by
    have h := hR₁ R (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg] at h
    · exact h
    · have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      exact mul_nonneg (by norm_num) (div_nonneg (pow_nonneg (Real.exp_pos _).le R) (by linarith))
  have htailN : 6 * ((Real.exp (-(1 / 2 : ℝ))) ^ (R + 1) / (1 - Real.exp (-(1 / 2 : ℝ)))) < ε / 4 := by
    have h := hR₂ R (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg] at h
    · exact h
    · have : Real.exp (-(1 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      exact mul_nonneg (by norm_num) (div_nonneg (pow_nonneg (Real.exp_pos _).le _) (by linarith))
  -- Finite head convergence for r < R
  have hhead_tend : Tendsto (fun N : ℕ =>
      ∑ r ∈ Finset.range R,
        |(((N - 1 - r : ℕ) : ℝ) / (N : ℝ)) ^ (N - 1 - r) *
          (∑ s ∈ Finset.range (r + 1), ((Qpoly a N) ^ (N - 1)).coeff s) - kernK r|)
      atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∑ _r ∈ Finset.range R, (0 : ℝ) := by simp
    rw [h0]
    apply tendsto_finset_sum
    intro r _
    have h := (tendsto_KN_entry ha hnn hb r).sub_const (kernK r)
    rw [sub_self] at h
    simpa using h.abs
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hhead_tend) (ε / 8) (by linarith)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp
    (show Tendsto (fun N : ℕ => (3 : ℝ) / (N : ℝ)) atTop (nhds 0) from
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)) (ε / 4) (by linarith)
  refine ⟨max (max N₁ N₂) (2 * R + 70), fun m hm => ?_⟩
  set N := m + 1
  have hN65 : 65 ≤ N := by omega
  have hN_N1 : N₁ ≤ N := by omega
  have hN_N2 : N₂ ≤ N := by omega
  have hR_lt : R ≤ N - 1 - N / 2 := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hPsm_nn : PolyNonneg (Psmall a N) := polyNonneg_sum _ _ fun j _ =>
    polyNonneg_mul (polyNonneg_C (div_nonneg (hnn j) (by positivity))) (polyNonneg_X_pow j)
  have hB_nn : PolyNonneg (Bpoly N) :=
    polyNonneg_add polyNonneg_one (polyNonneg_mul (polyNonneg_C (by positivity)) polyNonneg_X)
  have hQ_nn : PolyNonneg (Qpoly a N) := polyNonneg_add hB_nn hPsm_nn
  -- Q1^N ≤ 3 for N ≥ 65
  have hQ1_pow : ∀ e ≤ N, ((Qpoly a N).eval 1) ^ e ≤ 3 := by
    intro e he
    have hSsm := Ssmall_bound ha (N := N) (by omega) (fun j _ => hnn j) (fun j hj1 _ => hb j hj1)
    have hN65R : (65 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN65
    have hNSsm : (N : ℝ) * (Psmall a N).eval 1 ≤ 0.086 := by
      have h1 : (N : ℝ) * (Psmall a N).eval 1 ≤ 2 / (N : ℝ) + 231 / (N : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hSsm hNpos.le
        refine le_trans this (le_of_eq ?_); field_simp [hNpos.ne']
      have ha1 : 2 / (N : ℝ) ≤ 2 / 65 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN65R
      have ha2 : 231 / (N : ℝ) ^ 2 ≤ 231 / 65 ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) hN65R 2)
      linarith [show (2 : ℝ) / 65 + 231 / 65 ^ 2 ≤ 0.086 by norm_num]
    have hQ1_eq : (Qpoly a N).eval 1 = 1 + 1 / (N : ℝ) + (Psmall a N).eval 1 := by simp [Qpoly, Bpoly]
    have hSsm_nn : 0 ≤ (Psmall a N).eval 1 := by
      have := sum_coeff_le_eval_one hPsm_nn 0; simpa using this
    have hge1 : 1 ≤ (Qpoly a N).eval 1 := by rw [hQ1_eq]; linarith [div_nonneg zero_le_one hNpos.le]
    have h1 : (Qpoly a N).eval 1 ≤ Real.exp (1 / (N : ℝ) + (Psmall a N).eval 1) := by
      rw [hQ1_eq]; linarith [Real.add_one_le_exp (1 / (N : ℝ) + (Psmall a N).eval 1)]
    calc ((Qpoly a N).eval 1) ^ e
        ≤ ((Qpoly a N).eval 1) ^ N := pow_le_pow_right₀ hge1 he
      _ ≤ (Real.exp (1 / (N : ℝ) + (Psmall a N).eval 1)) ^ N := pow_le_pow_left₀ (by linarith) h1 N
      _ = Real.exp 1 * Real.exp ((N : ℝ) * (Psmall a N).eval 1) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; field_simp [hNpos.ne']
      _ ≤ 2.71829 * (1 / (1 - 0.086)) :=
          mul_le_mul exp_one_lt_271829.le
            (le_trans (Real.exp_le_exp.mpr hNSsm) (exp_le_inv_one_sub (by norm_num)))
            (Real.exp_pos _).le (by norm_num)
      _ ≤ 3 := by norm_num
  -- Rewrite split_full_identity at N = m + 1 by r = m - j
  have hsp := split_full_identity ha (n := N) (by omega)
  let KN : ℕ → ℝ := fun r =>
    (((N - 1 - r : ℕ) : ℝ) / (N : ℝ)) ^ (N - 1 - r) *
      ∑ s ∈ Finset.range (r + 1), ((Qpoly a N) ^ (N - 1)).coeff s
  have hreidx :
      ∑ j ∈ Finset.Icc (N / 2 + 1) (N - 1),
        bSeq a j * ((j : ℝ) / (N : ℝ)) ^ j *
          ∑ s ∈ Finset.range (N - j), ((Qpoly a N) ^ (N - 1)).coeff s =
      ∑ r ∈ Finset.range (N - 1 - N / 2), KN r * bSeq a (m - r) := by
    refine Finset.sum_bij (fun j _ => m - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro r hr
      have hrlt : r < N - 1 - N / 2 := Finset.mem_range.mp hr
      refine ⟨m - r, ?_, by omega⟩
      simp only [Finset.mem_Icc]; omega
    · intro j hj
      have hjm : j ≤ m := by have := (Finset.mem_Icc.mp hj).2; omega
      simp only [KN, show N - 1 - (m - j) = j by omega, show m - (m - j) = j by omega,
        show m - j + 1 = N - j by omega]
      ring
  rw [hreidx] at hsp
  -- Split both sums at R
  have hsplit_K : ∑ r ∈ Finset.range m, kernK r * bSeq a (m - r) =
      (∑ r ∈ Finset.range R, kernK r * bSeq a (m - r)) +
      ∑ r ∈ Finset.Icc R (m - 1), kernK r * bSeq a (m - r) := by
    have hU : Finset.range m = Finset.range R ∪ Finset.Icc R (m - 1) := by
      ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hD : Disjoint (Finset.range R) (Finset.Icc R (m - 1)) := by
      rw [Finset.disjoint_left]; intro r h1 h2
      simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
    rw [hU, Finset.sum_union hD]
  have hsplit_N : ∑ r ∈ Finset.range (N - 1 - N / 2), KN r * bSeq a (m - r) =
      (∑ r ∈ Finset.range R, KN r * bSeq a (m - r)) +
      ∑ r ∈ Finset.Icc R (N - 2 - N / 2), KN r * bSeq a (m - r) := by
    have hU : Finset.range (N - 1 - N / 2) = Finset.range R ∪ Finset.Icc R (N - 2 - N / 2) := by
      ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hD : Disjoint (Finset.range R) (Finset.Icc R (N - 2 - N / 2)) := by
      rw [Finset.disjoint_left]; intro r h1 h2
      simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
    rw [hU, Finset.sum_union hD]
  -- Bound the 4 error pieces
  -- Piece 1: T1 = (1/N) * sum ((Qpoly a N)^N).coeff k < ε / 4
  have hT1_nn : 0 ≤ (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, ((Qpoly a N) ^ N).coeff k :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => polyNonneg_pow hQ_nn N k)
  have hT1_lt : (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, ((Qpoly a N) ^ N).coeff k < ε / 4 := by
    have h1 := sum_coeff_le_eval_one (polyNonneg_pow hQ_nn N) N
    rw [eval_pow] at h1
    have h2 : (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, ((Qpoly a N) ^ N).coeff k ≤ 3 / (N : ℝ) := by
      have := mul_le_mul_of_nonneg_left (le_trans h1 (hQ1_pow N le_rfl)) (div_nonneg zero_le_one hNpos.le)
      linarith [show (1 / (N : ℝ)) * 3 = 3 / (N : ℝ) by ring]
    have h3 := hN₂ N hN_N2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h3
    linarith
  -- Piece 2: head diff < ε / 4
  have hhead_lt : |∑ r ∈ Finset.range R, (kernK r - KN r) * bSeq a (m - r)| < ε / 4 := by
    calc |∑ r ∈ Finset.range R, (kernK r - KN r) * bSeq a (m - r)|
        ≤ ∑ r ∈ Finset.range R, |(kernK r - KN r) * bSeq a (m - r)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ Finset.range R, |KN r - kernK r| * 2 := by
          apply Finset.sum_le_sum; intro r hr
          rw [abs_mul, abs_sub_comm]
          have hbj_nn : 0 ≤ bSeq a (m - r) := div_nonneg (hnn _) (by positivity)
          have hbj_le : bSeq a (m - r) ≤ 2 :=
            le_trans (hb (m - r) (by have := Finset.mem_range.mp hr; omega)) hM
          rw [abs_of_nonneg hbj_nn]
          exact mul_le_mul_of_nonneg_left hbj_le (abs_nonneg _)
      _ = 2 * ∑ r ∈ Finset.range R, |KN r - kernK r| := by rw [← Finset.sum_mul, mul_comm]
      _ < 2 * (ε / 8) := by
          have h1 := hN₁ N hN_N1
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h1
          exact mul_lt_mul_of_pos_left h1 (by norm_num)
      _ = ε / 4 := by ring
  -- Piece 3: K tail < ε / 4
  have hKtail_nn : 0 ≤ ∑ r ∈ Finset.Icc R (m - 1), kernK r * bSeq a (m - r) :=
    Finset.sum_nonneg fun r _ => mul_nonneg (kernK_nonneg r) (div_nonneg (hnn _) (by positivity))
  have hKtail_lt : ∑ r ∈ Finset.Icc R (m - 1), kernK r * bSeq a (m - r) < ε / 4 := by
    have h1 : ∑ r ∈ Finset.Icc R (m - 1), kernK r * bSeq a (m - r) ≤
        2 * ∑ r ∈ Finset.Icc R (m - 1), (Real.exp (-1)) ^ r := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro r hr
      have hrm : r < m := by have := (Finset.mem_Icc.mp hr).2; omega
      have hbj_le : bSeq a (m - r) ≤ 2 := le_trans (hb (m - r) (by omega)) hM
      calc kernK r * bSeq a (m - r) ≤ (Real.exp (-1)) ^ r * 2 :=
            mul_le_mul (kernK_le_exp_neg r) hbj_le (div_nonneg (hnn _) (by positivity)) (by positivity)
        _ = 2 * (Real.exp (-1)) ^ r := mul_comm _ _
    have hgeom := geom_sum_tail_le (Real.exp_pos (-1)).le
      (Real.exp_lt_one_iff.mpr (by norm_num)) R (m - 1)
    linarith [mul_le_mul_of_nonneg_left hgeom (show (0 : ℝ) ≤ 2 by norm_num)]
  -- Piece 4: KN tail < ε / 4
  have hNtail_nn : 0 ≤ ∑ r ∈ Finset.Icc R (N - 2 - N / 2), KN r * bSeq a (m - r) :=
    Finset.sum_nonneg fun r _ => mul_nonneg
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => polyNonneg_pow hQ_nn (N - 1) s))
      (div_nonneg (hnn _) (by positivity))
  have hNtail_lt : ∑ r ∈ Finset.Icc R (N - 2 - N / 2), KN r * bSeq a (m - r) < ε / 4 := by
    have h1 : ∑ r ∈ Finset.Icc R (N - 2 - N / 2), KN r * bSeq a (m - r) ≤
        6 * ∑ r ∈ Finset.Icc R (N - 2 - N / 2), (Real.exp (-(1 / 2 : ℝ))) ^ (r + 1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro r hr
      have hr2 : r ≤ N - 2 - N / 2 := (Finset.mem_Icc.mp hr).2
      set j := N - 1 - r
      have hj_half : (1 / 2 : ℝ) ≤ (j : ℝ) / (N : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hNpos, one_mul]
        exact_mod_cast (show N ≤ j * 2 by omega)
      have hfac : ((j : ℝ) / (N : ℝ)) ^ j ≤ (Real.exp (-(1 / 2 : ℝ))) ^ (r + 1) := by
        have hsub : (j : ℝ) / (N : ℝ) = 1 - ((r + 1 : ℕ) : ℝ) / (N : ℝ) := by
          have hR : (j : ℝ) + ((r + 1 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast (show j + (r + 1) = N by omega)
          rw [show (j : ℝ) = (N : ℝ) - ((r + 1 : ℕ) : ℝ) by linarith, sub_div, div_self hNpos.ne']
        have hle : (j : ℝ) / (N : ℝ) ≤ Real.exp (-(((r + 1 : ℕ) : ℝ) / (N : ℝ))) := by
          rw [hsub]; linarith [Real.add_one_le_exp (-(((r + 1 : ℕ) : ℝ) / (N : ℝ)))]
        have hp := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg j) hNpos.le) hle j
        rw [← Real.exp_nat_mul] at hp
        have hexp_le : (j : ℝ) * (-(((r + 1 : ℕ) : ℝ) / (N : ℝ))) ≤
            ((r + 1 : ℕ) : ℝ) * (-(1 / 2 : ℝ)) := by
          have : (j : ℝ) * (-(((r + 1 : ℕ) : ℝ) / (N : ℝ))) =
              -(((r + 1 : ℕ) : ℝ) * ((j : ℝ) / (N : ℝ))) := by ring
          rw [this]; nlinarith [Nat.cast_nonneg (α := ℝ) (r + 1)]
        calc ((j : ℝ) / (N : ℝ)) ^ j
            ≤ Real.exp ((j : ℝ) * (-(((r + 1 : ℕ) : ℝ) / (N : ℝ)))) := hp
          _ ≤ Real.exp (((r + 1 : ℕ) : ℝ) * (-(1 / 2 : ℝ))) := Real.exp_le_exp.mpr hexp_le
          _ = (Real.exp (-(1 / 2 : ℝ))) ^ (r + 1) := Real.exp_nat_mul _ _
      have hQsum : ∑ s ∈ Finset.range (r + 1), ((Qpoly a N) ^ (N - 1)).coeff s ≤ 3 := by
        have := sum_coeff_le_eval_one (polyNonneg_pow hQ_nn (N - 1)) (r + 1)
        rw [eval_pow] at this; exact le_trans this (hQ1_pow (N - 1) (by omega))
      have hQsum_nn : 0 ≤ ∑ s ∈ Finset.range (r + 1), ((Qpoly a N) ^ (N - 1)).coeff s :=
        Finset.sum_nonneg fun s _ => polyNonneg_pow hQ_nn (N - 1) s
      have hKN_le : KN r ≤ (Real.exp (-(1 / 2 : ℝ))) ^ (r + 1) * 3 :=
        mul_le_mul hfac hQsum hQsum_nn (by positivity)
      have hbj_le : bSeq a (m - r) ≤ 2 := le_trans (hb (m - r) (by omega)) hM
      have hbj_nn : 0 ≤ bSeq a (m - r) := div_nonneg (hnn _) (by positivity)
      calc KN r * bSeq a (m - r)
          ≤ ((Real.exp (-(1 / 2 : ℝ))) ^ (r + 1) * 3) * 2 :=
            mul_le_mul hKN_le hbj_le hbj_nn (by positivity)
        _ = 6 * (Real.exp (-(1 / 2 : ℝ))) ^ (r + 1) := by ring
    have hgeom : ∑ r ∈ Finset.Icc R (N - 2 - N / 2), (Real.exp (-(1 / 2 : ℝ))) ^ (r + 1) ≤
        (Real.exp (-(1 / 2 : ℝ))) ^ (R + 1) / (1 - Real.exp (-(1 / 2 : ℝ))) := by
      have hrew : ∑ r ∈ Finset.Icc R (N - 2 - N / 2), (Real.exp (-(1 / 2 : ℝ))) ^ (r + 1) =
          ∑ k ∈ Finset.Icc (R + 1) (N - 1 - N / 2), (Real.exp (-(1 / 2 : ℝ))) ^ k := by
        refine Finset.sum_bij (fun r _ => r + 1) ?_ ?_ ?_ ?_
        · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
        · intro r₁ _ r₂ _ h; omega
        · intro k hk
          have hk1 : R + 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hk2 : k ≤ N - 1 - N / 2 := (Finset.mem_Icc.mp hk).2
          refine ⟨k - 1, ?_, by omega⟩
          simp only [Finset.mem_Icc]; omega
        · intro _ _; rfl
      rw [hrew]
      exact geom_sum_tail_le (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num)) _ _
    linarith [mul_le_mul_of_nonneg_left hgeom (show (0 : ℝ) ≤ 6 by norm_num)]
  -- Combine all 4 pieces via triangle inequality
  rw [Real.dist_eq]
  have hdiff_eq : (∑ r ∈ Finset.range m, kernK r * bSeq a (m - r)) - 1 =
      (∑ r ∈ Finset.range R, (kernK r - KN r) * bSeq a (m - r)) +
      (∑ r ∈ Finset.Icc R (m - 1), kernK r * bSeq a (m - r)) -
      (∑ r ∈ Finset.Icc R (N - 2 - N / 2), KN r * bSeq a (m - r)) -
      (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, ((Qpoly a N) ^ N).coeff k := by
    rw [hsplit_K]
    rw [hsplit_N] at hsp
    have hsub : ∑ r ∈ Finset.range R, (kernK r - KN r) * bSeq a (m - r) =
        (∑ r ∈ Finset.range R, kernK r * bSeq a (m - r)) -
        (∑ r ∈ Finset.range R, KN r * bSeq a (m - r)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ => sub_mul _ _ _
    linarith
  rw [hdiff_eq]
  have habs : |∑ r ∈ Finset.range R, (kernK r - KN r) * bSeq a (m - r) +
        ∑ r ∈ Finset.Icc R (m - 1), kernK r * bSeq a (m - r) -
        ∑ r ∈ Finset.Icc R (N - 2 - N / 2), KN r * bSeq a (m - r) -
        1 / (N : ℝ) * ∑ k ∈ Finset.range N, ((Qpoly a N) ^ N).coeff k| ≤
      |∑ r ∈ Finset.range R, (kernK r - KN r) * bSeq a (m - r)| +
      |∑ r ∈ Finset.Icc R (m - 1), kernK r * bSeq a (m - r)| +
      |∑ r ∈ Finset.Icc R (N - 2 - N / 2), KN r * bSeq a (m - r)| +
      |1 / (N : ℝ) * ∑ k ∈ Finset.range N, ((Qpoly a N) ^ N).coeff k| := by
    have h1 := abs_sub (∑ r ∈ Finset.range R, (kernK r - KN r) * bSeq a (m - r) +
        ∑ r ∈ Finset.Icc R (m - 1), kernK r * bSeq a (m - r) -
        ∑ r ∈ Finset.Icc R (N - 2 - N / 2), KN r * bSeq a (m - r))
        (1 / (N : ℝ) * ∑ k ∈ Finset.range N, ((Qpoly a N) ^ N).coeff k)
    have h2 := abs_sub (∑ r ∈ Finset.range R, (kernK r - KN r) * bSeq a (m - r) +
        ∑ r ∈ Finset.Icc R (m - 1), kernK r * bSeq a (m - r))
        (∑ r ∈ Finset.Icc R (N - 2 - N / 2), KN r * bSeq a (m - r))
    have h3 := abs_add_le (∑ r ∈ Finset.range R, (kernK r - KN r) * bSeq a (m - r))
        (∑ r ∈ Finset.Icc R (m - 1), kernK r * bSeq a (m - r))
    linarith
  rw [abs_of_nonneg hKtail_nn, abs_of_nonneg hNtail_nn, abs_of_nonneg hT1_nn] at habs
  linarith

/-- Differencing cancels the partial sums of `1/s!`: `∑_{r < m} kernW r * b (m - r) → e - 1`. -/
lemma tendsto_conv_kernW {a : ℕ → ℝ} (ha : IsA375457 a)
    (hnn : ∀ j, 0 ≤ a j) (hb : ∀ j, 1 ≤ j → bSeq a j ≤ Real.exp 1 - 1) :
    Tendsto (fun m : ℕ => ∑ r ∈ Finset.range m, kernW r * bSeq a (m - r))
      atTop (nhds (Real.exp 1 - 1)) := by
  let U : ℕ → ℝ := fun m => ∑ r ∈ Finset.range m, kernK r * bSeq a (m - r)
  have hU : Tendsto U atTop (nhds 1) := tendsto_conv_kernK ha hnn hb
  have hU1 : Tendsto (fun m => U (m + 1)) atTop (nhds 1) :=
    hU.comp (tendsto_add_atTop_nat 1)
  have hdiff : Tendsto (fun m => Real.exp 1 * (U (m + 1) - Real.exp (-1) * U m))
      atTop (nhds (Real.exp 1 * (1 - Real.exp (-1) * 1))) :=
    tendsto_const_nhds.mul (hU1.sub (tendsto_const_nhds.mul hU))
  have hlim : Real.exp 1 * (1 - Real.exp (-1) * 1) = Real.exp 1 - 1 := by
    rw [mul_one, mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hlim] at hdiff
  -- Identify U (m + 1) - exp (-1) * U m = exp (-1) * ∑ r ∈ range (m + 1), kernW r * b (m + 1 - r)
  have hid : ∀ m : ℕ, Real.exp 1 * (U (m + 1) - Real.exp (-1) * U m) =
      ∑ r ∈ Finset.range (m + 1), kernW r * bSeq a (m + 1 - r) := by
    intro m
    have hstep : U (m + 1) - Real.exp (-1) * U m =
        Real.exp (-1) * ∑ r ∈ Finset.range (m + 1), kernW r * bSeq a (m + 1 - r) := by
      simp only [U, Finset.sum_range_succ', Nat.sub_zero, Nat.succ_sub_succ_eq_sub,
        kernK_zero, kernW, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
      rw [Finset.mul_sum, mul_add, Finset.mul_sum]
      have hsub : (∑ r ∈ Finset.range m, kernK (r + 1) * bSeq a (m - r)) -
          (∑ r ∈ Finset.range m, Real.exp (-1) * (kernK r * bSeq a (m - r))) =
          ∑ r ∈ Finset.range m, Real.exp (-1) * ((Real.exp (-1)) ^ (r + 1) / ((r + 1).factorial : ℝ) * bSeq a (m - r)) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro r _
        have hd := kernK_diff r
        unfold kernW at hd
        linear_combination bSeq a (m - r) * hd
      linarith
    rw [hstep, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hshift : Tendsto (fun m : ℕ => ∑ r ∈ Finset.range (m + 1), kernW r * bSeq a (m + 1 - r))
      atTop (nhds (Real.exp 1 - 1)) :=
    hdiff.congr hid
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-- Contraction factor `exp(exp(-1)) - 1 < 1`. -/
lemma exp_exp_neg_one_sub_one_lt_one : Real.exp (Real.exp (-1)) - 1 < 1 := by
  have he1 : Real.exp (-1) < (1 / 2 : ℝ) := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith [exp_one_gt_271828]
  have he2 : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      have : (2 : ℕ) * (1 / 2 : ℝ) = 1 := by norm_num
      rw [this]; linarith [exp_one_lt_271829]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlt : Real.exp (Real.exp (-1)) < Real.exp (1 / 2 : ℝ) := Real.exp_lt_exp.mpr he1
  linarith

/-- Main convergence theorem via direct contraction (no `limsup` needed). -/
theorem tendsto_bSeq {a : ℕ → ℝ} (ha : IsA375457 a) :
    Tendsto (fun n : ℕ => a n / ((n : ℝ) ^ n)) atTop
      (nhds ((Real.exp 1 - 1) / Real.exp (Real.exp (-1)))) := by
  obtain ⟨hnn, hb⟩ := all_nonneg_and_bounded ha
  change Tendsto (bSeq a) atTop (nhds ((Real.exp 1 - 1) / Real.exp (Real.exp (-1))))
  set c : ℝ := (Real.exp 1 - 1) / Real.exp (Real.exp (-1))
  set d : ℕ → ℝ := fun m => bSeq a m - c
  set q : ℝ := Real.exp (Real.exp (-1)) - 1
  have hq_pos : 0 < q := by
    have : (1 : ℝ) < Real.exp (Real.exp (-1)) := Real.one_lt_exp_iff.mpr (Real.exp_pos (-1))
    linarith
  have hq_lt : q < 1 := exp_exp_neg_one_sub_one_lt_one
  set q' : ℝ := (q + 1) / 2
  have hq'_gt : q < q' := by dsimp only [q']; linarith
  have hq'_lt : q' < 1 := by dsimp only [q']; linarith
  have hq'_nn : 0 ≤ q' := by dsimp only [q']; linarith
  have hc_pos : 0 < c := div_pos (by linarith [exp_one_gt_271828]) (Real.exp_pos _)
  have hc_le : c ≤ 2 := by
    have h1 : Real.exp 1 - 1 ≤ 2 := by linarith [exp_one_lt_271829]
    have h2 : 1 ≤ Real.exp (Real.exp (-1)) := Real.one_le_exp (Real.exp_pos _).le
    exact (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
  have hd_bdd : ∀ m, 1 ≤ m → |d m| ≤ 4 := by
    intro m hm
    have hbm_nn : 0 ≤ bSeq a m := div_nonneg (hnn m) (by positivity)
    have hbm_le : bSeq a m ≤ 2 := le_trans (hb m hm) (by linarith [exp_one_lt_271829])
    rw [abs_le]; constructor <;> linarith
  -- E m := ∑ r ∈ range m, kernW r * d (m - r) → 0
  let E : ℕ → ℝ := fun m => ∑ r ∈ Finset.range m, kernW r * d (m - r)
  have hE_tend : Tendsto E atTop (nhds 0) := by
    have h1 := tendsto_conv_kernW ha hnn hb
    have h2 : Tendsto (fun m : ℕ => c * ∑ r ∈ Finset.range m, kernW r)
        atTop (nhds (c * Real.exp (Real.exp (-1)))) :=
      tendsto_const_nhds.mul hasSum_kernW.tendsto_sum_nat
    have hc_mul : c * Real.exp (Real.exp (-1)) = Real.exp 1 - 1 :=
      div_mul_cancel₀ _ (Real.exp_pos _).ne'
    rw [hc_mul] at h2
    have hsub := h1.sub h2
    rw [sub_self] at hsub
    refine hsub.congr (fun m => ?_)
    simp only [E, d, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  -- Contraction step: if |d m| ≤ D for m ≥ N₀, then |d m| ≤ q' * D for m ≥ N₁
  have hcontract : ∀ D > 0, (∃ N₀, ∀ m ≥ N₀, |d m| ≤ D) → ∃ N₁, ∀ m ≥ N₁, |d m| ≤ q' * D := by
    intro D hD ⟨N₀, hN₀⟩
    set δ : ℝ := (q' - q) * D / 2
    have hδ : 0 < δ := by positivity
    -- Pick R ≥ 1 such that 4 * (tsum kernW - ∑ r < R, kernW r) < δ
    have htail_tend : Tendsto (fun R : ℕ => 4 * (Real.exp (Real.exp (-1)) - ∑ r ∈ Finset.range R, kernW r))
        atTop (nhds 0) := by
      have h : Tendsto (fun R : ℕ => Real.exp (Real.exp (-1)) - ∑ r ∈ Finset.range R, kernW r)
          atTop (nhds (Real.exp (Real.exp (-1)) - Real.exp (Real.exp (-1)))) :=
        tendsto_const_nhds.sub hasSum_kernW.tendsto_sum_nat
      rw [sub_self] at h
      simpa using h.const_mul 4
    obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.mp htail_tend) δ hδ
    set R := max R₀ 1
    have hR1 : 1 ≤ R := le_max_right _ _
    have htail_lt : 4 * (Real.exp (Real.exp (-1)) - ∑ r ∈ Finset.range R, kernW r) < δ := by
      have h := hR₀ R (le_max_left _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg] at h
      · exact h
      · have hle : ∑ r ∈ Finset.range R, kernW r ≤ Real.exp (Real.exp (-1)) := by
          rw [← tsum_kernW]
          exact summable_kernW.sum_le_tsum (Finset.range R) (fun r _ => kernW_nonneg r)
        linarith
    obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hE_tend) δ hδ
    refine ⟨max M₀ (max N₀ 1 + R), fun m hm => ?_⟩
    have hm_M0 : M₀ ≤ m := le_trans (le_max_left _ _) hm
    have hm_R : R < m := by omega
    have hEm : |E m| < δ := by
      have h := hM₀ m hm_M0
      rwa [Real.dist_eq, sub_zero] at h
    -- Express d m = E m - ∑_{1 ≤ r < R} kernW r * d (m - r) - ∑_{R ≤ r < m} kernW r * d (m - r)
    have hdecomp : E m = d m + (∑ r ∈ Finset.Ico 1 R, kernW r * d (m - r)) +
        (∑ r ∈ Finset.Ico R m, kernW r * d (m - r)) := by
      have hU1 : Finset.range m = insert 0 (Finset.Ico 1 m) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      have hU2 : Finset.Ico 1 m = Finset.Ico 1 R ∪ Finset.Ico R m := by
        ext r; simp only [Finset.mem_Ico, Finset.mem_union]; omega
      have hD : Disjoint (Finset.Ico 1 R) (Finset.Ico R m) := by
        rw [Finset.disjoint_left]; intro r h1 h2
        simp only [Finset.mem_Ico] at h1 h2; omega
      simp only [E]
      rw [hU1, Finset.sum_insert (by simp), hU2, Finset.sum_union hD]
      simp only [Nat.sub_zero, kernW, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
      ring
    have hdm_eq : d m = E m - (∑ r ∈ Finset.Ico 1 R, kernW r * d (m - r)) -
        (∑ r ∈ Finset.Ico R m, kernW r * d (m - r)) := by linarith
    -- Bound middle sum by q * D
    have hmid : |∑ r ∈ Finset.Ico 1 R, kernW r * d (m - r)| ≤ q * D := by
      calc |∑ r ∈ Finset.Ico 1 R, kernW r * d (m - r)|
          ≤ ∑ r ∈ Finset.Ico 1 R, |kernW r * d (m - r)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r ∈ Finset.Ico 1 R, kernW r * D := by
            apply Finset.sum_le_sum; intro r hr
            rw [abs_mul, abs_of_nonneg (kernW_nonneg r)]
            have hrR : r < R := (Finset.mem_Ico.mp hr).2
            exact mul_le_mul_of_nonneg_left (hN₀ (m - r) (by omega)) (kernW_nonneg r)
        _ = (∑ r ∈ Finset.Ico 1 R, kernW r) * D := (Finset.sum_mul _ _ _).symm
        _ ≤ q * D := by
            apply mul_le_mul_of_nonneg_right _ hD.le
            have h1 : (1 : ℝ) + ∑ r ∈ Finset.Ico 1 R, kernW r = ∑ r ∈ Finset.range R, kernW r := by
              have hU : Finset.range R = insert 0 (Finset.Ico 1 R) := by
                ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
              rw [hU, Finset.sum_insert (by simp)]
              simp [kernW]
            have hle : ∑ r ∈ Finset.range R, kernW r ≤ Real.exp (Real.exp (-1)) := by
              rw [← tsum_kernW]
              exact summable_kernW.sum_le_tsum (Finset.range R) (fun r _ => kernW_nonneg r)
            linarith
    -- Bound tail sum by δ
    have htail : |∑ r ∈ Finset.Ico R m, kernW r * d (m - r)| < δ := by
      have h1 : |∑ r ∈ Finset.Ico R m, kernW r * d (m - r)| ≤
          4 * ∑ r ∈ Finset.Ico R m, kernW r := by
        calc |∑ r ∈ Finset.Ico R m, kernW r * d (m - r)|
            ≤ ∑ r ∈ Finset.Ico R m, |kernW r * d (m - r)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ r ∈ Finset.Ico R m, kernW r * 4 := by
              apply Finset.sum_le_sum; intro r hr
              rw [abs_mul, abs_of_nonneg (kernW_nonneg r)]
              have hrm : r < m := (Finset.mem_Ico.mp hr).2
              exact mul_le_mul_of_nonneg_left (hd_bdd (m - r) (by omega)) (kernW_nonneg r)
          _ = 4 * ∑ r ∈ Finset.Ico R m, kernW r := by rw [← Finset.sum_mul, mul_comm]
      have h2 : ∑ r ∈ Finset.Ico R m, kernW r ≤
          Real.exp (Real.exp (-1)) - ∑ r ∈ Finset.range R, kernW r := by
        have hU : Finset.range m = Finset.range R ∪ Finset.Ico R m := by
          ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have hD' : Disjoint (Finset.range R) (Finset.Ico R m) := by
          rw [Finset.disjoint_left]; intro r h1 h2
          simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
        have hsum_eq : ∑ r ∈ Finset.range m, kernW r =
            (∑ r ∈ Finset.range R, kernW r) + ∑ r ∈ Finset.Ico R m, kernW r := by
          rw [hU, Finset.sum_union hD']
        have hle : ∑ r ∈ Finset.range m, kernW r ≤ Real.exp (Real.exp (-1)) := by
          rw [← tsum_kernW]
          exact summable_kernW.sum_le_tsum (Finset.range m) (fun r _ => kernW_nonneg r)
        linarith
      linarith
    rw [hdm_eq]
    have htri : |E m - (∑ r ∈ Finset.Ico 1 R, kernW r * d (m - r)) -
          (∑ r ∈ Finset.Ico R m, kernW r * d (m - r))| ≤
        |E m| + |∑ r ∈ Finset.Ico 1 R, kernW r * d (m - r)| +
        |∑ r ∈ Finset.Ico R m, kernW r * d (m - r)| := by
      have ha1 := abs_sub (E m - ∑ r ∈ Finset.Ico 1 R, kernW r * d (m - r))
          (∑ r ∈ Finset.Ico R m, kernW r * d (m - r))
      have ha2 := abs_sub (E m) (∑ r ∈ Finset.Ico 1 R, kernW r * d (m - r))
      linarith
    have hδ_eq : 2 * δ = (q' - q) * D := by dsimp only [δ]; ring
    linarith
  -- Iterate contraction k times
  have hiter : ∀ k : ℕ, ∃ N, ∀ m ≥ N, |d m| ≤ q' ^ k * 4 := by
    intro k
    induction k with
    | zero =>
      refine ⟨1, fun m hm => ?_⟩
      simpa using hd_bdd m hm
    | succ k ih =>
      have hpos : 0 < q' ^ k * 4 := by positivity
      obtain ⟨N₁, hN₁⟩ := hcontract (q' ^ k * 4) hpos ih
      refine ⟨N₁, fun m hm => ?_⟩
      have h := hN₁ m hm
      rwa [pow_succ', mul_assoc]
  -- Conclude Tendsto (bSeq a) atTop (nhds c)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpow0 : Tendsto (fun k : ℕ => q' ^ k * 4) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq'_nn hq'_lt).mul_const 4
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp hpow0) ε hε
  have hqk : q' ^ k * 4 < ε := by
    have h := hk k le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  obtain ⟨N, hN⟩ := hiter k
  exact ⟨N, fun m hm => by rw [Real.dist_eq]; exact lt_of_le_of_lt (hN m hm) hqk⟩

end OMA.A375457Proof

open OMA.A375457Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a375457.main :=
  fun _ ha => tendsto_bSeq ha
