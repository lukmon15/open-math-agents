import OMAStatements.S_mo_286705
import Mathlib

-- Original Lean proof by @Genbox.
-- Statement by @MMexicann.

open Polynomial Finset OMA.S_mo_286705

private theorem mul2 (p q : ℝ[X]) : (p*q).coeff 2 = p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 + p.coeff 2 * q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

private theorem pow_coeff (p : ℝ[X]) (hp : p.coeff 0 = 1) (n : ℕ) :
    (p^n).coeff 0 = 1 ∧ (p^n).coeff 1 = n * p.coeff 1 ∧
    2 * (p^n).coeff 2 = (n : ℝ) * ((n : ℝ)-1) * p.coeff 1 ^ 2 + 2 * n * p.coeff 2 := by
  induction n with
  | zero => norm_num [Polynomial.coeff_one]
  | succ n ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    simp only [pow_succ p n, mul_coeff_zero, mul_coeff_one, mul2, h0, h1, hp,
      Nat.cast_succ, one_mul, mul_one, true_and]
    constructor
    · ring
    · linear_combination h2

private theorem geometric_coeff {d k : ℕ} (hk : k ≤ d) :
    (∑ j ∈ range (d+1), (X : ℝ[X])^j).coeff k = 1 := by
  simp [finsetSum_coeff, coeff_X_pow, Nat.lt_succ_of_le hk]

private theorem value_coeff (d n : ℕ) (hd : 2 ≤ d) (i : Fin (n+1)) :
    value d 1 n i = (n : ℝ) - 2 * i.val ∧
    2 * value d 2 n i = ((n : ℝ) - 2 * i.val)^2 + ((n : ℝ) - 2 * i.val) := by
  let p : ℝ[X] := 1 - X
  let q : ℝ[X] := ∑ j ∈ range (d+1), X^j
  have hq {k : ℕ} (hk : k ≤ 2) : q.coeff k = 1 := geometric_coeff (hk.trans hd)
  obtain ⟨p0, p1, p2⟩ := pow_coeff p (by simp [p]) i.val
  obtain ⟨q0, q1, q2⟩ := pow_coeff q (hq (by decide : 0 ≤ 2)) (n-i.val)
  have hi : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
  norm_num [p, coeff_sub, coeff_one, coeff_X] at p1 p2
  simp only [hq (by decide : 1 ≤ 2), hq (by decide : 2 ≤ 2), Nat.cast_sub hi] at q1 q2
  change (p ^ i.val * q ^ (n-i.val)).coeff 1 = _ ∧ 2 * (p ^ i.val * q ^ (n-i.val)).coeff 2 = _
  constructor
  · rw [mul_coeff_one, p0, p1, q0, q1]
    ring
  · rw [mul2, p0, p1, q0, q1]
    linear_combination p2 + q2

theorem OMA.solution : type_of% @OMA.S_mo_286705.main := by
  intro d n hd w hw
  have center (i : Fin (n+1)) : (n : ℝ) - 2*i.val = 0 ↔ 2*i.val = n := by
    rw [sub_eq_zero]
    constructor <;> intro h <;> exact_mod_cast h.symm
  constructor
  · rintro ⟨h1, h2⟩ i hi
    have hs : (∑ j : Fin (n+1), w j * ((n : ℝ) - 2*j.val)^2) = 0 := by
      calc
        _ = ∑ j : Fin (n+1), (2 * (w j * value d 2 n j) - w j * value d 1 n j) := by
          refine sum_congr rfl fun j _ => ?_
          obtain ⟨v1, v2⟩ := value_coeff d n hd j
          linear_combination w j * v1 - w j * v2
        _ = 0 := by rw [sum_sub_distrib, ← mul_sum, h1, h2]; ring
    have ht : w i * ((n : ℝ) - 2*i.val)^2 = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hw j) (sq_nonneg _))).mp hs i (mem_univ _)
    exact (mul_eq_zero.mp ht).resolve_right (pow_ne_zero _ (mt (center i).mp hi))
  · intro hz
    have hterm (i : Fin (n+1)) : w i * value d 1 n i = 0 ∧ w i * value d 2 n i = 0 := by
      by_cases h : 2*i.val = n
      · obtain ⟨v1, v2⟩ := value_coeff d n hd i
        rw [(center i).mpr h] at v1 v2
        simp [show value d 1 n i = 0 by linarith, show value d 2 n i = 0 by linarith]
      · simp [hz i h]
    exact ⟨sum_eq_zero (fun i _ => (hterm i).1), sum_eq_zero (fun i _ => (hterm i).2)⟩
