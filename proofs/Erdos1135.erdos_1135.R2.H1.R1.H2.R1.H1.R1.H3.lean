import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Per class `n = 2^j q + r`: the first `j` iterates of `T` are linear in `q` with fixed parities,
so `s` is explicit and the inequality is linear in `n`. -/

open Finset

lemma OMA.E1135U.tE (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    {v w : ℕ} (h : v = 2 * w) : T v = w := by
  rw [hT, if_pos (by omega)]; omega

lemma OMA.E1135U.tO (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    {v w : ℕ} (h : v = 2 * w + 1) : T v = 3 * w + 2 := by
  rw [hT, if_neg (by omega)]; omega


lemma OMA.E1135U.c3_7 (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 256 = 7) : ∃ k : ℕ,
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    T^[k] n < n ∧ s ≤ n - T^[k] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 7 := ⟨n / 256, by omega⟩
  have e0 : T^[0] n = 256 * q + 7 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : T^[1] n = 384 * q + 11 := by
    rw [Function.iterate_succ_apply', e0, OMA.E1135U.tO T hT (v := 256 * q + 7) (w := 128 * q + 3) (by ring)]; ring
  have e2 : T^[2] n = 576 * q + 17 := by
    rw [Function.iterate_succ_apply', e1, OMA.E1135U.tO T hT (v := 384 * q + 11) (w := 192 * q + 5) (by ring)]; ring
  have e3 : T^[3] n = 864 * q + 26 := by
    rw [Function.iterate_succ_apply', e2, OMA.E1135U.tO T hT (v := 576 * q + 17) (w := 288 * q + 8) (by ring)]; ring
  have e4 : T^[4] n = 432 * q + 13 := by
    rw [Function.iterate_succ_apply', e3, OMA.E1135U.tE T hT (v := 864 * q + 26) (w := 432 * q + 13) (by ring)]
  have e5 : T^[5] n = 648 * q + 20 := by
    rw [Function.iterate_succ_apply', e4, OMA.E1135U.tO T hT (v := 432 * q + 13) (w := 216 * q + 6) (by ring)]; ring
  have e6 : T^[6] n = 324 * q + 10 := by
    rw [Function.iterate_succ_apply', e5, OMA.E1135U.tE T hT (v := 648 * q + 20) (w := 324 * q + 10) (by ring)]
  have e7 : T^[7] n = 162 * q + 5 := by
    rw [Function.iterate_succ_apply', e6, OMA.E1135U.tE T hT (v := 324 * q + 10) (w := 162 * q + 5) (by ring)]
  have m0 : T^[0] n % 2 = 1 := by rw [e0]; omega
  have m1 : T^[1] n % 2 = 1 := by rw [e1]; omega
  have m2 : T^[2] n % 2 = 1 := by rw [e2]; omega
  have m3 : T^[3] n % 2 = 0 := by rw [e3]; omega
  have m4 : T^[4] n % 2 = 1 := by rw [e4]; omega
  have m5 : T^[5] n % 2 = 0 := by rw [e5]; omega
  have m6 : T^[6] n % 2 = 0 := by rw [e6]; omega
  refine ⟨7, ?_⟩
  intro s
  have hs : s = 4 := by
    simp only [s, Finset.card_filter, Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2, m3, m4, m5, m6]
    norm_num
  rw [hs, e7]
  constructor <;> omega

lemma OMA.E1135U.c3_15 (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 256 = 15) : ∃ k : ℕ,
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    T^[k] n < n ∧ s ≤ n - T^[k] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 15 := ⟨n / 256, by omega⟩
  have e0 : T^[0] n = 256 * q + 15 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : T^[1] n = 384 * q + 23 := by
    rw [Function.iterate_succ_apply', e0, OMA.E1135U.tO T hT (v := 256 * q + 15) (w := 128 * q + 7) (by ring)]; ring
  have e2 : T^[2] n = 576 * q + 35 := by
    rw [Function.iterate_succ_apply', e1, OMA.E1135U.tO T hT (v := 384 * q + 23) (w := 192 * q + 11) (by ring)]; ring
  have e3 : T^[3] n = 864 * q + 53 := by
    rw [Function.iterate_succ_apply', e2, OMA.E1135U.tO T hT (v := 576 * q + 35) (w := 288 * q + 17) (by ring)]; ring
  have e4 : T^[4] n = 1296 * q + 80 := by
    rw [Function.iterate_succ_apply', e3, OMA.E1135U.tO T hT (v := 864 * q + 53) (w := 432 * q + 26) (by ring)]; ring
  have e5 : T^[5] n = 648 * q + 40 := by
    rw [Function.iterate_succ_apply', e4, OMA.E1135U.tE T hT (v := 1296 * q + 80) (w := 648 * q + 40) (by ring)]
  have e6 : T^[6] n = 324 * q + 20 := by
    rw [Function.iterate_succ_apply', e5, OMA.E1135U.tE T hT (v := 648 * q + 40) (w := 324 * q + 20) (by ring)]
  have e7 : T^[7] n = 162 * q + 10 := by
    rw [Function.iterate_succ_apply', e6, OMA.E1135U.tE T hT (v := 324 * q + 20) (w := 162 * q + 10) (by ring)]
  have m0 : T^[0] n % 2 = 1 := by rw [e0]; omega
  have m1 : T^[1] n % 2 = 1 := by rw [e1]; omega
  have m2 : T^[2] n % 2 = 1 := by rw [e2]; omega
  have m3 : T^[3] n % 2 = 1 := by rw [e3]; omega
  have m4 : T^[4] n % 2 = 0 := by rw [e4]; omega
  have m5 : T^[5] n % 2 = 0 := by rw [e5]; omega
  have m6 : T^[6] n % 2 = 0 := by rw [e6]; omega
  refine ⟨7, ?_⟩
  intro s
  have hs : s = 4 := by
    simp only [s, Finset.card_filter, Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2, m3, m4, m5, m6]
    norm_num
  rw [hs, e7]
  constructor <;> omega

lemma OMA.E1135U.c3_39 (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 256 = 39) : ∃ k : ℕ,
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    T^[k] n < n ∧ s ≤ n - T^[k] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 39 := ⟨n / 256, by omega⟩
  have e0 : T^[0] n = 256 * q + 39 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : T^[1] n = 384 * q + 59 := by
    rw [Function.iterate_succ_apply', e0, OMA.E1135U.tO T hT (v := 256 * q + 39) (w := 128 * q + 19) (by ring)]; ring
  have e2 : T^[2] n = 576 * q + 89 := by
    rw [Function.iterate_succ_apply', e1, OMA.E1135U.tO T hT (v := 384 * q + 59) (w := 192 * q + 29) (by ring)]; ring
  have e3 : T^[3] n = 864 * q + 134 := by
    rw [Function.iterate_succ_apply', e2, OMA.E1135U.tO T hT (v := 576 * q + 89) (w := 288 * q + 44) (by ring)]; ring
  have e4 : T^[4] n = 432 * q + 67 := by
    rw [Function.iterate_succ_apply', e3, OMA.E1135U.tE T hT (v := 864 * q + 134) (w := 432 * q + 67) (by ring)]
  have e5 : T^[5] n = 648 * q + 101 := by
    rw [Function.iterate_succ_apply', e4, OMA.E1135U.tO T hT (v := 432 * q + 67) (w := 216 * q + 33) (by ring)]; ring
  have e6 : T^[6] n = 972 * q + 152 := by
    rw [Function.iterate_succ_apply', e5, OMA.E1135U.tO T hT (v := 648 * q + 101) (w := 324 * q + 50) (by ring)]; ring
  have e7 : T^[7] n = 486 * q + 76 := by
    rw [Function.iterate_succ_apply', e6, OMA.E1135U.tE T hT (v := 972 * q + 152) (w := 486 * q + 76) (by ring)]
  have e8 : T^[8] n = 243 * q + 38 := by
    rw [Function.iterate_succ_apply', e7, OMA.E1135U.tE T hT (v := 486 * q + 76) (w := 243 * q + 38) (by ring)]
  have m0 : T^[0] n % 2 = 1 := by rw [e0]; omega
  have m1 : T^[1] n % 2 = 1 := by rw [e1]; omega
  have m2 : T^[2] n % 2 = 1 := by rw [e2]; omega
  have m3 : T^[3] n % 2 = 0 := by rw [e3]; omega
  have m4 : T^[4] n % 2 = 1 := by rw [e4]; omega
  have m5 : T^[5] n % 2 = 1 := by rw [e5]; omega
  have m6 : T^[6] n % 2 = 0 := by rw [e6]; omega
  have m7 : T^[7] n % 2 = 0 := by rw [e7]; omega
  refine ⟨8, ?_⟩
  intro s
  have hs : s = 5 := by
    simp only [s, Finset.card_filter, Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2, m3, m4, m5, m6, m7]
    norm_num
  rw [hs, e8]
  constructor <;> omega

lemma OMA.E1135U.c3_59 (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 256 = 59) : ∃ k : ℕ,
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    T^[k] n < n ∧ s ≤ n - T^[k] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 59 := ⟨n / 256, by omega⟩
  have e0 : T^[0] n = 256 * q + 59 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : T^[1] n = 384 * q + 89 := by
    rw [Function.iterate_succ_apply', e0, OMA.E1135U.tO T hT (v := 256 * q + 59) (w := 128 * q + 29) (by ring)]; ring
  have e2 : T^[2] n = 576 * q + 134 := by
    rw [Function.iterate_succ_apply', e1, OMA.E1135U.tO T hT (v := 384 * q + 89) (w := 192 * q + 44) (by ring)]; ring
  have e3 : T^[3] n = 288 * q + 67 := by
    rw [Function.iterate_succ_apply', e2, OMA.E1135U.tE T hT (v := 576 * q + 134) (w := 288 * q + 67) (by ring)]
  have e4 : T^[4] n = 432 * q + 101 := by
    rw [Function.iterate_succ_apply', e3, OMA.E1135U.tO T hT (v := 288 * q + 67) (w := 144 * q + 33) (by ring)]; ring
  have e5 : T^[5] n = 648 * q + 152 := by
    rw [Function.iterate_succ_apply', e4, OMA.E1135U.tO T hT (v := 432 * q + 101) (w := 216 * q + 50) (by ring)]; ring
  have e6 : T^[6] n = 324 * q + 76 := by
    rw [Function.iterate_succ_apply', e5, OMA.E1135U.tE T hT (v := 648 * q + 152) (w := 324 * q + 76) (by ring)]
  have e7 : T^[7] n = 162 * q + 38 := by
    rw [Function.iterate_succ_apply', e6, OMA.E1135U.tE T hT (v := 324 * q + 76) (w := 162 * q + 38) (by ring)]
  have m0 : T^[0] n % 2 = 1 := by rw [e0]; omega
  have m1 : T^[1] n % 2 = 1 := by rw [e1]; omega
  have m2 : T^[2] n % 2 = 0 := by rw [e2]; omega
  have m3 : T^[3] n % 2 = 1 := by rw [e3]; omega
  have m4 : T^[4] n % 2 = 1 := by rw [e4]; omega
  have m5 : T^[5] n % 2 = 0 := by rw [e5]; omega
  have m6 : T^[6] n % 2 = 0 := by rw [e6]; omega
  refine ⟨7, ?_⟩
  intro s
  have hs : s = 4 := by
    simp only [s, Finset.card_filter, Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2, m3, m4, m5, m6]
    norm_num
  rw [hs, e7]
  constructor <;> omega

lemma OMA.E1135U.c3_79 (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 256 = 79) : ∃ k : ℕ,
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    T^[k] n < n ∧ s ≤ n - T^[k] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 79 := ⟨n / 256, by omega⟩
  have e0 : T^[0] n = 256 * q + 79 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : T^[1] n = 384 * q + 119 := by
    rw [Function.iterate_succ_apply', e0, OMA.E1135U.tO T hT (v := 256 * q + 79) (w := 128 * q + 39) (by ring)]; ring
  have e2 : T^[2] n = 576 * q + 179 := by
    rw [Function.iterate_succ_apply', e1, OMA.E1135U.tO T hT (v := 384 * q + 119) (w := 192 * q + 59) (by ring)]; ring
  have e3 : T^[3] n = 864 * q + 269 := by
    rw [Function.iterate_succ_apply', e2, OMA.E1135U.tO T hT (v := 576 * q + 179) (w := 288 * q + 89) (by ring)]; ring
  have e4 : T^[4] n = 1296 * q + 404 := by
    rw [Function.iterate_succ_apply', e3, OMA.E1135U.tO T hT (v := 864 * q + 269) (w := 432 * q + 134) (by ring)]; ring
  have e5 : T^[5] n = 648 * q + 202 := by
    rw [Function.iterate_succ_apply', e4, OMA.E1135U.tE T hT (v := 1296 * q + 404) (w := 648 * q + 202) (by ring)]
  have e6 : T^[6] n = 324 * q + 101 := by
    rw [Function.iterate_succ_apply', e5, OMA.E1135U.tE T hT (v := 648 * q + 202) (w := 324 * q + 101) (by ring)]
  have e7 : T^[7] n = 486 * q + 152 := by
    rw [Function.iterate_succ_apply', e6, OMA.E1135U.tO T hT (v := 324 * q + 101) (w := 162 * q + 50) (by ring)]; ring
  have e8 : T^[8] n = 243 * q + 76 := by
    rw [Function.iterate_succ_apply', e7, OMA.E1135U.tE T hT (v := 486 * q + 152) (w := 243 * q + 76) (by ring)]
  have m0 : T^[0] n % 2 = 1 := by rw [e0]; omega
  have m1 : T^[1] n % 2 = 1 := by rw [e1]; omega
  have m2 : T^[2] n % 2 = 1 := by rw [e2]; omega
  have m3 : T^[3] n % 2 = 1 := by rw [e3]; omega
  have m4 : T^[4] n % 2 = 0 := by rw [e4]; omega
  have m5 : T^[5] n % 2 = 0 := by rw [e5]; omega
  have m6 : T^[6] n % 2 = 1 := by rw [e6]; omega
  have m7 : T^[7] n % 2 = 0 := by rw [e7]; omega
  refine ⟨8, ?_⟩
  intro s
  have hs : s = 5 := by
    simp only [s, Finset.card_filter, Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2, m3, m4, m5, m6, m7]
    norm_num
  rw [hs, e8]
  constructor <;> omega

lemma OMA.E1135U.c3_95 (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 256 = 95) : ∃ k : ℕ,
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    T^[k] n < n ∧ s ≤ n - T^[k] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 95 := ⟨n / 256, by omega⟩
  have e0 : T^[0] n = 256 * q + 95 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : T^[1] n = 384 * q + 143 := by
    rw [Function.iterate_succ_apply', e0, OMA.E1135U.tO T hT (v := 256 * q + 95) (w := 128 * q + 47) (by ring)]; ring
  have e2 : T^[2] n = 576 * q + 215 := by
    rw [Function.iterate_succ_apply', e1, OMA.E1135U.tO T hT (v := 384 * q + 143) (w := 192 * q + 71) (by ring)]; ring
  have e3 : T^[3] n = 864 * q + 323 := by
    rw [Function.iterate_succ_apply', e2, OMA.E1135U.tO T hT (v := 576 * q + 215) (w := 288 * q + 107) (by ring)]; ring
  have e4 : T^[4] n = 1296 * q + 485 := by
    rw [Function.iterate_succ_apply', e3, OMA.E1135U.tO T hT (v := 864 * q + 323) (w := 432 * q + 161) (by ring)]; ring
  have e5 : T^[5] n = 1944 * q + 728 := by
    rw [Function.iterate_succ_apply', e4, OMA.E1135U.tO T hT (v := 1296 * q + 485) (w := 648 * q + 242) (by ring)]; ring
  have e6 : T^[6] n = 972 * q + 364 := by
    rw [Function.iterate_succ_apply', e5, OMA.E1135U.tE T hT (v := 1944 * q + 728) (w := 972 * q + 364) (by ring)]
  have e7 : T^[7] n = 486 * q + 182 := by
    rw [Function.iterate_succ_apply', e6, OMA.E1135U.tE T hT (v := 972 * q + 364) (w := 486 * q + 182) (by ring)]
  have e8 : T^[8] n = 243 * q + 91 := by
    rw [Function.iterate_succ_apply', e7, OMA.E1135U.tE T hT (v := 486 * q + 182) (w := 243 * q + 91) (by ring)]
  have m0 : T^[0] n % 2 = 1 := by rw [e0]; omega
  have m1 : T^[1] n % 2 = 1 := by rw [e1]; omega
  have m2 : T^[2] n % 2 = 1 := by rw [e2]; omega
  have m3 : T^[3] n % 2 = 1 := by rw [e3]; omega
  have m4 : T^[4] n % 2 = 1 := by rw [e4]; omega
  have m5 : T^[5] n % 2 = 0 := by rw [e5]; omega
  have m6 : T^[6] n % 2 = 0 := by rw [e6]; omega
  have m7 : T^[7] n % 2 = 0 := by rw [e7]; omega
  refine ⟨8, ?_⟩
  intro s
  have hs : s = 5 := by
    simp only [s, Finset.card_filter, Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2, m3, m4, m5, m6, m7]
    norm_num
  rw [hs, e8]
  constructor <;> omega

lemma OMA.E1135U.c3_123 (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 256 = 123) : ∃ k : ℕ,
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    T^[k] n < n ∧ s ≤ n - T^[k] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 123 := ⟨n / 256, by omega⟩
  have e0 : T^[0] n = 256 * q + 123 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : T^[1] n = 384 * q + 185 := by
    rw [Function.iterate_succ_apply', e0, OMA.E1135U.tO T hT (v := 256 * q + 123) (w := 128 * q + 61) (by ring)]; ring
  have e2 : T^[2] n = 576 * q + 278 := by
    rw [Function.iterate_succ_apply', e1, OMA.E1135U.tO T hT (v := 384 * q + 185) (w := 192 * q + 92) (by ring)]; ring
  have e3 : T^[3] n = 288 * q + 139 := by
    rw [Function.iterate_succ_apply', e2, OMA.E1135U.tE T hT (v := 576 * q + 278) (w := 288 * q + 139) (by ring)]
  have e4 : T^[4] n = 432 * q + 209 := by
    rw [Function.iterate_succ_apply', e3, OMA.E1135U.tO T hT (v := 288 * q + 139) (w := 144 * q + 69) (by ring)]; ring
  have e5 : T^[5] n = 648 * q + 314 := by
    rw [Function.iterate_succ_apply', e4, OMA.E1135U.tO T hT (v := 432 * q + 209) (w := 216 * q + 104) (by ring)]; ring
  have e6 : T^[6] n = 324 * q + 157 := by
    rw [Function.iterate_succ_apply', e5, OMA.E1135U.tE T hT (v := 648 * q + 314) (w := 324 * q + 157) (by ring)]
  have e7 : T^[7] n = 486 * q + 236 := by
    rw [Function.iterate_succ_apply', e6, OMA.E1135U.tO T hT (v := 324 * q + 157) (w := 162 * q + 78) (by ring)]; ring
  have e8 : T^[8] n = 243 * q + 118 := by
    rw [Function.iterate_succ_apply', e7, OMA.E1135U.tE T hT (v := 486 * q + 236) (w := 243 * q + 118) (by ring)]
  have m0 : T^[0] n % 2 = 1 := by rw [e0]; omega
  have m1 : T^[1] n % 2 = 1 := by rw [e1]; omega
  have m2 : T^[2] n % 2 = 0 := by rw [e2]; omega
  have m3 : T^[3] n % 2 = 1 := by rw [e3]; omega
  have m4 : T^[4] n % 2 = 1 := by rw [e4]; omega
  have m5 : T^[5] n % 2 = 0 := by rw [e5]; omega
  have m6 : T^[6] n % 2 = 1 := by rw [e6]; omega
  have m7 : T^[7] n % 2 = 0 := by rw [e7]; omega
  refine ⟨8, ?_⟩
  intro s
  have hs : s = 5 := by
    simp only [s, Finset.card_filter, Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2, m3, m4, m5, m6, m7]
    norm_num
  rw [hs, e8]
  constructor <;> omega

lemma OMA.E1135U.c3_135 (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 256 = 135) : ∃ k : ℕ,
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    T^[k] n < n ∧ s ≤ n - T^[k] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 135 := ⟨n / 256, by omega⟩
  have e0 : T^[0] n = 256 * q + 135 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : T^[1] n = 384 * q + 203 := by
    rw [Function.iterate_succ_apply', e0, OMA.E1135U.tO T hT (v := 256 * q + 135) (w := 128 * q + 67) (by ring)]; ring
  have e2 : T^[2] n = 576 * q + 305 := by
    rw [Function.iterate_succ_apply', e1, OMA.E1135U.tO T hT (v := 384 * q + 203) (w := 192 * q + 101) (by ring)]; ring
  have e3 : T^[3] n = 864 * q + 458 := by
    rw [Function.iterate_succ_apply', e2, OMA.E1135U.tO T hT (v := 576 * q + 305) (w := 288 * q + 152) (by ring)]; ring
  have e4 : T^[4] n = 432 * q + 229 := by
    rw [Function.iterate_succ_apply', e3, OMA.E1135U.tE T hT (v := 864 * q + 458) (w := 432 * q + 229) (by ring)]
  have e5 : T^[5] n = 648 * q + 344 := by
    rw [Function.iterate_succ_apply', e4, OMA.E1135U.tO T hT (v := 432 * q + 229) (w := 216 * q + 114) (by ring)]; ring
  have e6 : T^[6] n = 324 * q + 172 := by
    rw [Function.iterate_succ_apply', e5, OMA.E1135U.tE T hT (v := 648 * q + 344) (w := 324 * q + 172) (by ring)]
  have e7 : T^[7] n = 162 * q + 86 := by
    rw [Function.iterate_succ_apply', e6, OMA.E1135U.tE T hT (v := 324 * q + 172) (w := 162 * q + 86) (by ring)]
  have m0 : T^[0] n % 2 = 1 := by rw [e0]; omega
  have m1 : T^[1] n % 2 = 1 := by rw [e1]; omega
  have m2 : T^[2] n % 2 = 1 := by rw [e2]; omega
  have m3 : T^[3] n % 2 = 0 := by rw [e3]; omega
  have m4 : T^[4] n % 2 = 1 := by rw [e4]; omega
  have m5 : T^[5] n % 2 = 0 := by rw [e5]; omega
  have m6 : T^[6] n % 2 = 0 := by rw [e6]; omega
  refine ⟨7, ?_⟩
  intro s
  have hs : s = 4 := by
    simp only [s, Finset.card_filter, Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2, m3, m4, m5, m6]
    norm_num
  rw [hs, e7]
  constructor <;> omega

lemma OMA.E1135U.c3_143 (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 256 = 143) : ∃ k : ℕ,
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    T^[k] n < n ∧ s ≤ n - T^[k] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 143 := ⟨n / 256, by omega⟩
  have e0 : T^[0] n = 256 * q + 143 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : T^[1] n = 384 * q + 215 := by
    rw [Function.iterate_succ_apply', e0, OMA.E1135U.tO T hT (v := 256 * q + 143) (w := 128 * q + 71) (by ring)]; ring
  have e2 : T^[2] n = 576 * q + 323 := by
    rw [Function.iterate_succ_apply', e1, OMA.E1135U.tO T hT (v := 384 * q + 215) (w := 192 * q + 107) (by ring)]; ring
  have e3 : T^[3] n = 864 * q + 485 := by
    rw [Function.iterate_succ_apply', e2, OMA.E1135U.tO T hT (v := 576 * q + 323) (w := 288 * q + 161) (by ring)]; ring
  have e4 : T^[4] n = 1296 * q + 728 := by
    rw [Function.iterate_succ_apply', e3, OMA.E1135U.tO T hT (v := 864 * q + 485) (w := 432 * q + 242) (by ring)]; ring
  have e5 : T^[5] n = 648 * q + 364 := by
    rw [Function.iterate_succ_apply', e4, OMA.E1135U.tE T hT (v := 1296 * q + 728) (w := 648 * q + 364) (by ring)]
  have e6 : T^[6] n = 324 * q + 182 := by
    rw [Function.iterate_succ_apply', e5, OMA.E1135U.tE T hT (v := 648 * q + 364) (w := 324 * q + 182) (by ring)]
  have e7 : T^[7] n = 162 * q + 91 := by
    rw [Function.iterate_succ_apply', e6, OMA.E1135U.tE T hT (v := 324 * q + 182) (w := 162 * q + 91) (by ring)]
  have m0 : T^[0] n % 2 = 1 := by rw [e0]; omega
  have m1 : T^[1] n % 2 = 1 := by rw [e1]; omega
  have m2 : T^[2] n % 2 = 1 := by rw [e2]; omega
  have m3 : T^[3] n % 2 = 1 := by rw [e3]; omega
  have m4 : T^[4] n % 2 = 0 := by rw [e4]; omega
  have m5 : T^[5] n % 2 = 0 := by rw [e5]; omega
  have m6 : T^[6] n % 2 = 0 := by rw [e6]; omega
  refine ⟨7, ?_⟩
  intro s
  have hs : s = 4 := by
    simp only [s, Finset.card_filter, Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2, m3, m4, m5, m6]
    norm_num
  rw [hs, e7]
  constructor <;> omega

lemma OMA.E1135U.c3_175 (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 256 = 175) : ∃ k : ℕ,
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    T^[k] n < n ∧ s ≤ n - T^[k] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 175 := ⟨n / 256, by omega⟩
  have e0 : T^[0] n = 256 * q + 175 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : T^[1] n = 384 * q + 263 := by
    rw [Function.iterate_succ_apply', e0, OMA.E1135U.tO T hT (v := 256 * q + 175) (w := 128 * q + 87) (by ring)]; ring
  have e2 : T^[2] n = 576 * q + 395 := by
    rw [Function.iterate_succ_apply', e1, OMA.E1135U.tO T hT (v := 384 * q + 263) (w := 192 * q + 131) (by ring)]; ring
  have e3 : T^[3] n = 864 * q + 593 := by
    rw [Function.iterate_succ_apply', e2, OMA.E1135U.tO T hT (v := 576 * q + 395) (w := 288 * q + 197) (by ring)]; ring
  have e4 : T^[4] n = 1296 * q + 890 := by
    rw [Function.iterate_succ_apply', e3, OMA.E1135U.tO T hT (v := 864 * q + 593) (w := 432 * q + 296) (by ring)]; ring
  have e5 : T^[5] n = 648 * q + 445 := by
    rw [Function.iterate_succ_apply', e4, OMA.E1135U.tE T hT (v := 1296 * q + 890) (w := 648 * q + 445) (by ring)]
  have e6 : T^[6] n = 972 * q + 668 := by
    rw [Function.iterate_succ_apply', e5, OMA.E1135U.tO T hT (v := 648 * q + 445) (w := 324 * q + 222) (by ring)]; ring
  have e7 : T^[7] n = 486 * q + 334 := by
    rw [Function.iterate_succ_apply', e6, OMA.E1135U.tE T hT (v := 972 * q + 668) (w := 486 * q + 334) (by ring)]
  have e8 : T^[8] n = 243 * q + 167 := by
    rw [Function.iterate_succ_apply', e7, OMA.E1135U.tE T hT (v := 486 * q + 334) (w := 243 * q + 167) (by ring)]
  have m0 : T^[0] n % 2 = 1 := by rw [e0]; omega
  have m1 : T^[1] n % 2 = 1 := by rw [e1]; omega
  have m2 : T^[2] n % 2 = 1 := by rw [e2]; omega
  have m3 : T^[3] n % 2 = 1 := by rw [e3]; omega
  have m4 : T^[4] n % 2 = 0 := by rw [e4]; omega
  have m5 : T^[5] n % 2 = 1 := by rw [e5]; omega
  have m6 : T^[6] n % 2 = 0 := by rw [e6]; omega
  have m7 : T^[7] n % 2 = 0 := by rw [e7]; omega
  refine ⟨8, ?_⟩
  intro s
  have hs : s = 5 := by
    simp only [s, Finset.card_filter, Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2, m3, m4, m5, m6, m7]
    norm_num
  rw [hs, e8]
  constructor <;> omega

lemma OMA.E1135U.c3_187 (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 256 = 187) : ∃ k : ℕ,
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    T^[k] n < n ∧ s ≤ n - T^[k] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 187 := ⟨n / 256, by omega⟩
  have e0 : T^[0] n = 256 * q + 187 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : T^[1] n = 384 * q + 281 := by
    rw [Function.iterate_succ_apply', e0, OMA.E1135U.tO T hT (v := 256 * q + 187) (w := 128 * q + 93) (by ring)]; ring
  have e2 : T^[2] n = 576 * q + 422 := by
    rw [Function.iterate_succ_apply', e1, OMA.E1135U.tO T hT (v := 384 * q + 281) (w := 192 * q + 140) (by ring)]; ring
  have e3 : T^[3] n = 288 * q + 211 := by
    rw [Function.iterate_succ_apply', e2, OMA.E1135U.tE T hT (v := 576 * q + 422) (w := 288 * q + 211) (by ring)]
  have e4 : T^[4] n = 432 * q + 317 := by
    rw [Function.iterate_succ_apply', e3, OMA.E1135U.tO T hT (v := 288 * q + 211) (w := 144 * q + 105) (by ring)]; ring
  have e5 : T^[5] n = 648 * q + 476 := by
    rw [Function.iterate_succ_apply', e4, OMA.E1135U.tO T hT (v := 432 * q + 317) (w := 216 * q + 158) (by ring)]; ring
  have e6 : T^[6] n = 324 * q + 238 := by
    rw [Function.iterate_succ_apply', e5, OMA.E1135U.tE T hT (v := 648 * q + 476) (w := 324 * q + 238) (by ring)]
  have e7 : T^[7] n = 162 * q + 119 := by
    rw [Function.iterate_succ_apply', e6, OMA.E1135U.tE T hT (v := 324 * q + 238) (w := 162 * q + 119) (by ring)]
  have m0 : T^[0] n % 2 = 1 := by rw [e0]; omega
  have m1 : T^[1] n % 2 = 1 := by rw [e1]; omega
  have m2 : T^[2] n % 2 = 0 := by rw [e2]; omega
  have m3 : T^[3] n % 2 = 1 := by rw [e3]; omega
  have m4 : T^[4] n % 2 = 1 := by rw [e4]; omega
  have m5 : T^[5] n % 2 = 0 := by rw [e5]; omega
  have m6 : T^[6] n % 2 = 0 := by rw [e6]; omega
  refine ⟨7, ?_⟩
  intro s
  have hs : s = 4 := by
    simp only [s, Finset.card_filter, Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2, m3, m4, m5, m6]
    norm_num
  rw [hs, e7]
  constructor <;> omega

lemma OMA.E1135U.c3_199 (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 256 = 199) : ∃ k : ℕ,
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    T^[k] n < n ∧ s ≤ n - T^[k] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 199 := ⟨n / 256, by omega⟩
  have e0 : T^[0] n = 256 * q + 199 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : T^[1] n = 384 * q + 299 := by
    rw [Function.iterate_succ_apply', e0, OMA.E1135U.tO T hT (v := 256 * q + 199) (w := 128 * q + 99) (by ring)]; ring
  have e2 : T^[2] n = 576 * q + 449 := by
    rw [Function.iterate_succ_apply', e1, OMA.E1135U.tO T hT (v := 384 * q + 299) (w := 192 * q + 149) (by ring)]; ring
  have e3 : T^[3] n = 864 * q + 674 := by
    rw [Function.iterate_succ_apply', e2, OMA.E1135U.tO T hT (v := 576 * q + 449) (w := 288 * q + 224) (by ring)]; ring
  have e4 : T^[4] n = 432 * q + 337 := by
    rw [Function.iterate_succ_apply', e3, OMA.E1135U.tE T hT (v := 864 * q + 674) (w := 432 * q + 337) (by ring)]
  have e5 : T^[5] n = 648 * q + 506 := by
    rw [Function.iterate_succ_apply', e4, OMA.E1135U.tO T hT (v := 432 * q + 337) (w := 216 * q + 168) (by ring)]; ring
  have e6 : T^[6] n = 324 * q + 253 := by
    rw [Function.iterate_succ_apply', e5, OMA.E1135U.tE T hT (v := 648 * q + 506) (w := 324 * q + 253) (by ring)]
  have e7 : T^[7] n = 486 * q + 380 := by
    rw [Function.iterate_succ_apply', e6, OMA.E1135U.tO T hT (v := 324 * q + 253) (w := 162 * q + 126) (by ring)]; ring
  have e8 : T^[8] n = 243 * q + 190 := by
    rw [Function.iterate_succ_apply', e7, OMA.E1135U.tE T hT (v := 486 * q + 380) (w := 243 * q + 190) (by ring)]
  have m0 : T^[0] n % 2 = 1 := by rw [e0]; omega
  have m1 : T^[1] n % 2 = 1 := by rw [e1]; omega
  have m2 : T^[2] n % 2 = 1 := by rw [e2]; omega
  have m3 : T^[3] n % 2 = 0 := by rw [e3]; omega
  have m4 : T^[4] n % 2 = 1 := by rw [e4]; omega
  have m5 : T^[5] n % 2 = 0 := by rw [e5]; omega
  have m6 : T^[6] n % 2 = 1 := by rw [e6]; omega
  have m7 : T^[7] n % 2 = 0 := by rw [e7]; omega
  refine ⟨8, ?_⟩
  intro s
  have hs : s = 5 := by
    simp only [s, Finset.card_filter, Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2, m3, m4, m5, m6, m7]
    norm_num
  rw [hs, e8]
  constructor <;> omega

lemma OMA.E1135U.c3_219 (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 256 = 219) : ∃ k : ℕ,
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    T^[k] n < n ∧ s ≤ n - T^[k] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 219 := ⟨n / 256, by omega⟩
  have e0 : T^[0] n = 256 * q + 219 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : T^[1] n = 384 * q + 329 := by
    rw [Function.iterate_succ_apply', e0, OMA.E1135U.tO T hT (v := 256 * q + 219) (w := 128 * q + 109) (by ring)]; ring
  have e2 : T^[2] n = 576 * q + 494 := by
    rw [Function.iterate_succ_apply', e1, OMA.E1135U.tO T hT (v := 384 * q + 329) (w := 192 * q + 164) (by ring)]; ring
  have e3 : T^[3] n = 288 * q + 247 := by
    rw [Function.iterate_succ_apply', e2, OMA.E1135U.tE T hT (v := 576 * q + 494) (w := 288 * q + 247) (by ring)]
  have e4 : T^[4] n = 432 * q + 371 := by
    rw [Function.iterate_succ_apply', e3, OMA.E1135U.tO T hT (v := 288 * q + 247) (w := 144 * q + 123) (by ring)]; ring
  have e5 : T^[5] n = 648 * q + 557 := by
    rw [Function.iterate_succ_apply', e4, OMA.E1135U.tO T hT (v := 432 * q + 371) (w := 216 * q + 185) (by ring)]; ring
  have e6 : T^[6] n = 972 * q + 836 := by
    rw [Function.iterate_succ_apply', e5, OMA.E1135U.tO T hT (v := 648 * q + 557) (w := 324 * q + 278) (by ring)]; ring
  have e7 : T^[7] n = 486 * q + 418 := by
    rw [Function.iterate_succ_apply', e6, OMA.E1135U.tE T hT (v := 972 * q + 836) (w := 486 * q + 418) (by ring)]
  have e8 : T^[8] n = 243 * q + 209 := by
    rw [Function.iterate_succ_apply', e7, OMA.E1135U.tE T hT (v := 486 * q + 418) (w := 243 * q + 209) (by ring)]
  have m0 : T^[0] n % 2 = 1 := by rw [e0]; omega
  have m1 : T^[1] n % 2 = 1 := by rw [e1]; omega
  have m2 : T^[2] n % 2 = 0 := by rw [e2]; omega
  have m3 : T^[3] n % 2 = 1 := by rw [e3]; omega
  have m4 : T^[4] n % 2 = 1 := by rw [e4]; omega
  have m5 : T^[5] n % 2 = 1 := by rw [e5]; omega
  have m6 : T^[6] n % 2 = 0 := by rw [e6]; omega
  have m7 : T^[7] n % 2 = 0 := by rw [e7]; omega
  refine ⟨8, ?_⟩
  intro s
  have hs : s = 5 := by
    simp only [s, Finset.card_filter, Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2, m3, m4, m5, m6, m7]
    norm_num
  rw [hs, e8]
  constructor <;> omega

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H2_R1_H1_R1.H3 := by
  intro n hn _ hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact OMA.E1135U.c3_7 (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (fun v => rfl) n hn h
  · exact OMA.E1135U.c3_15 (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (fun v => rfl) n hn h
  · exact OMA.E1135U.c3_39 (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (fun v => rfl) n hn h
  · exact OMA.E1135U.c3_59 (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (fun v => rfl) n hn h
  · exact OMA.E1135U.c3_79 (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (fun v => rfl) n hn h
  · exact OMA.E1135U.c3_95 (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (fun v => rfl) n hn h
  · exact OMA.E1135U.c3_123 (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (fun v => rfl) n hn h
  · exact OMA.E1135U.c3_135 (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (fun v => rfl) n hn h
  · exact OMA.E1135U.c3_143 (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (fun v => rfl) n hn h
  · exact OMA.E1135U.c3_175 (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (fun v => rfl) n hn h
  · exact OMA.E1135U.c3_187 (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (fun v => rfl) n hn h
  · exact OMA.E1135U.c3_199 (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (fun v => rfl) n hn h
  · exact OMA.E1135U.c3_219 (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (fun v => rfl) n hn h
