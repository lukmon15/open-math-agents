import OMAReductions.R_Erdos1135_erdos_1135_R1_H2_R2
import Mathlib

/-! Stopping-time certificates: for `n = 8192 q + r` the first iterates are linear in `q` with
parities fixed by `r`, and the last one is below `n`. -/

lemma OMA.C1135.sE {v w : ℕ} (h : v = 2 * w) : CollatzConjecture.collatzStep v = w := by
  subst h; simp [CollatzConjecture.collatzStep]

lemma OMA.C1135.sO {v w : ℕ} (h : v = 2 * w + 1) :
    CollatzConjecture.collatzStep v = 3 * v + 1 := by
  subst h
  have : ¬ Even (2 * w + 1) := by rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one w
  simp [CollatzConjecture.collatzStep, this]

lemma OMA.C1135.d13_191 (n : ℕ) (h : n % 8192 = 191) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 191 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 191 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 574 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 191) (w := 4096 * q + 95) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 287 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 574) (w := 12288 * q + 287) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 862 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 287) (w := 6144 * q + 143) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 431 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 862) (w := 18432 * q + 431) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 1294 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 431) (w := 9216 * q + 215) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 647 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 1294) (w := 27648 * q + 647) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 1942 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 647) (w := 13824 * q + 323) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 971 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 1942) (w := 41472 * q + 971) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 124416 * q + 2914 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sO (v := 41472 * q + 971) (w := 20736 * q + 485) (by ring)]; ring
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 1457 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 124416 * q + 2914) (w := 62208 * q + 1457) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 186624 * q + 4372 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sO (v := 62208 * q + 1457) (w := 31104 * q + 728) (by ring)]; ring
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 2186 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 186624 * q + 4372) (w := 93312 * q + 2186) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 1093 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 2186) (w := 46656 * q + 1093) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 139968 * q + 3280 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sO (v := 46656 * q + 1093) (w := 23328 * q + 546) (by ring)]; ring
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 1640 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 139968 * q + 3280) (w := 69984 * q + 1640) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 820 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 1640) (w := 34992 * q + 820) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 410 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 820) (w := 17496 * q + 410) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 8748 * q + 205 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 17496 * q + 410) (w := 8748 * q + 205) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 616 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sO (v := 8748 * q + 205) (w := 4374 * q + 102) (by ring)]; ring
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 308 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 616) (w := 13122 * q + 308) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 154 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 308) (w := 6561 * q + 154) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_207 (n : ℕ) (h : n % 8192 = 207) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 207 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 207 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 622 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 207) (w := 4096 * q + 103) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 311 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 622) (w := 12288 * q + 311) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 934 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 311) (w := 6144 * q + 155) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 467 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 934) (w := 18432 * q + 467) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 1402 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 467) (w := 9216 * q + 233) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 701 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 1402) (w := 27648 * q + 701) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 2104 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 701) (w := 13824 * q + 350) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 1052 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 2104) (w := 41472 * q + 1052) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 526 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 1052) (w := 20736 * q + 526) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 10368 * q + 263 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 20736 * q + 526) (w := 10368 * q + 263) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 790 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sO (v := 10368 * q + 263) (w := 5184 * q + 131) (by ring)]; ring
    have e12 : CollatzConjecture.collatzStep^[12] n = 15552 * q + 395 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 31104 * q + 790) (w := 15552 * q + 395) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 1186 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 15552 * q + 395) (w := 7776 * q + 197) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 593 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 1186) (w := 23328 * q + 593) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 1780 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 23328 * q + 593) (w := 11664 * q + 296) (by ring)]; ring
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 890 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 1780) (w := 34992 * q + 890) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 445 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 890) (w := 17496 * q + 445) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 1336 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sO (v := 17496 * q + 445) (w := 8748 * q + 222) (by ring)]; ring
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 668 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 1336) (w := 26244 * q + 668) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 334 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 668) (w := 13122 * q + 334) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 167 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 334) (w := 6561 * q + 167) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_255 (n : ℕ) (h : n % 8192 = 255) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 255 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 255 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 766 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 255) (w := 4096 * q + 127) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 383 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 766) (w := 12288 * q + 383) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 1150 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 383) (w := 6144 * q + 191) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 575 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 1150) (w := 18432 * q + 575) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 1726 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 575) (w := 9216 * q + 287) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 863 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 1726) (w := 27648 * q + 863) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 2590 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 863) (w := 13824 * q + 431) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 1295 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 2590) (w := 41472 * q + 1295) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 124416 * q + 3886 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sO (v := 41472 * q + 1295) (w := 20736 * q + 647) (by ring)]; ring
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 1943 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 124416 * q + 3886) (w := 62208 * q + 1943) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 186624 * q + 5830 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sO (v := 62208 * q + 1943) (w := 31104 * q + 971) (by ring)]; ring
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 2915 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 186624 * q + 5830) (w := 93312 * q + 2915) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 279936 * q + 8746 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 93312 * q + 2915) (w := 46656 * q + 1457) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 139968 * q + 4373 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 279936 * q + 8746) (w := 139968 * q + 4373) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 419904 * q + 13120 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 139968 * q + 4373) (w := 69984 * q + 2186) (by ring)]; ring
    have e16 : CollatzConjecture.collatzStep^[16] n = 209952 * q + 6560 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 419904 * q + 13120) (w := 209952 * q + 6560) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 104976 * q + 3280 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 209952 * q + 6560) (w := 104976 * q + 3280) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 1640 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 104976 * q + 3280) (w := 52488 * q + 1640) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 820 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 1640) (w := 26244 * q + 820) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 410 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 820) (w := 13122 * q + 410) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 205 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 410) (w := 6561 * q + 205) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_303 (n : ℕ) (h : n % 8192 = 303) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 303 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 303 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 910 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 303) (w := 4096 * q + 151) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 455 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 910) (w := 12288 * q + 455) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 1366 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 455) (w := 6144 * q + 227) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 683 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 1366) (w := 18432 * q + 683) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 2050 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 683) (w := 9216 * q + 341) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 1025 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 2050) (w := 27648 * q + 1025) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 3076 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 1025) (w := 13824 * q + 512) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 1538 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 3076) (w := 41472 * q + 1538) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 769 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 1538) (w := 20736 * q + 769) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 2308 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 20736 * q + 769) (w := 10368 * q + 384) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 1154 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 2308) (w := 31104 * q + 1154) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 15552 * q + 577 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 31104 * q + 1154) (w := 15552 * q + 577) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 1732 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 15552 * q + 577) (w := 7776 * q + 288) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 866 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 1732) (w := 23328 * q + 866) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 11664 * q + 433 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 23328 * q + 866) (w := 11664 * q + 433) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 1300 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sO (v := 11664 * q + 433) (w := 5832 * q + 216) (by ring)]; ring
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 650 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 1300) (w := 17496 * q + 650) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 8748 * q + 325 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 17496 * q + 650) (w := 8748 * q + 325) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 976 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sO (v := 8748 * q + 325) (w := 4374 * q + 162) (by ring)]; ring
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 488 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 976) (w := 13122 * q + 488) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 244 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 488) (w := 6561 * q + 244) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_539 (n : ℕ) (h : n % 8192 = 539) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 539 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 539 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 1618 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 539) (w := 4096 * q + 269) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 809 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 1618) (w := 12288 * q + 809) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 2428 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 809) (w := 6144 * q + 404) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 1214 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 2428) (w := 18432 * q + 1214) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 9216 * q + 607 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sE (v := 18432 * q + 1214) (w := 9216 * q + 607) (by ring)]
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 1822 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sO (v := 9216 * q + 607) (w := 4608 * q + 303) (by ring)]; ring
    have e7 : CollatzConjecture.collatzStep^[7] n = 13824 * q + 911 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 27648 * q + 1822) (w := 13824 * q + 911) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 2734 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 13824 * q + 911) (w := 6912 * q + 455) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 1367 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 2734) (w := 20736 * q + 1367) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 4102 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 20736 * q + 1367) (w := 10368 * q + 683) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 2051 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 4102) (w := 31104 * q + 2051) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 6154 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 31104 * q + 2051) (w := 15552 * q + 1025) (by ring)]; ring
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 3077 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 6154) (w := 46656 * q + 3077) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 139968 * q + 9232 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sO (v := 46656 * q + 3077) (w := 23328 * q + 1538) (by ring)]; ring
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 4616 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 139968 * q + 9232) (w := 69984 * q + 4616) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 2308 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 4616) (w := 34992 * q + 2308) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 1154 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 2308) (w := 17496 * q + 1154) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 8748 * q + 577 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 17496 * q + 1154) (w := 8748 * q + 577) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 1732 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sO (v := 8748 * q + 577) (w := 4374 * q + 288) (by ring)]; ring
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 866 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 1732) (w := 13122 * q + 866) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 433 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 866) (w := 6561 * q + 433) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_543 (n : ℕ) (h : n % 8192 = 543) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 543 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 543 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 1630 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 543) (w := 4096 * q + 271) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 815 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 1630) (w := 12288 * q + 815) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 2446 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 815) (w := 6144 * q + 407) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 1223 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 2446) (w := 18432 * q + 1223) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 3670 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 1223) (w := 9216 * q + 611) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 1835 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 3670) (w := 27648 * q + 1835) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 5506 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 1835) (w := 13824 * q + 917) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 2753 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 5506) (w := 41472 * q + 2753) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 124416 * q + 8260 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sO (v := 41472 * q + 2753) (w := 20736 * q + 1376) (by ring)]; ring
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 4130 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 124416 * q + 8260) (w := 62208 * q + 4130) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 2065 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 4130) (w := 31104 * q + 2065) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 6196 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 31104 * q + 2065) (w := 15552 * q + 1032) (by ring)]; ring
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 3098 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 6196) (w := 46656 * q + 3098) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 1549 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 3098) (w := 23328 * q + 1549) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 4648 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 23328 * q + 1549) (w := 11664 * q + 774) (by ring)]; ring
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 2324 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 4648) (w := 34992 * q + 2324) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 1162 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 2324) (w := 17496 * q + 1162) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 8748 * q + 581 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 17496 * q + 1162) (w := 8748 * q + 581) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 1744 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sO (v := 8748 * q + 581) (w := 4374 * q + 290) (by ring)]; ring
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 872 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 1744) (w := 13122 * q + 872) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 436 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 872) (w := 6561 * q + 436) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_623 (n : ℕ) (h : n % 8192 = 623) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 623 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 623 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 1870 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 623) (w := 4096 * q + 311) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 935 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 1870) (w := 12288 * q + 935) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 2806 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 935) (w := 6144 * q + 467) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 1403 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 2806) (w := 18432 * q + 1403) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 4210 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 1403) (w := 9216 * q + 701) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 2105 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 4210) (w := 27648 * q + 2105) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 6316 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 2105) (w := 13824 * q + 1052) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 3158 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 6316) (w := 41472 * q + 3158) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 1579 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 3158) (w := 20736 * q + 1579) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 4738 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 20736 * q + 1579) (w := 10368 * q + 789) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 2369 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 4738) (w := 31104 * q + 2369) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 7108 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 31104 * q + 2369) (w := 15552 * q + 1184) (by ring)]; ring
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 3554 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 7108) (w := 46656 * q + 3554) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 1777 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 3554) (w := 23328 * q + 1777) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 5332 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 23328 * q + 1777) (w := 11664 * q + 888) (by ring)]; ring
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 2666 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 5332) (w := 34992 * q + 2666) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 1333 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 2666) (w := 17496 * q + 1333) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 4000 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sO (v := 17496 * q + 1333) (w := 8748 * q + 666) (by ring)]; ring
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 2000 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 4000) (w := 26244 * q + 2000) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 1000 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 2000) (w := 13122 * q + 1000) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 500 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 1000) (w := 6561 * q + 500) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_679 (n : ℕ) (h : n % 8192 = 679) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 679 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 679 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 2038 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 679) (w := 4096 * q + 339) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 1019 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 2038) (w := 12288 * q + 1019) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 3058 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 1019) (w := 6144 * q + 509) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 1529 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 3058) (w := 18432 * q + 1529) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 4588 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 1529) (w := 9216 * q + 764) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 2294 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 4588) (w := 27648 * q + 2294) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 13824 * q + 1147 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 27648 * q + 2294) (w := 13824 * q + 1147) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 3442 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 13824 * q + 1147) (w := 6912 * q + 573) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 1721 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 3442) (w := 20736 * q + 1721) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 5164 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 20736 * q + 1721) (w := 10368 * q + 860) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 2582 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 5164) (w := 31104 * q + 2582) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 15552 * q + 1291 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 31104 * q + 2582) (w := 15552 * q + 1291) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 3874 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 15552 * q + 1291) (w := 7776 * q + 645) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 1937 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 3874) (w := 23328 * q + 1937) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 5812 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 23328 * q + 1937) (w := 11664 * q + 968) (by ring)]; ring
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 2906 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 5812) (w := 34992 * q + 2906) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 1453 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 2906) (w := 17496 * q + 1453) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 4360 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sO (v := 17496 * q + 1453) (w := 8748 * q + 726) (by ring)]; ring
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 2180 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 4360) (w := 26244 * q + 2180) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 1090 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 2180) (w := 13122 * q + 1090) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 545 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 1090) (w := 6561 * q + 545) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_719 (n : ℕ) (h : n % 8192 = 719) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 719 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 719 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 2158 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 719) (w := 4096 * q + 359) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 1079 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 2158) (w := 12288 * q + 1079) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 3238 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 1079) (w := 6144 * q + 539) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 1619 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 3238) (w := 18432 * q + 1619) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 4858 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 1619) (w := 9216 * q + 809) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 2429 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 4858) (w := 27648 * q + 2429) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 7288 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 2429) (w := 13824 * q + 1214) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 3644 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 7288) (w := 41472 * q + 3644) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 1822 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 3644) (w := 20736 * q + 1822) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 10368 * q + 911 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 20736 * q + 1822) (w := 10368 * q + 911) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 2734 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sO (v := 10368 * q + 911) (w := 5184 * q + 455) (by ring)]; ring
    have e12 : CollatzConjecture.collatzStep^[12] n = 15552 * q + 1367 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 31104 * q + 2734) (w := 15552 * q + 1367) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 4102 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 15552 * q + 1367) (w := 7776 * q + 683) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 2051 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 4102) (w := 23328 * q + 2051) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 6154 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 23328 * q + 2051) (w := 11664 * q + 1025) (by ring)]; ring
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 3077 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 6154) (w := 34992 * q + 3077) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 104976 * q + 9232 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sO (v := 34992 * q + 3077) (w := 17496 * q + 1538) (by ring)]; ring
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 4616 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 104976 * q + 9232) (w := 52488 * q + 4616) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 2308 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 4616) (w := 26244 * q + 2308) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 1154 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 2308) (w := 13122 * q + 1154) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 577 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 1154) (w := 6561 * q + 577) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_799 (n : ℕ) (h : n % 8192 = 799) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 799 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 799 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 2398 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 799) (w := 4096 * q + 399) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 1199 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 2398) (w := 12288 * q + 1199) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 3598 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 1199) (w := 6144 * q + 599) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 1799 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 3598) (w := 18432 * q + 1799) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 5398 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 1799) (w := 9216 * q + 899) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 2699 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 5398) (w := 27648 * q + 2699) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 8098 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 2699) (w := 13824 * q + 1349) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 4049 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 8098) (w := 41472 * q + 4049) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 124416 * q + 12148 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sO (v := 41472 * q + 4049) (w := 20736 * q + 2024) (by ring)]; ring
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 6074 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 124416 * q + 12148) (w := 62208 * q + 6074) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 3037 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 6074) (w := 31104 * q + 3037) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 9112 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 31104 * q + 3037) (w := 15552 * q + 1518) (by ring)]; ring
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 4556 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 9112) (w := 46656 * q + 4556) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 2278 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 4556) (w := 23328 * q + 2278) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 11664 * q + 1139 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 23328 * q + 2278) (w := 11664 * q + 1139) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 3418 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sO (v := 11664 * q + 1139) (w := 5832 * q + 569) (by ring)]; ring
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 1709 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 3418) (w := 17496 * q + 1709) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 5128 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sO (v := 17496 * q + 1709) (w := 8748 * q + 854) (by ring)]; ring
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 2564 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 5128) (w := 26244 * q + 2564) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 1282 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 2564) (w := 13122 * q + 1282) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 641 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 1282) (w := 6561 * q + 641) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_1071 (n : ℕ) (h : n % 8192 = 1071) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 1071 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 1071 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 3214 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 1071) (w := 4096 * q + 535) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 1607 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 3214) (w := 12288 * q + 1607) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 4822 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 1607) (w := 6144 * q + 803) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 2411 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 4822) (w := 18432 * q + 2411) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 7234 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 2411) (w := 9216 * q + 1205) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 3617 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 7234) (w := 27648 * q + 3617) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 10852 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 3617) (w := 13824 * q + 1808) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 5426 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 10852) (w := 41472 * q + 5426) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 2713 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 5426) (w := 20736 * q + 2713) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 8140 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 20736 * q + 2713) (w := 10368 * q + 1356) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 4070 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 8140) (w := 31104 * q + 4070) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 15552 * q + 2035 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 31104 * q + 4070) (w := 15552 * q + 2035) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 6106 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 15552 * q + 2035) (w := 7776 * q + 1017) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 3053 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 6106) (w := 23328 * q + 3053) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 9160 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 23328 * q + 3053) (w := 11664 * q + 1526) (by ring)]; ring
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 4580 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 9160) (w := 34992 * q + 4580) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 2290 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 4580) (w := 17496 * q + 2290) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 8748 * q + 1145 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 17496 * q + 2290) (w := 8748 * q + 1145) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 3436 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sO (v := 8748 * q + 1145) (w := 4374 * q + 572) (by ring)]; ring
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 1718 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 3436) (w := 13122 * q + 1718) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 859 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 1718) (w := 6561 * q + 859) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_1135 (n : ℕ) (h : n % 8192 = 1135) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 1135 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 1135 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 3406 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 1135) (w := 4096 * q + 567) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 1703 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 3406) (w := 12288 * q + 1703) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 5110 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 1703) (w := 6144 * q + 851) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 2555 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 5110) (w := 18432 * q + 2555) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 7666 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 2555) (w := 9216 * q + 1277) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 3833 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 7666) (w := 27648 * q + 3833) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 11500 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 3833) (w := 13824 * q + 1916) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 5750 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 11500) (w := 41472 * q + 5750) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 2875 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 5750) (w := 20736 * q + 2875) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 8626 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 20736 * q + 2875) (w := 10368 * q + 1437) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 4313 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 8626) (w := 31104 * q + 4313) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 12940 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 31104 * q + 4313) (w := 15552 * q + 2156) (by ring)]; ring
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 6470 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 12940) (w := 46656 * q + 6470) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 3235 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 6470) (w := 23328 * q + 3235) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 9706 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 23328 * q + 3235) (w := 11664 * q + 1617) (by ring)]; ring
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 4853 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 9706) (w := 34992 * q + 4853) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 104976 * q + 14560 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sO (v := 34992 * q + 4853) (w := 17496 * q + 2426) (by ring)]; ring
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 7280 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 104976 * q + 14560) (w := 52488 * q + 7280) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 3640 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 7280) (w := 26244 * q + 3640) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 1820 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 3640) (w := 13122 * q + 1820) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 910 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 1820) (w := 6561 * q + 910) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_1191 (n : ℕ) (h : n % 8192 = 1191) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 1191 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 1191 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 3574 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 1191) (w := 4096 * q + 595) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 1787 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 3574) (w := 12288 * q + 1787) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 5362 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 1787) (w := 6144 * q + 893) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 2681 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 5362) (w := 18432 * q + 2681) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 8044 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 2681) (w := 9216 * q + 1340) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 4022 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 8044) (w := 27648 * q + 4022) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 13824 * q + 2011 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 27648 * q + 4022) (w := 13824 * q + 2011) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 6034 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 13824 * q + 2011) (w := 6912 * q + 1005) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 3017 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 6034) (w := 20736 * q + 3017) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 9052 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 20736 * q + 3017) (w := 10368 * q + 1508) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 4526 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 9052) (w := 31104 * q + 4526) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 15552 * q + 2263 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 31104 * q + 4526) (w := 15552 * q + 2263) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 6790 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 15552 * q + 2263) (w := 7776 * q + 1131) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 3395 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 6790) (w := 23328 * q + 3395) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 10186 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 23328 * q + 3395) (w := 11664 * q + 1697) (by ring)]; ring
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 5093 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 10186) (w := 34992 * q + 5093) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 104976 * q + 15280 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sO (v := 34992 * q + 5093) (w := 17496 * q + 2546) (by ring)]; ring
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 7640 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 104976 * q + 15280) (w := 52488 * q + 7640) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 3820 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 7640) (w := 26244 * q + 3820) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 1910 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 3820) (w := 13122 * q + 1910) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 955 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 1910) (w := 6561 * q + 955) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_1215 (n : ℕ) (h : n % 8192 = 1215) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 1215 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 1215 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 3646 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 1215) (w := 4096 * q + 607) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 1823 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 3646) (w := 12288 * q + 1823) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 5470 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 1823) (w := 6144 * q + 911) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 2735 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 5470) (w := 18432 * q + 2735) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 8206 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 2735) (w := 9216 * q + 1367) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 4103 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 8206) (w := 27648 * q + 4103) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 12310 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 4103) (w := 13824 * q + 2051) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 6155 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 12310) (w := 41472 * q + 6155) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 124416 * q + 18466 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sO (v := 41472 * q + 6155) (w := 20736 * q + 3077) (by ring)]; ring
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 9233 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 124416 * q + 18466) (w := 62208 * q + 9233) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 186624 * q + 27700 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sO (v := 62208 * q + 9233) (w := 31104 * q + 4616) (by ring)]; ring
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 13850 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 186624 * q + 27700) (w := 93312 * q + 13850) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 6925 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 13850) (w := 46656 * q + 6925) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 139968 * q + 20776 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sO (v := 46656 * q + 6925) (w := 23328 * q + 3462) (by ring)]; ring
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 10388 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 139968 * q + 20776) (w := 69984 * q + 10388) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 5194 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 10388) (w := 34992 * q + 5194) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 2597 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 5194) (w := 17496 * q + 2597) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 7792 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sO (v := 17496 * q + 2597) (w := 8748 * q + 1298) (by ring)]; ring
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 3896 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 7792) (w := 26244 * q + 3896) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 1948 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 3896) (w := 13122 * q + 1948) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 974 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 1948) (w := 6561 * q + 974) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_1247 (n : ℕ) (h : n % 8192 = 1247) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 1247 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 1247 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 3742 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 1247) (w := 4096 * q + 623) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 1871 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 3742) (w := 12288 * q + 1871) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 5614 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 1871) (w := 6144 * q + 935) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 2807 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 5614) (w := 18432 * q + 2807) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 8422 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 2807) (w := 9216 * q + 1403) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 4211 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 8422) (w := 27648 * q + 4211) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 12634 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 4211) (w := 13824 * q + 2105) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 6317 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 12634) (w := 41472 * q + 6317) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 124416 * q + 18952 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sO (v := 41472 * q + 6317) (w := 20736 * q + 3158) (by ring)]; ring
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 9476 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 124416 * q + 18952) (w := 62208 * q + 9476) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 4738 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 9476) (w := 31104 * q + 4738) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 15552 * q + 2369 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 31104 * q + 4738) (w := 15552 * q + 2369) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 7108 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 15552 * q + 2369) (w := 7776 * q + 1184) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 3554 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 7108) (w := 23328 * q + 3554) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 11664 * q + 1777 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 23328 * q + 3554) (w := 11664 * q + 1777) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 5332 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sO (v := 11664 * q + 1777) (w := 5832 * q + 888) (by ring)]; ring
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 2666 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 5332) (w := 17496 * q + 2666) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 8748 * q + 1333 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 17496 * q + 2666) (w := 8748 * q + 1333) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 4000 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sO (v := 8748 * q + 1333) (w := 4374 * q + 666) (by ring)]; ring
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 2000 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 4000) (w := 13122 * q + 2000) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 1000 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 2000) (w := 6561 * q + 1000) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_1327 (n : ℕ) (h : n % 8192 = 1327) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 1327 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 1327 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 3982 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 1327) (w := 4096 * q + 663) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 1991 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 3982) (w := 12288 * q + 1991) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 5974 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 1991) (w := 6144 * q + 995) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 2987 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 5974) (w := 18432 * q + 2987) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 8962 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 2987) (w := 9216 * q + 1493) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 4481 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 8962) (w := 27648 * q + 4481) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 13444 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 4481) (w := 13824 * q + 2240) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 6722 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 13444) (w := 41472 * q + 6722) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 3361 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 6722) (w := 20736 * q + 3361) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 10084 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 20736 * q + 3361) (w := 10368 * q + 1680) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 5042 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 10084) (w := 31104 * q + 5042) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 15552 * q + 2521 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 31104 * q + 5042) (w := 15552 * q + 2521) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 7564 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 15552 * q + 2521) (w := 7776 * q + 1260) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 3782 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 7564) (w := 23328 * q + 3782) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 11664 * q + 1891 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 23328 * q + 3782) (w := 11664 * q + 1891) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 5674 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sO (v := 11664 * q + 1891) (w := 5832 * q + 945) (by ring)]; ring
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 2837 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 5674) (w := 17496 * q + 2837) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 8512 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sO (v := 17496 * q + 2837) (w := 8748 * q + 1418) (by ring)]; ring
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 4256 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 8512) (w := 26244 * q + 4256) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 2128 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 4256) (w := 13122 * q + 2128) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 1064 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 2128) (w := 6561 * q + 1064) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_1563 (n : ℕ) (h : n % 8192 = 1563) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 1563 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 1563 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 4690 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 1563) (w := 4096 * q + 781) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 2345 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 4690) (w := 12288 * q + 2345) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 7036 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 2345) (w := 6144 * q + 1172) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 3518 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 7036) (w := 18432 * q + 3518) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 9216 * q + 1759 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sE (v := 18432 * q + 3518) (w := 9216 * q + 1759) (by ring)]
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 5278 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sO (v := 9216 * q + 1759) (w := 4608 * q + 879) (by ring)]; ring
    have e7 : CollatzConjecture.collatzStep^[7] n = 13824 * q + 2639 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 27648 * q + 5278) (w := 13824 * q + 2639) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 7918 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 13824 * q + 2639) (w := 6912 * q + 1319) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 3959 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 7918) (w := 20736 * q + 3959) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 11878 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 20736 * q + 3959) (w := 10368 * q + 1979) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 5939 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 11878) (w := 31104 * q + 5939) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 17818 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 31104 * q + 5939) (w := 15552 * q + 2969) (by ring)]; ring
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 8909 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 17818) (w := 46656 * q + 8909) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 139968 * q + 26728 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sO (v := 46656 * q + 8909) (w := 23328 * q + 4454) (by ring)]; ring
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 13364 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 139968 * q + 26728) (w := 69984 * q + 13364) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 6682 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 13364) (w := 34992 * q + 6682) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 3341 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 6682) (w := 17496 * q + 3341) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 10024 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sO (v := 17496 * q + 3341) (w := 8748 * q + 1670) (by ring)]; ring
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 5012 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 10024) (w := 26244 * q + 5012) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 2506 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 5012) (w := 13122 * q + 2506) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 1253 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 2506) (w := 6561 * q + 1253) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_1567 (n : ℕ) (h : n % 8192 = 1567) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 1567 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 1567 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 4702 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 1567) (w := 4096 * q + 783) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 2351 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 4702) (w := 12288 * q + 2351) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 7054 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 2351) (w := 6144 * q + 1175) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 3527 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 7054) (w := 18432 * q + 3527) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 10582 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 3527) (w := 9216 * q + 1763) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 5291 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 10582) (w := 27648 * q + 5291) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 15874 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 5291) (w := 13824 * q + 2645) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 7937 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 15874) (w := 41472 * q + 7937) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 124416 * q + 23812 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sO (v := 41472 * q + 7937) (w := 20736 * q + 3968) (by ring)]; ring
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 11906 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 124416 * q + 23812) (w := 62208 * q + 11906) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 5953 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 11906) (w := 31104 * q + 5953) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 17860 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 31104 * q + 5953) (w := 15552 * q + 2976) (by ring)]; ring
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 8930 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 17860) (w := 46656 * q + 8930) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 4465 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 8930) (w := 23328 * q + 4465) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 13396 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 23328 * q + 4465) (w := 11664 * q + 2232) (by ring)]; ring
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 6698 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 13396) (w := 34992 * q + 6698) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 3349 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 6698) (w := 17496 * q + 3349) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 10048 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sO (v := 17496 * q + 3349) (w := 8748 * q + 1674) (by ring)]; ring
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 5024 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 10048) (w := 26244 * q + 5024) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 2512 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 5024) (w := 13122 * q + 2512) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 1256 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 2512) (w := 6561 * q + 1256) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_1727 (n : ℕ) (h : n % 8192 = 1727) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 1727 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 1727 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 5182 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 1727) (w := 4096 * q + 863) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 2591 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 5182) (w := 12288 * q + 2591) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 7774 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 2591) (w := 6144 * q + 1295) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 3887 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 7774) (w := 18432 * q + 3887) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 11662 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 3887) (w := 9216 * q + 1943) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 5831 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 11662) (w := 27648 * q + 5831) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 17494 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 5831) (w := 13824 * q + 2915) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 8747 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 17494) (w := 41472 * q + 8747) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 124416 * q + 26242 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sO (v := 41472 * q + 8747) (w := 20736 * q + 4373) (by ring)]; ring
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 13121 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 124416 * q + 26242) (w := 62208 * q + 13121) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 186624 * q + 39364 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sO (v := 62208 * q + 13121) (w := 31104 * q + 6560) (by ring)]; ring
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 19682 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 186624 * q + 39364) (w := 93312 * q + 19682) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 9841 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 19682) (w := 46656 * q + 9841) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 139968 * q + 29524 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sO (v := 46656 * q + 9841) (w := 23328 * q + 4920) (by ring)]; ring
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 14762 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 139968 * q + 29524) (w := 69984 * q + 14762) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 7381 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 14762) (w := 34992 * q + 7381) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 104976 * q + 22144 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sO (v := 34992 * q + 7381) (w := 17496 * q + 3690) (by ring)]; ring
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 11072 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 104976 * q + 22144) (w := 52488 * q + 11072) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 5536 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 11072) (w := 26244 * q + 5536) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 2768 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 5536) (w := 13122 * q + 2768) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 1384 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 2768) (w := 6561 * q + 1384) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_1983 (n : ℕ) (h : n % 8192 = 1983) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 1983 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 1983 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 5950 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 1983) (w := 4096 * q + 991) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 2975 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 5950) (w := 12288 * q + 2975) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 8926 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 2975) (w := 6144 * q + 1487) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 4463 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 8926) (w := 18432 * q + 4463) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 13390 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 4463) (w := 9216 * q + 2231) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 6695 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 13390) (w := 27648 * q + 6695) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 20086 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 6695) (w := 13824 * q + 3347) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 10043 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 20086) (w := 41472 * q + 10043) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 124416 * q + 30130 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sO (v := 41472 * q + 10043) (w := 20736 * q + 5021) (by ring)]; ring
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 15065 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 124416 * q + 30130) (w := 62208 * q + 15065) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 186624 * q + 45196 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sO (v := 62208 * q + 15065) (w := 31104 * q + 7532) (by ring)]; ring
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 22598 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 186624 * q + 45196) (w := 93312 * q + 22598) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 11299 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 22598) (w := 46656 * q + 11299) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 139968 * q + 33898 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sO (v := 46656 * q + 11299) (w := 23328 * q + 5649) (by ring)]; ring
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 16949 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 139968 * q + 33898) (w := 69984 * q + 16949) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 209952 * q + 50848 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sO (v := 69984 * q + 16949) (w := 34992 * q + 8474) (by ring)]; ring
    have e17 : CollatzConjecture.collatzStep^[17] n = 104976 * q + 25424 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 209952 * q + 50848) (w := 104976 * q + 25424) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 12712 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 104976 * q + 25424) (w := 52488 * q + 12712) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 6356 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 12712) (w := 26244 * q + 6356) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 3178 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 6356) (w := 13122 * q + 3178) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 1589 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 3178) (w := 6561 * q + 1589) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_2015 (n : ℕ) (h : n % 8192 = 2015) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 2015 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 2015 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 6046 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 2015) (w := 4096 * q + 1007) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 3023 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 6046) (w := 12288 * q + 3023) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 9070 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 3023) (w := 6144 * q + 1511) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 4535 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 9070) (w := 18432 * q + 4535) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 13606 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 4535) (w := 9216 * q + 2267) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 6803 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 13606) (w := 27648 * q + 6803) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 20410 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 6803) (w := 13824 * q + 3401) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 10205 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 20410) (w := 41472 * q + 10205) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 124416 * q + 30616 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sO (v := 41472 * q + 10205) (w := 20736 * q + 5102) (by ring)]; ring
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 15308 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 124416 * q + 30616) (w := 62208 * q + 15308) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 7654 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 15308) (w := 31104 * q + 7654) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 15552 * q + 3827 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 31104 * q + 7654) (w := 15552 * q + 3827) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 11482 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 15552 * q + 3827) (w := 7776 * q + 1913) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 5741 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 11482) (w := 23328 * q + 5741) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 17224 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 23328 * q + 5741) (w := 11664 * q + 2870) (by ring)]; ring
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 8612 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 17224) (w := 34992 * q + 8612) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 4306 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 8612) (w := 17496 * q + 4306) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 8748 * q + 2153 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 17496 * q + 4306) (w := 8748 * q + 2153) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 6460 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sO (v := 8748 * q + 2153) (w := 4374 * q + 1076) (by ring)]; ring
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 3230 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 6460) (w := 13122 * q + 3230) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 1615 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 3230) (w := 6561 * q + 1615) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_2075 (n : ℕ) (h : n % 8192 = 2075) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 2075 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 2075 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 6226 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 2075) (w := 4096 * q + 1037) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 3113 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 6226) (w := 12288 * q + 3113) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 9340 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 3113) (w := 6144 * q + 1556) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 4670 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 9340) (w := 18432 * q + 4670) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 9216 * q + 2335 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sE (v := 18432 * q + 4670) (w := 9216 * q + 2335) (by ring)]
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 7006 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sO (v := 9216 * q + 2335) (w := 4608 * q + 1167) (by ring)]; ring
    have e7 : CollatzConjecture.collatzStep^[7] n = 13824 * q + 3503 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 27648 * q + 7006) (w := 13824 * q + 3503) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 10510 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 13824 * q + 3503) (w := 6912 * q + 1751) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 5255 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 10510) (w := 20736 * q + 5255) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 15766 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 20736 * q + 5255) (w := 10368 * q + 2627) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 7883 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 15766) (w := 31104 * q + 7883) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 23650 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 31104 * q + 7883) (w := 15552 * q + 3941) (by ring)]; ring
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 11825 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 23650) (w := 46656 * q + 11825) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 139968 * q + 35476 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sO (v := 46656 * q + 11825) (w := 23328 * q + 5912) (by ring)]; ring
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 17738 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 139968 * q + 35476) (w := 69984 * q + 17738) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 8869 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 17738) (w := 34992 * q + 8869) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 104976 * q + 26608 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sO (v := 34992 * q + 8869) (w := 17496 * q + 4434) (by ring)]; ring
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 13304 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 104976 * q + 26608) (w := 52488 * q + 13304) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 6652 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 13304) (w := 26244 * q + 6652) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 3326 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 6652) (w := 13122 * q + 3326) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 1663 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 3326) (w := 6561 * q + 1663) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_2079 (n : ℕ) (h : n % 8192 = 2079) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 2079 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 2079 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 6238 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 2079) (w := 4096 * q + 1039) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 3119 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 6238) (w := 12288 * q + 3119) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 9358 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 3119) (w := 6144 * q + 1559) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 4679 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 9358) (w := 18432 * q + 4679) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 14038 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 4679) (w := 9216 * q + 2339) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 7019 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 14038) (w := 27648 * q + 7019) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 21058 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 7019) (w := 13824 * q + 3509) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 10529 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 21058) (w := 41472 * q + 10529) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 124416 * q + 31588 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sO (v := 41472 * q + 10529) (w := 20736 * q + 5264) (by ring)]; ring
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 15794 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 124416 * q + 31588) (w := 62208 * q + 15794) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 7897 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 15794) (w := 31104 * q + 7897) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 23692 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 31104 * q + 7897) (w := 15552 * q + 3948) (by ring)]; ring
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 11846 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 23692) (w := 46656 * q + 11846) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 5923 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 11846) (w := 23328 * q + 5923) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 17770 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 23328 * q + 5923) (w := 11664 * q + 2961) (by ring)]; ring
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 8885 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 17770) (w := 34992 * q + 8885) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 104976 * q + 26656 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sO (v := 34992 * q + 8885) (w := 17496 * q + 4442) (by ring)]; ring
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 13328 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 104976 * q + 26656) (w := 52488 * q + 13328) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 6664 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 13328) (w := 26244 * q + 6664) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 3332 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 6664) (w := 13122 * q + 3332) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 1666 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 3332) (w := 6561 * q + 1666) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_2095 (n : ℕ) (h : n % 8192 = 2095) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 2095 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 2095 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 6286 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 2095) (w := 4096 * q + 1047) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 3143 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 6286) (w := 12288 * q + 3143) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 9430 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 3143) (w := 6144 * q + 1571) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 4715 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 9430) (w := 18432 * q + 4715) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 14146 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 4715) (w := 9216 * q + 2357) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 7073 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 14146) (w := 27648 * q + 7073) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 21220 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 7073) (w := 13824 * q + 3536) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 10610 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 21220) (w := 41472 * q + 10610) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 5305 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 10610) (w := 20736 * q + 5305) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 15916 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 20736 * q + 5305) (w := 10368 * q + 2652) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 7958 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 15916) (w := 31104 * q + 7958) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 15552 * q + 3979 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 31104 * q + 7958) (w := 15552 * q + 3979) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 11938 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 15552 * q + 3979) (w := 7776 * q + 1989) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 5969 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 11938) (w := 23328 * q + 5969) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 17908 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 23328 * q + 5969) (w := 11664 * q + 2984) (by ring)]; ring
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 8954 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 17908) (w := 34992 * q + 8954) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 4477 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 8954) (w := 17496 * q + 4477) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 13432 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sO (v := 17496 * q + 4477) (w := 8748 * q + 2238) (by ring)]; ring
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 6716 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 13432) (w := 26244 * q + 6716) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 3358 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 6716) (w := 13122 * q + 3358) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 1679 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 3358) (w := 6561 * q + 1679) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_2271 (n : ℕ) (h : n % 8192 = 2271) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 2271 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 2271 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 6814 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 2271) (w := 4096 * q + 1135) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 3407 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 6814) (w := 12288 * q + 3407) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 10222 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 3407) (w := 6144 * q + 1703) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 5111 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 10222) (w := 18432 * q + 5111) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 15334 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 5111) (w := 9216 * q + 2555) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 7667 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 15334) (w := 27648 * q + 7667) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 23002 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 7667) (w := 13824 * q + 3833) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 11501 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 23002) (w := 41472 * q + 11501) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 124416 * q + 34504 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sO (v := 41472 * q + 11501) (w := 20736 * q + 5750) (by ring)]; ring
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 17252 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 124416 * q + 34504) (w := 62208 * q + 17252) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 8626 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 17252) (w := 31104 * q + 8626) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 15552 * q + 4313 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 31104 * q + 8626) (w := 15552 * q + 4313) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 12940 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 15552 * q + 4313) (w := 7776 * q + 2156) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 6470 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 12940) (w := 23328 * q + 6470) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 11664 * q + 3235 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 23328 * q + 6470) (w := 11664 * q + 3235) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 9706 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sO (v := 11664 * q + 3235) (w := 5832 * q + 1617) (by ring)]; ring
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 4853 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 9706) (w := 17496 * q + 4853) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 14560 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sO (v := 17496 * q + 4853) (w := 8748 * q + 2426) (by ring)]; ring
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 7280 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 14560) (w := 26244 * q + 7280) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 3640 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 7280) (w := 13122 * q + 3640) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 1820 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 3640) (w := 6561 * q + 1820) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_2331 (n : ℕ) (h : n % 8192 = 2331) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 2331 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 2331 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 6994 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 2331) (w := 4096 * q + 1165) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 3497 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 6994) (w := 12288 * q + 3497) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 10492 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 3497) (w := 6144 * q + 1748) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 5246 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 10492) (w := 18432 * q + 5246) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 9216 * q + 2623 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sE (v := 18432 * q + 5246) (w := 9216 * q + 2623) (by ring)]
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 7870 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sO (v := 9216 * q + 2623) (w := 4608 * q + 1311) (by ring)]; ring
    have e7 : CollatzConjecture.collatzStep^[7] n = 13824 * q + 3935 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 27648 * q + 7870) (w := 13824 * q + 3935) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 11806 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 13824 * q + 3935) (w := 6912 * q + 1967) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 5903 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 11806) (w := 20736 * q + 5903) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 17710 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 20736 * q + 5903) (w := 10368 * q + 2951) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 8855 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 17710) (w := 31104 * q + 8855) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 26566 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 31104 * q + 8855) (w := 15552 * q + 4427) (by ring)]; ring
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 13283 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 26566) (w := 46656 * q + 13283) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 139968 * q + 39850 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sO (v := 46656 * q + 13283) (w := 23328 * q + 6641) (by ring)]; ring
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 19925 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 139968 * q + 39850) (w := 69984 * q + 19925) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 209952 * q + 59776 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sO (v := 69984 * q + 19925) (w := 34992 * q + 9962) (by ring)]; ring
    have e17 : CollatzConjecture.collatzStep^[17] n = 104976 * q + 29888 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 209952 * q + 59776) (w := 104976 * q + 29888) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 14944 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 104976 * q + 29888) (w := 52488 * q + 14944) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 7472 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 14944) (w := 26244 * q + 7472) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 3736 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 7472) (w := 13122 * q + 3736) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 1868 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 3736) (w := 6561 * q + 1868) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_2431 (n : ℕ) (h : n % 8192 = 2431) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 2431 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 2431 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 7294 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 2431) (w := 4096 * q + 1215) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 3647 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 7294) (w := 12288 * q + 3647) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 10942 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 3647) (w := 6144 * q + 1823) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 5471 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 10942) (w := 18432 * q + 5471) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 16414 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 5471) (w := 9216 * q + 2735) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 8207 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 16414) (w := 27648 * q + 8207) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 24622 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 8207) (w := 13824 * q + 4103) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 12311 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 24622) (w := 41472 * q + 12311) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 124416 * q + 36934 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sO (v := 41472 * q + 12311) (w := 20736 * q + 6155) (by ring)]; ring
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 18467 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 124416 * q + 36934) (w := 62208 * q + 18467) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 186624 * q + 55402 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sO (v := 62208 * q + 18467) (w := 31104 * q + 9233) (by ring)]; ring
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 27701 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 186624 * q + 55402) (w := 93312 * q + 27701) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 279936 * q + 83104 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 93312 * q + 27701) (w := 46656 * q + 13850) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 139968 * q + 41552 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 279936 * q + 83104) (w := 139968 * q + 41552) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 20776 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 139968 * q + 41552) (w := 69984 * q + 20776) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 10388 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 20776) (w := 34992 * q + 10388) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 5194 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 10388) (w := 17496 * q + 5194) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 8748 * q + 2597 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 17496 * q + 5194) (w := 8748 * q + 2597) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 7792 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sO (v := 8748 * q + 2597) (w := 4374 * q + 1298) (by ring)]; ring
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 3896 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 7792) (w := 13122 * q + 3896) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 1948 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 3896) (w := 6561 * q + 1948) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_2607 (n : ℕ) (h : n % 8192 = 2607) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 2607 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 2607 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 7822 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 2607) (w := 4096 * q + 1303) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 3911 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 7822) (w := 12288 * q + 3911) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 11734 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 3911) (w := 6144 * q + 1955) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 5867 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 11734) (w := 18432 * q + 5867) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 17602 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 5867) (w := 9216 * q + 2933) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 8801 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 17602) (w := 27648 * q + 8801) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 26404 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 8801) (w := 13824 * q + 4400) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 13202 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 26404) (w := 41472 * q + 13202) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 6601 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 13202) (w := 20736 * q + 6601) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 19804 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 20736 * q + 6601) (w := 10368 * q + 3300) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 9902 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 19804) (w := 31104 * q + 9902) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 15552 * q + 4951 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 31104 * q + 9902) (w := 15552 * q + 4951) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 14854 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 15552 * q + 4951) (w := 7776 * q + 2475) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 7427 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 14854) (w := 23328 * q + 7427) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 22282 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 23328 * q + 7427) (w := 11664 * q + 3713) (by ring)]; ring
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 11141 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 22282) (w := 34992 * q + 11141) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 104976 * q + 33424 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sO (v := 34992 * q + 11141) (w := 17496 * q + 5570) (by ring)]; ring
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 16712 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 104976 * q + 33424) (w := 52488 * q + 16712) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 8356 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 16712) (w := 26244 * q + 8356) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 4178 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 8356) (w := 13122 * q + 4178) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 2089 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 4178) (w := 6561 * q + 2089) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_2663 (n : ℕ) (h : n % 8192 = 2663) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 2663 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 2663 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 7990 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 2663) (w := 4096 * q + 1331) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 3995 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 7990) (w := 12288 * q + 3995) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 11986 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 3995) (w := 6144 * q + 1997) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 5993 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 11986) (w := 18432 * q + 5993) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 17980 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 5993) (w := 9216 * q + 2996) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 8990 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 17980) (w := 27648 * q + 8990) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 13824 * q + 4495 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 27648 * q + 8990) (w := 13824 * q + 4495) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 13486 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 13824 * q + 4495) (w := 6912 * q + 2247) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 6743 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 13486) (w := 20736 * q + 6743) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 20230 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 20736 * q + 6743) (w := 10368 * q + 3371) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 10115 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 20230) (w := 31104 * q + 10115) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 30346 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 31104 * q + 10115) (w := 15552 * q + 5057) (by ring)]; ring
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 15173 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 30346) (w := 46656 * q + 15173) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 139968 * q + 45520 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sO (v := 46656 * q + 15173) (w := 23328 * q + 7586) (by ring)]; ring
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 22760 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 139968 * q + 45520) (w := 69984 * q + 22760) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 11380 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 22760) (w := 34992 * q + 11380) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 5690 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 11380) (w := 17496 * q + 5690) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 8748 * q + 2845 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 17496 * q + 5690) (w := 8748 * q + 2845) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 8536 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sO (v := 8748 * q + 2845) (w := 4374 * q + 1422) (by ring)]; ring
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 4268 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 8536) (w := 13122 * q + 4268) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 2134 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 4268) (w := 6561 * q + 2134) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_3039 (n : ℕ) (h : n % 8192 = 3039) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 3039 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 3039 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 9118 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 3039) (w := 4096 * q + 1519) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 4559 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 9118) (w := 12288 * q + 4559) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 13678 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 4559) (w := 6144 * q + 2279) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 6839 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 13678) (w := 18432 * q + 6839) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 20518 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 6839) (w := 9216 * q + 3419) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 10259 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 20518) (w := 27648 * q + 10259) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 30778 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 10259) (w := 13824 * q + 5129) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 15389 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 30778) (w := 41472 * q + 15389) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 124416 * q + 46168 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sO (v := 41472 * q + 15389) (w := 20736 * q + 7694) (by ring)]; ring
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 23084 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 124416 * q + 46168) (w := 62208 * q + 23084) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 11542 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 23084) (w := 31104 * q + 11542) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 15552 * q + 5771 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 31104 * q + 11542) (w := 15552 * q + 5771) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 17314 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 15552 * q + 5771) (w := 7776 * q + 2885) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 8657 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 17314) (w := 23328 * q + 8657) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 25972 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 23328 * q + 8657) (w := 11664 * q + 4328) (by ring)]; ring
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 12986 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 25972) (w := 34992 * q + 12986) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 6493 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 12986) (w := 17496 * q + 6493) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 19480 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sO (v := 17496 * q + 6493) (w := 8748 * q + 3246) (by ring)]; ring
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 9740 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 19480) (w := 26244 * q + 9740) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 4870 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 9740) (w := 13122 * q + 4870) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 2435 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 4870) (w := 6561 * q + 2435) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_3067 (n : ℕ) (h : n % 8192 = 3067) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 3067 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 3067 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 9202 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 3067) (w := 4096 * q + 1533) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 4601 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 9202) (w := 12288 * q + 4601) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 13804 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 4601) (w := 6144 * q + 2300) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 6902 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 13804) (w := 18432 * q + 6902) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 9216 * q + 3451 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sE (v := 18432 * q + 6902) (w := 9216 * q + 3451) (by ring)]
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 10354 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sO (v := 9216 * q + 3451) (w := 4608 * q + 1725) (by ring)]; ring
    have e7 : CollatzConjecture.collatzStep^[7] n = 13824 * q + 5177 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 27648 * q + 10354) (w := 13824 * q + 5177) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 15532 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 13824 * q + 5177) (w := 6912 * q + 2588) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 7766 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 15532) (w := 20736 * q + 7766) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 10368 * q + 3883 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 20736 * q + 7766) (w := 10368 * q + 3883) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 11650 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sO (v := 10368 * q + 3883) (w := 5184 * q + 1941) (by ring)]; ring
    have e12 : CollatzConjecture.collatzStep^[12] n = 15552 * q + 5825 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 31104 * q + 11650) (w := 15552 * q + 5825) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 17476 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 15552 * q + 5825) (w := 7776 * q + 2912) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 8738 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 17476) (w := 23328 * q + 8738) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 11664 * q + 4369 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 23328 * q + 8738) (w := 11664 * q + 4369) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 13108 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sO (v := 11664 * q + 4369) (w := 5832 * q + 2184) (by ring)]; ring
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 6554 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 13108) (w := 17496 * q + 6554) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 8748 * q + 3277 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 17496 * q + 6554) (w := 8748 * q + 3277) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 9832 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sO (v := 8748 * q + 3277) (w := 4374 * q + 1638) (by ring)]; ring
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 4916 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 9832) (w := 13122 * q + 4916) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 2458 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 4916) (w := 6561 * q + 2458) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_3135 (n : ℕ) (h : n % 8192 = 3135) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 3135 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 3135 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 9406 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 3135) (w := 4096 * q + 1567) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 4703 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 9406) (w := 12288 * q + 4703) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 14110 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 4703) (w := 6144 * q + 2351) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 7055 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 14110) (w := 18432 * q + 7055) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 21166 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 7055) (w := 9216 * q + 3527) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 10583 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 21166) (w := 27648 * q + 10583) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 31750 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 10583) (w := 13824 * q + 5291) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 15875 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 31750) (w := 41472 * q + 15875) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 124416 * q + 47626 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sO (v := 41472 * q + 15875) (w := 20736 * q + 7937) (by ring)]; ring
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 23813 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 124416 * q + 47626) (w := 62208 * q + 23813) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 186624 * q + 71440 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sO (v := 62208 * q + 23813) (w := 31104 * q + 11906) (by ring)]; ring
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 35720 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 186624 * q + 71440) (w := 93312 * q + 35720) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 17860 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 35720) (w := 46656 * q + 17860) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 8930 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 17860) (w := 23328 * q + 8930) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 11664 * q + 4465 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 23328 * q + 8930) (w := 11664 * q + 4465) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 13396 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sO (v := 11664 * q + 4465) (w := 5832 * q + 2232) (by ring)]; ring
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 6698 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 13396) (w := 17496 * q + 6698) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 8748 * q + 3349 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 17496 * q + 6698) (w := 8748 * q + 3349) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 10048 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sO (v := 8748 * q + 3349) (w := 4374 * q + 1674) (by ring)]; ring
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 5024 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 10048) (w := 13122 * q + 5024) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 2512 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 5024) (w := 6561 * q + 2512) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_3455 (n : ℕ) (h : n % 8192 = 3455) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 3455 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 3455 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 10366 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 3455) (w := 4096 * q + 1727) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 5183 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 10366) (w := 12288 * q + 5183) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 15550 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 5183) (w := 6144 * q + 2591) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 7775 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 15550) (w := 18432 * q + 7775) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 23326 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 7775) (w := 9216 * q + 3887) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 11663 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 23326) (w := 27648 * q + 11663) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 34990 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 11663) (w := 13824 * q + 5831) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 17495 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 34990) (w := 41472 * q + 17495) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 124416 * q + 52486 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sO (v := 41472 * q + 17495) (w := 20736 * q + 8747) (by ring)]; ring
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 26243 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 124416 * q + 52486) (w := 62208 * q + 26243) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 186624 * q + 78730 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sO (v := 62208 * q + 26243) (w := 31104 * q + 13121) (by ring)]; ring
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 39365 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 186624 * q + 78730) (w := 93312 * q + 39365) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 279936 * q + 118096 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 93312 * q + 39365) (w := 46656 * q + 19682) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 139968 * q + 59048 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 279936 * q + 118096) (w := 139968 * q + 59048) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 29524 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 139968 * q + 59048) (w := 69984 * q + 29524) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 14762 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 29524) (w := 34992 * q + 14762) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 7381 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 14762) (w := 17496 * q + 7381) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 22144 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sO (v := 17496 * q + 7381) (w := 8748 * q + 3690) (by ring)]; ring
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 11072 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 22144) (w := 26244 * q + 11072) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 5536 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 11072) (w := 13122 * q + 5536) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 2768 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 5536) (w := 6561 * q + 2768) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_3483 (n : ℕ) (h : n % 8192 = 3483) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 3483 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 3483 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 10450 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 3483) (w := 4096 * q + 1741) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 5225 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 10450) (w := 12288 * q + 5225) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 15676 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 5225) (w := 6144 * q + 2612) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 7838 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 15676) (w := 18432 * q + 7838) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 9216 * q + 3919 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sE (v := 18432 * q + 7838) (w := 9216 * q + 3919) (by ring)]
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 11758 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sO (v := 9216 * q + 3919) (w := 4608 * q + 1959) (by ring)]; ring
    have e7 : CollatzConjecture.collatzStep^[7] n = 13824 * q + 5879 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 27648 * q + 11758) (w := 13824 * q + 5879) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 17638 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 13824 * q + 5879) (w := 6912 * q + 2939) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 8819 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 17638) (w := 20736 * q + 8819) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 26458 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 20736 * q + 8819) (w := 10368 * q + 4409) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 13229 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 26458) (w := 31104 * q + 13229) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 39688 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 31104 * q + 13229) (w := 15552 * q + 6614) (by ring)]; ring
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 19844 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 39688) (w := 46656 * q + 19844) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 9922 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 19844) (w := 23328 * q + 9922) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 11664 * q + 4961 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 23328 * q + 9922) (w := 11664 * q + 4961) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 14884 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sO (v := 11664 * q + 4961) (w := 5832 * q + 2480) (by ring)]; ring
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 7442 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 14884) (w := 17496 * q + 7442) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 8748 * q + 3721 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 17496 * q + 7442) (w := 8748 * q + 3721) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 11164 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sO (v := 8748 * q + 3721) (w := 4374 * q + 1860) (by ring)]; ring
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 5582 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 11164) (w := 13122 * q + 5582) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 2791 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 5582) (w := 6561 * q + 2791) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_3551 (n : ℕ) (h : n % 8192 = 3551) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 3551 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 3551 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 10654 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 3551) (w := 4096 * q + 1775) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 5327 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 10654) (w := 12288 * q + 5327) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 15982 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 5327) (w := 6144 * q + 2663) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 7991 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 15982) (w := 18432 * q + 7991) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 23974 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 7991) (w := 9216 * q + 3995) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 11987 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 23974) (w := 27648 * q + 11987) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 35962 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 11987) (w := 13824 * q + 5993) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 17981 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 35962) (w := 41472 * q + 17981) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 124416 * q + 53944 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sO (v := 41472 * q + 17981) (w := 20736 * q + 8990) (by ring)]; ring
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 26972 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 124416 * q + 53944) (w := 62208 * q + 26972) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 13486 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 26972) (w := 31104 * q + 13486) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 15552 * q + 6743 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 31104 * q + 13486) (w := 15552 * q + 6743) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 20230 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 15552 * q + 6743) (w := 7776 * q + 3371) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 10115 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 20230) (w := 23328 * q + 10115) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 30346 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 23328 * q + 10115) (w := 11664 * q + 5057) (by ring)]; ring
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 15173 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 30346) (w := 34992 * q + 15173) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 104976 * q + 45520 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sO (v := 34992 * q + 15173) (w := 17496 * q + 7586) (by ring)]; ring
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 22760 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 104976 * q + 45520) (w := 52488 * q + 22760) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 11380 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 22760) (w := 26244 * q + 11380) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 5690 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 11380) (w := 13122 * q + 5690) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 2845 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 5690) (w := 6561 * q + 2845) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_3687 (n : ℕ) (h : n % 8192 = 3687) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 3687 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 3687 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 11062 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 3687) (w := 4096 * q + 1843) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 5531 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 11062) (w := 12288 * q + 5531) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 16594 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 5531) (w := 6144 * q + 2765) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 8297 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 16594) (w := 18432 * q + 8297) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 24892 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 8297) (w := 9216 * q + 4148) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 12446 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 24892) (w := 27648 * q + 12446) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 13824 * q + 6223 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 27648 * q + 12446) (w := 13824 * q + 6223) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 18670 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 13824 * q + 6223) (w := 6912 * q + 3111) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 9335 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 18670) (w := 20736 * q + 9335) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 28006 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 20736 * q + 9335) (w := 10368 * q + 4667) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 14003 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 28006) (w := 31104 * q + 14003) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 42010 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 31104 * q + 14003) (w := 15552 * q + 7001) (by ring)]; ring
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 21005 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 42010) (w := 46656 * q + 21005) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 139968 * q + 63016 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sO (v := 46656 * q + 21005) (w := 23328 * q + 10502) (by ring)]; ring
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 31508 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 139968 * q + 63016) (w := 69984 * q + 31508) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 15754 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 31508) (w := 34992 * q + 15754) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 7877 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 15754) (w := 17496 * q + 7877) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 23632 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sO (v := 17496 * q + 7877) (w := 8748 * q + 3938) (by ring)]; ring
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 11816 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 23632) (w := 26244 * q + 11816) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 5908 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 11816) (w := 13122 * q + 5908) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 2954 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 5908) (w := 6561 * q + 2954) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_3835 (n : ℕ) (h : n % 8192 = 3835) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 3835 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 3835 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 11506 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 3835) (w := 4096 * q + 1917) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 5753 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 11506) (w := 12288 * q + 5753) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 17260 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 5753) (w := 6144 * q + 2876) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 8630 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 17260) (w := 18432 * q + 8630) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 9216 * q + 4315 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sE (v := 18432 * q + 8630) (w := 9216 * q + 4315) (by ring)]
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 12946 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sO (v := 9216 * q + 4315) (w := 4608 * q + 2157) (by ring)]; ring
    have e7 : CollatzConjecture.collatzStep^[7] n = 13824 * q + 6473 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 27648 * q + 12946) (w := 13824 * q + 6473) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 19420 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 13824 * q + 6473) (w := 6912 * q + 3236) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 9710 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 19420) (w := 20736 * q + 9710) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 10368 * q + 4855 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 20736 * q + 9710) (w := 10368 * q + 4855) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 14566 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sO (v := 10368 * q + 4855) (w := 5184 * q + 2427) (by ring)]; ring
    have e12 : CollatzConjecture.collatzStep^[12] n = 15552 * q + 7283 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 31104 * q + 14566) (w := 15552 * q + 7283) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 21850 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 15552 * q + 7283) (w := 7776 * q + 3641) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 10925 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 21850) (w := 23328 * q + 10925) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 32776 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 23328 * q + 10925) (w := 11664 * q + 5462) (by ring)]; ring
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 16388 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 32776) (w := 34992 * q + 16388) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 8194 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 16388) (w := 17496 * q + 8194) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 8748 * q + 4097 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 17496 * q + 8194) (w := 8748 * q + 4097) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 12292 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sO (v := 8748 * q + 4097) (w := 4374 * q + 2048) (by ring)]; ring
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 6146 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 12292) (w := 13122 * q + 6146) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 3073 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 6146) (w := 6561 * q + 3073) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_3903 (n : ℕ) (h : n % 8192 = 3903) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 3903 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 3903 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 11710 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 3903) (w := 4096 * q + 1951) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 5855 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 11710) (w := 12288 * q + 5855) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 17566 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 5855) (w := 6144 * q + 2927) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 8783 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 17566) (w := 18432 * q + 8783) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 26350 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 8783) (w := 9216 * q + 4391) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 13175 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 26350) (w := 27648 * q + 13175) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 39526 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 13175) (w := 13824 * q + 6587) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 19763 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 39526) (w := 41472 * q + 19763) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 124416 * q + 59290 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sO (v := 41472 * q + 19763) (w := 20736 * q + 9881) (by ring)]; ring
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 29645 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 124416 * q + 59290) (w := 62208 * q + 29645) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 186624 * q + 88936 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sO (v := 62208 * q + 29645) (w := 31104 * q + 14822) (by ring)]; ring
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 44468 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 186624 * q + 88936) (w := 93312 * q + 44468) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 22234 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 44468) (w := 46656 * q + 22234) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 11117 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 22234) (w := 23328 * q + 11117) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 33352 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 23328 * q + 11117) (w := 11664 * q + 5558) (by ring)]; ring
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 16676 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 33352) (w := 34992 * q + 16676) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 8338 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 16676) (w := 17496 * q + 8338) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 8748 * q + 4169 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 17496 * q + 8338) (w := 8748 * q + 4169) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 12508 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sO (v := 8748 * q + 4169) (w := 4374 * q + 2084) (by ring)]; ring
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 6254 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 12508) (w := 13122 * q + 6254) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 3127 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 6254) (w := 6561 * q + 3127) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_3967 (n : ℕ) (h : n % 8192 = 3967) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 3967 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 3967 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 11902 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 3967) (w := 4096 * q + 1983) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 5951 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 11902) (w := 12288 * q + 5951) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 17854 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 5951) (w := 6144 * q + 2975) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 8927 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 17854) (w := 18432 * q + 8927) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 26782 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 8927) (w := 9216 * q + 4463) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 13391 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 26782) (w := 27648 * q + 13391) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 40174 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 13391) (w := 13824 * q + 6695) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 20087 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 40174) (w := 41472 * q + 20087) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 124416 * q + 60262 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sO (v := 41472 * q + 20087) (w := 20736 * q + 10043) (by ring)]; ring
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 30131 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 124416 * q + 60262) (w := 62208 * q + 30131) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 186624 * q + 90394 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sO (v := 62208 * q + 30131) (w := 31104 * q + 15065) (by ring)]; ring
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 45197 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 186624 * q + 90394) (w := 93312 * q + 45197) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 279936 * q + 135592 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 93312 * q + 45197) (w := 46656 * q + 22598) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 139968 * q + 67796 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 279936 * q + 135592) (w := 139968 * q + 67796) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 33898 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 139968 * q + 67796) (w := 69984 * q + 33898) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 16949 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 33898) (w := 34992 * q + 16949) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 104976 * q + 50848 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sO (v := 34992 * q + 16949) (w := 17496 * q + 8474) (by ring)]; ring
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 25424 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 104976 * q + 50848) (w := 52488 * q + 25424) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 12712 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 25424) (w := 26244 * q + 12712) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 6356 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 12712) (w := 13122 * q + 6356) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 3178 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 6356) (w := 6561 * q + 3178) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_4079 (n : ℕ) (h : n % 8192 = 4079) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 4079 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 4079 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 12238 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 4079) (w := 4096 * q + 2039) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 6119 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 12238) (w := 12288 * q + 6119) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 18358 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 6119) (w := 6144 * q + 3059) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 9179 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 18358) (w := 18432 * q + 9179) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 27538 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 9179) (w := 9216 * q + 4589) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 13769 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 27538) (w := 27648 * q + 13769) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 41308 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 13769) (w := 13824 * q + 6884) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 20654 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 41308) (w := 41472 * q + 20654) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 10327 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 20654) (w := 20736 * q + 10327) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 30982 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 20736 * q + 10327) (w := 10368 * q + 5163) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 15491 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 30982) (w := 31104 * q + 15491) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 46474 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 31104 * q + 15491) (w := 15552 * q + 7745) (by ring)]; ring
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 23237 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 46474) (w := 46656 * q + 23237) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 139968 * q + 69712 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sO (v := 46656 * q + 23237) (w := 23328 * q + 11618) (by ring)]; ring
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 34856 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 139968 * q + 69712) (w := 69984 * q + 34856) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 17428 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 34856) (w := 34992 * q + 17428) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 8714 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 17428) (w := 17496 * q + 8714) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 8748 * q + 4357 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 17496 * q + 8714) (w := 8748 * q + 4357) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 13072 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sO (v := 8748 * q + 4357) (w := 4374 * q + 2178) (by ring)]; ring
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 6536 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 13072) (w := 13122 * q + 6536) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 3268 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 6536) (w := 6561 * q + 3268) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_4091 (n : ℕ) (h : n % 8192 = 4091) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 4091 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 4091 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 12274 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 4091) (w := 4096 * q + 2045) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 6137 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 12274) (w := 12288 * q + 6137) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 18412 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 6137) (w := 6144 * q + 3068) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 9206 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 18412) (w := 18432 * q + 9206) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 9216 * q + 4603 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sE (v := 18432 * q + 9206) (w := 9216 * q + 4603) (by ring)]
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 13810 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sO (v := 9216 * q + 4603) (w := 4608 * q + 2301) (by ring)]; ring
    have e7 : CollatzConjecture.collatzStep^[7] n = 13824 * q + 6905 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 27648 * q + 13810) (w := 13824 * q + 6905) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 20716 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 13824 * q + 6905) (w := 6912 * q + 3452) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 10358 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 20716) (w := 20736 * q + 10358) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 10368 * q + 5179 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 20736 * q + 10358) (w := 10368 * q + 5179) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 15538 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sO (v := 10368 * q + 5179) (w := 5184 * q + 2589) (by ring)]; ring
    have e12 : CollatzConjecture.collatzStep^[12] n = 15552 * q + 7769 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 31104 * q + 15538) (w := 15552 * q + 7769) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 23308 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 15552 * q + 7769) (w := 7776 * q + 3884) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 11654 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 23308) (w := 23328 * q + 11654) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 11664 * q + 5827 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 23328 * q + 11654) (w := 11664 * q + 5827) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 17482 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sO (v := 11664 * q + 5827) (w := 5832 * q + 2913) (by ring)]; ring
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 8741 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 17482) (w := 17496 * q + 8741) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 26224 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sO (v := 17496 * q + 8741) (w := 8748 * q + 4370) (by ring)]; ring
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 13112 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 26224) (w := 26244 * q + 13112) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 6556 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 13112) (w := 13122 * q + 6556) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 3278 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 6556) (w := 6561 * q + 3278) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_4159 (n : ℕ) (h : n % 8192 = 4159) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 4159 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 4159 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 12478 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 4159) (w := 4096 * q + 2079) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 6239 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 12478) (w := 12288 * q + 6239) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 18718 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 6239) (w := 6144 * q + 3119) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 9359 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 18718) (w := 18432 * q + 9359) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 28078 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 9359) (w := 9216 * q + 4679) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 14039 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 28078) (w := 27648 * q + 14039) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 42118 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 14039) (w := 13824 * q + 7019) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 21059 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 42118) (w := 41472 * q + 21059) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 124416 * q + 63178 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sO (v := 41472 * q + 21059) (w := 20736 * q + 10529) (by ring)]; ring
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 31589 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 124416 * q + 63178) (w := 62208 * q + 31589) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 186624 * q + 94768 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sO (v := 62208 * q + 31589) (w := 31104 * q + 15794) (by ring)]; ring
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 47384 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 186624 * q + 94768) (w := 93312 * q + 47384) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 23692 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 47384) (w := 46656 * q + 23692) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 11846 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 23692) (w := 23328 * q + 11846) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 11664 * q + 5923 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 23328 * q + 11846) (w := 11664 * q + 5923) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 17770 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sO (v := 11664 * q + 5923) (w := 5832 * q + 2961) (by ring)]; ring
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 8885 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 17770) (w := 17496 * q + 8885) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 26656 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sO (v := 17496 * q + 8885) (w := 8748 * q + 4442) (by ring)]; ring
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 13328 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 26656) (w := 26244 * q + 13328) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 6664 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 13328) (w := 13122 * q + 6664) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 3332 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 6664) (w := 6561 * q + 3332) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_4199 (n : ℕ) (h : n % 8192 = 4199) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 4199 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 4199 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 12598 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 4199) (w := 4096 * q + 2099) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 6299 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 12598) (w := 12288 * q + 6299) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 18898 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 6299) (w := 6144 * q + 3149) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 9449 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 18898) (w := 18432 * q + 9449) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 28348 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 9449) (w := 9216 * q + 4724) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 14174 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 28348) (w := 27648 * q + 14174) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 13824 * q + 7087 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 27648 * q + 14174) (w := 13824 * q + 7087) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 21262 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 13824 * q + 7087) (w := 6912 * q + 3543) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 10631 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 21262) (w := 20736 * q + 10631) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 31894 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 20736 * q + 10631) (w := 10368 * q + 5315) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 15947 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 31894) (w := 31104 * q + 15947) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 47842 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 31104 * q + 15947) (w := 15552 * q + 7973) (by ring)]; ring
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 23921 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 47842) (w := 46656 * q + 23921) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 139968 * q + 71764 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sO (v := 46656 * q + 23921) (w := 23328 * q + 11960) (by ring)]; ring
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 35882 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 139968 * q + 71764) (w := 69984 * q + 35882) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 17941 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 35882) (w := 34992 * q + 17941) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 104976 * q + 53824 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sO (v := 34992 * q + 17941) (w := 17496 * q + 8970) (by ring)]; ring
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 26912 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 104976 * q + 53824) (w := 52488 * q + 26912) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 13456 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 26912) (w := 26244 * q + 13456) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 6728 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 13456) (w := 13122 * q + 6728) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 3364 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 6728) (w := 6561 * q + 3364) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_4223 (n : ℕ) (h : n % 8192 = 4223) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 4223 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 4223 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 12670 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 4223) (w := 4096 * q + 2111) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 6335 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 12670) (w := 12288 * q + 6335) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 19006 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 6335) (w := 6144 * q + 3167) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 9503 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 19006) (w := 18432 * q + 9503) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 28510 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 9503) (w := 9216 * q + 4751) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 14255 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 28510) (w := 27648 * q + 14255) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 42766 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 14255) (w := 13824 * q + 7127) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 21383 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 42766) (w := 41472 * q + 21383) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 124416 * q + 64150 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sO (v := 41472 * q + 21383) (w := 20736 * q + 10691) (by ring)]; ring
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 32075 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 124416 * q + 64150) (w := 62208 * q + 32075) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 186624 * q + 96226 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sO (v := 62208 * q + 32075) (w := 31104 * q + 16037) (by ring)]; ring
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 48113 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 186624 * q + 96226) (w := 93312 * q + 48113) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 279936 * q + 144340 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 93312 * q + 48113) (w := 46656 * q + 24056) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 139968 * q + 72170 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 279936 * q + 144340) (w := 139968 * q + 72170) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 36085 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 139968 * q + 72170) (w := 69984 * q + 36085) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 209952 * q + 108256 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sO (v := 69984 * q + 36085) (w := 34992 * q + 18042) (by ring)]; ring
    have e17 : CollatzConjecture.collatzStep^[17] n = 104976 * q + 54128 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 209952 * q + 108256) (w := 104976 * q + 54128) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 27064 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 104976 * q + 54128) (w := 52488 * q + 27064) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 13532 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 27064) (w := 26244 * q + 13532) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 6766 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 13532) (w := 13122 * q + 6766) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 3383 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 6766) (w := 6561 * q + 3383) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_4251 (n : ℕ) (h : n % 8192 = 4251) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 4251 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 4251 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 12754 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 4251) (w := 4096 * q + 2125) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 6377 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 12754) (w := 12288 * q + 6377) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 19132 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 6377) (w := 6144 * q + 3188) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 9566 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 19132) (w := 18432 * q + 9566) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 9216 * q + 4783 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sE (v := 18432 * q + 9566) (w := 9216 * q + 4783) (by ring)]
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 14350 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sO (v := 9216 * q + 4783) (w := 4608 * q + 2391) (by ring)]; ring
    have e7 : CollatzConjecture.collatzStep^[7] n = 13824 * q + 7175 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 27648 * q + 14350) (w := 13824 * q + 7175) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 21526 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 13824 * q + 7175) (w := 6912 * q + 3587) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 10763 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 21526) (w := 20736 * q + 10763) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 32290 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 20736 * q + 10763) (w := 10368 * q + 5381) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 16145 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 32290) (w := 31104 * q + 16145) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 48436 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 31104 * q + 16145) (w := 15552 * q + 8072) (by ring)]; ring
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 24218 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 48436) (w := 46656 * q + 24218) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 12109 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 24218) (w := 23328 * q + 12109) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 36328 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 23328 * q + 12109) (w := 11664 * q + 6054) (by ring)]; ring
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 18164 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 36328) (w := 34992 * q + 18164) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 9082 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 18164) (w := 17496 * q + 9082) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 8748 * q + 4541 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 17496 * q + 9082) (w := 8748 * q + 4541) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 13624 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sO (v := 8748 * q + 4541) (w := 4374 * q + 2270) (by ring)]; ring
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 6812 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 13624) (w := 13122 * q + 6812) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 3406 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 6812) (w := 6561 * q + 3406) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_4455 (n : ℕ) (h : n % 8192 = 4455) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 4455 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 4455 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 13366 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 4455) (w := 4096 * q + 2227) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 6683 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 13366) (w := 12288 * q + 6683) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 20050 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 6683) (w := 6144 * q + 3341) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 10025 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 20050) (w := 18432 * q + 10025) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 30076 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 10025) (w := 9216 * q + 5012) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 15038 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 30076) (w := 27648 * q + 15038) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 13824 * q + 7519 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 27648 * q + 15038) (w := 13824 * q + 7519) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 22558 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 13824 * q + 7519) (w := 6912 * q + 3759) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 11279 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 22558) (w := 20736 * q + 11279) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 33838 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 20736 * q + 11279) (w := 10368 * q + 5639) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 16919 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 33838) (w := 31104 * q + 16919) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 50758 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 31104 * q + 16919) (w := 15552 * q + 8459) (by ring)]; ring
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 25379 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 50758) (w := 46656 * q + 25379) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 139968 * q + 76138 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sO (v := 46656 * q + 25379) (w := 23328 * q + 12689) (by ring)]; ring
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 38069 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 139968 * q + 76138) (w := 69984 * q + 38069) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 209952 * q + 114208 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sO (v := 69984 * q + 38069) (w := 34992 * q + 19034) (by ring)]; ring
    have e17 : CollatzConjecture.collatzStep^[17] n = 104976 * q + 57104 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 209952 * q + 114208) (w := 104976 * q + 57104) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 28552 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 104976 * q + 57104) (w := 52488 * q + 28552) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 14276 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 28552) (w := 26244 * q + 14276) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 7138 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 14276) (w := 13122 * q + 7138) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 3569 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 7138) (w := 6561 * q + 3569) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_4507 (n : ℕ) (h : n % 8192 = 4507) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 4507 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 4507 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 13522 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 4507) (w := 4096 * q + 2253) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 6761 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 13522) (w := 12288 * q + 6761) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 20284 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 6761) (w := 6144 * q + 3380) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 10142 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 20284) (w := 18432 * q + 10142) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 9216 * q + 5071 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sE (v := 18432 * q + 10142) (w := 9216 * q + 5071) (by ring)]
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 15214 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sO (v := 9216 * q + 5071) (w := 4608 * q + 2535) (by ring)]; ring
    have e7 : CollatzConjecture.collatzStep^[7] n = 13824 * q + 7607 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 27648 * q + 15214) (w := 13824 * q + 7607) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 22822 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 13824 * q + 7607) (w := 6912 * q + 3803) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 11411 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 22822) (w := 20736 * q + 11411) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 34234 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 20736 * q + 11411) (w := 10368 * q + 5705) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 17117 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 34234) (w := 31104 * q + 17117) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 51352 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 31104 * q + 17117) (w := 15552 * q + 8558) (by ring)]; ring
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 25676 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 51352) (w := 46656 * q + 25676) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 12838 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 25676) (w := 23328 * q + 12838) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 11664 * q + 6419 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 23328 * q + 12838) (w := 11664 * q + 6419) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 19258 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sO (v := 11664 * q + 6419) (w := 5832 * q + 3209) (by ring)]; ring
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 9629 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 19258) (w := 17496 * q + 9629) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 28888 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sO (v := 17496 * q + 9629) (w := 8748 * q + 4814) (by ring)]; ring
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 14444 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 28888) (w := 26244 * q + 14444) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 7222 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 14444) (w := 13122 * q + 7222) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 3611 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 7222) (w := 6561 * q + 3611) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_4859 (n : ℕ) (h : n % 8192 = 4859) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 4859 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 4859 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 14578 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 4859) (w := 4096 * q + 2429) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 7289 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 14578) (w := 12288 * q + 7289) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 21868 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 7289) (w := 6144 * q + 3644) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 10934 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 21868) (w := 18432 * q + 10934) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 9216 * q + 5467 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sE (v := 18432 * q + 10934) (w := 9216 * q + 5467) (by ring)]
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 16402 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sO (v := 9216 * q + 5467) (w := 4608 * q + 2733) (by ring)]; ring
    have e7 : CollatzConjecture.collatzStep^[7] n = 13824 * q + 8201 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 27648 * q + 16402) (w := 13824 * q + 8201) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 24604 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 13824 * q + 8201) (w := 6912 * q + 4100) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 12302 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 24604) (w := 20736 * q + 12302) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 10368 * q + 6151 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 20736 * q + 12302) (w := 10368 * q + 6151) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 18454 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sO (v := 10368 * q + 6151) (w := 5184 * q + 3075) (by ring)]; ring
    have e12 : CollatzConjecture.collatzStep^[12] n = 15552 * q + 9227 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 31104 * q + 18454) (w := 15552 * q + 9227) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 27682 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 15552 * q + 9227) (w := 7776 * q + 4613) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 13841 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 27682) (w := 23328 * q + 13841) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 41524 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 23328 * q + 13841) (w := 11664 * q + 6920) (by ring)]; ring
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 20762 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 41524) (w := 34992 * q + 20762) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 10381 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 20762) (w := 17496 * q + 10381) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 31144 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sO (v := 17496 * q + 10381) (w := 8748 * q + 5190) (by ring)]; ring
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 15572 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 31144) (w := 26244 * q + 15572) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 7786 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 15572) (w := 13122 * q + 7786) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 3893 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 7786) (w := 6561 * q + 3893) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_4927 (n : ℕ) (h : n % 8192 = 4927) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 4927 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 4927 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 14782 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 4927) (w := 4096 * q + 2463) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 7391 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 14782) (w := 12288 * q + 7391) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 22174 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 7391) (w := 6144 * q + 3695) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 11087 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 22174) (w := 18432 * q + 11087) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 33262 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 11087) (w := 9216 * q + 5543) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 16631 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 33262) (w := 27648 * q + 16631) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 49894 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 16631) (w := 13824 * q + 8315) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 24947 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 49894) (w := 41472 * q + 24947) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 124416 * q + 74842 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sO (v := 41472 * q + 24947) (w := 20736 * q + 12473) (by ring)]; ring
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 37421 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 124416 * q + 74842) (w := 62208 * q + 37421) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 186624 * q + 112264 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sO (v := 62208 * q + 37421) (w := 31104 * q + 18710) (by ring)]; ring
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 56132 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 186624 * q + 112264) (w := 93312 * q + 56132) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 28066 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 56132) (w := 46656 * q + 28066) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 14033 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 28066) (w := 23328 * q + 14033) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 42100 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 23328 * q + 14033) (w := 11664 * q + 7016) (by ring)]; ring
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 21050 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 42100) (w := 34992 * q + 21050) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 10525 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 21050) (w := 17496 * q + 10525) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 31576 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sO (v := 17496 * q + 10525) (w := 8748 * q + 5262) (by ring)]; ring
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 15788 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 31576) (w := 26244 * q + 15788) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 7894 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 15788) (w := 13122 * q + 7894) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 3947 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 7894) (w := 6561 * q + 3947) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_4955 (n : ℕ) (h : n % 8192 = 4955) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 4955 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 4955 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 14866 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 4955) (w := 4096 * q + 2477) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 7433 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 14866) (w := 12288 * q + 7433) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 22300 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 7433) (w := 6144 * q + 3716) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 11150 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 22300) (w := 18432 * q + 11150) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 9216 * q + 5575 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sE (v := 18432 * q + 11150) (w := 9216 * q + 5575) (by ring)]
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 16726 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sO (v := 9216 * q + 5575) (w := 4608 * q + 2787) (by ring)]; ring
    have e7 : CollatzConjecture.collatzStep^[7] n = 13824 * q + 8363 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 27648 * q + 16726) (w := 13824 * q + 8363) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 25090 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 13824 * q + 8363) (w := 6912 * q + 4181) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 12545 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 25090) (w := 20736 * q + 12545) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 37636 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 20736 * q + 12545) (w := 10368 * q + 6272) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 18818 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 37636) (w := 31104 * q + 18818) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 15552 * q + 9409 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 31104 * q + 18818) (w := 15552 * q + 9409) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 28228 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 15552 * q + 9409) (w := 7776 * q + 4704) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 14114 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 28228) (w := 23328 * q + 14114) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 11664 * q + 7057 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 23328 * q + 14114) (w := 11664 * q + 7057) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 21172 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sO (v := 11664 * q + 7057) (w := 5832 * q + 3528) (by ring)]; ring
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 10586 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 21172) (w := 17496 * q + 10586) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 8748 * q + 5293 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 17496 * q + 10586) (w := 8748 * q + 5293) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 15880 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sO (v := 8748 * q + 5293) (w := 4374 * q + 2646) (by ring)]; ring
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 7940 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 15880) (w := 13122 * q + 7940) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 3970 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 7940) (w := 6561 * q + 3970) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_5023 (n : ℕ) (h : n % 8192 = 5023) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5023 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 5023 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 15070 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 5023) (w := 4096 * q + 2511) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 7535 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 15070) (w := 12288 * q + 7535) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 22606 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 7535) (w := 6144 * q + 3767) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 11303 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 22606) (w := 18432 * q + 11303) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 33910 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 11303) (w := 9216 * q + 5651) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 16955 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 33910) (w := 27648 * q + 16955) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 50866 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 16955) (w := 13824 * q + 8477) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 25433 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 50866) (w := 41472 * q + 25433) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 124416 * q + 76300 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sO (v := 41472 * q + 25433) (w := 20736 * q + 12716) (by ring)]; ring
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 38150 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 124416 * q + 76300) (w := 62208 * q + 38150) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 19075 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 38150) (w := 31104 * q + 19075) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 57226 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 31104 * q + 19075) (w := 15552 * q + 9537) (by ring)]; ring
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 28613 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 57226) (w := 46656 * q + 28613) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 139968 * q + 85840 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sO (v := 46656 * q + 28613) (w := 23328 * q + 14306) (by ring)]; ring
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 42920 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 139968 * q + 85840) (w := 69984 * q + 42920) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 21460 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 42920) (w := 34992 * q + 21460) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 10730 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 21460) (w := 17496 * q + 10730) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 8748 * q + 5365 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 17496 * q + 10730) (w := 8748 * q + 5365) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 16096 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sO (v := 8748 * q + 5365) (w := 4374 * q + 2682) (by ring)]; ring
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 8048 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 16096) (w := 13122 * q + 8048) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 4024 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 8048) (w := 6561 * q + 4024) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_5103 (n : ℕ) (h : n % 8192 = 5103) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5103 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 5103 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 15310 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 5103) (w := 4096 * q + 2551) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 7655 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 15310) (w := 12288 * q + 7655) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 22966 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 7655) (w := 6144 * q + 3827) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 11483 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 22966) (w := 18432 * q + 11483) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 34450 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 11483) (w := 9216 * q + 5741) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 17225 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 34450) (w := 27648 * q + 17225) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 51676 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 17225) (w := 13824 * q + 8612) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 25838 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 51676) (w := 41472 * q + 25838) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 12919 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 25838) (w := 20736 * q + 12919) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 38758 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 20736 * q + 12919) (w := 10368 * q + 6459) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 19379 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 38758) (w := 31104 * q + 19379) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 58138 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 31104 * q + 19379) (w := 15552 * q + 9689) (by ring)]; ring
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 29069 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 58138) (w := 46656 * q + 29069) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 139968 * q + 87208 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sO (v := 46656 * q + 29069) (w := 23328 * q + 14534) (by ring)]; ring
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 43604 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 139968 * q + 87208) (w := 69984 * q + 43604) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 21802 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 43604) (w := 34992 * q + 21802) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 10901 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 21802) (w := 17496 * q + 10901) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 32704 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sO (v := 17496 * q + 10901) (w := 8748 * q + 5450) (by ring)]; ring
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 16352 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 32704) (w := 26244 * q + 16352) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 8176 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 16352) (w := 13122 * q + 8176) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 4088 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 8176) (w := 6561 * q + 4088) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_5191 (n : ℕ) (h : n % 8192 = 5191) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5191 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 5191 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 15574 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 5191) (w := 4096 * q + 2595) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 7787 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 15574) (w := 12288 * q + 7787) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 23362 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 7787) (w := 6144 * q + 3893) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 11681 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 23362) (w := 18432 * q + 11681) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 35044 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 11681) (w := 9216 * q + 5840) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 17522 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 35044) (w := 27648 * q + 17522) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 13824 * q + 8761 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 27648 * q + 17522) (w := 13824 * q + 8761) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 26284 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 13824 * q + 8761) (w := 6912 * q + 4380) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 13142 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 26284) (w := 20736 * q + 13142) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 10368 * q + 6571 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 20736 * q + 13142) (w := 10368 * q + 6571) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 19714 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sO (v := 10368 * q + 6571) (w := 5184 * q + 3285) (by ring)]; ring
    have e12 : CollatzConjecture.collatzStep^[12] n = 15552 * q + 9857 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 31104 * q + 19714) (w := 15552 * q + 9857) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 29572 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 15552 * q + 9857) (w := 7776 * q + 4928) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 14786 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 29572) (w := 23328 * q + 14786) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 11664 * q + 7393 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 23328 * q + 14786) (w := 11664 * q + 7393) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 22180 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sO (v := 11664 * q + 7393) (w := 5832 * q + 3696) (by ring)]; ring
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 11090 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 22180) (w := 17496 * q + 11090) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 8748 * q + 5545 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 17496 * q + 11090) (w := 8748 * q + 5545) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 16636 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sO (v := 8748 * q + 5545) (w := 4374 * q + 2772) (by ring)]; ring
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 8318 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 16636) (w := 13122 * q + 8318) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 4159 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 8318) (w := 6561 * q + 4159) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_5275 (n : ℕ) (h : n % 8192 = 5275) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5275 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 5275 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 15826 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 5275) (w := 4096 * q + 2637) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 7913 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 15826) (w := 12288 * q + 7913) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 23740 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 7913) (w := 6144 * q + 3956) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 11870 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 23740) (w := 18432 * q + 11870) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 9216 * q + 5935 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sE (v := 18432 * q + 11870) (w := 9216 * q + 5935) (by ring)]
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 17806 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sO (v := 9216 * q + 5935) (w := 4608 * q + 2967) (by ring)]; ring
    have e7 : CollatzConjecture.collatzStep^[7] n = 13824 * q + 8903 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 27648 * q + 17806) (w := 13824 * q + 8903) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 26710 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 13824 * q + 8903) (w := 6912 * q + 4451) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 13355 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 26710) (w := 20736 * q + 13355) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 40066 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 20736 * q + 13355) (w := 10368 * q + 6677) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 20033 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 40066) (w := 31104 * q + 20033) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 60100 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 31104 * q + 20033) (w := 15552 * q + 10016) (by ring)]; ring
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 30050 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 60100) (w := 46656 * q + 30050) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 15025 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 30050) (w := 23328 * q + 15025) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 45076 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 23328 * q + 15025) (w := 11664 * q + 7512) (by ring)]; ring
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 22538 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 45076) (w := 34992 * q + 22538) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 11269 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 22538) (w := 17496 * q + 11269) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 33808 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sO (v := 17496 * q + 11269) (w := 8748 * q + 5634) (by ring)]; ring
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 16904 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 33808) (w := 26244 * q + 16904) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 8452 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 16904) (w := 13122 * q + 8452) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 4226 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 8452) (w := 6561 * q + 4226) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_5371 (n : ℕ) (h : n % 8192 = 5371) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5371 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 5371 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 16114 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 5371) (w := 4096 * q + 2685) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 8057 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 16114) (w := 12288 * q + 8057) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 24172 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 8057) (w := 6144 * q + 4028) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 12086 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 24172) (w := 18432 * q + 12086) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 9216 * q + 6043 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sE (v := 18432 * q + 12086) (w := 9216 * q + 6043) (by ring)]
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 18130 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sO (v := 9216 * q + 6043) (w := 4608 * q + 3021) (by ring)]; ring
    have e7 : CollatzConjecture.collatzStep^[7] n = 13824 * q + 9065 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 27648 * q + 18130) (w := 13824 * q + 9065) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 27196 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 13824 * q + 9065) (w := 6912 * q + 4532) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 13598 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 27196) (w := 20736 * q + 13598) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 10368 * q + 6799 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 20736 * q + 13598) (w := 10368 * q + 6799) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 20398 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sO (v := 10368 * q + 6799) (w := 5184 * q + 3399) (by ring)]; ring
    have e12 : CollatzConjecture.collatzStep^[12] n = 15552 * q + 10199 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 31104 * q + 20398) (w := 15552 * q + 10199) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 30598 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 15552 * q + 10199) (w := 7776 * q + 5099) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 15299 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 30598) (w := 23328 * q + 15299) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 45898 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 23328 * q + 15299) (w := 11664 * q + 7649) (by ring)]; ring
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 22949 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 45898) (w := 34992 * q + 22949) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 104976 * q + 68848 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sO (v := 34992 * q + 22949) (w := 17496 * q + 11474) (by ring)]; ring
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 34424 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 104976 * q + 68848) (w := 52488 * q + 34424) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 17212 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 34424) (w := 26244 * q + 17212) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 8606 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 17212) (w := 13122 * q + 8606) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 4303 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 8606) (w := 6561 * q + 4303) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_5439 (n : ℕ) (h : n % 8192 = 5439) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5439 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 5439 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 16318 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 5439) (w := 4096 * q + 2719) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 8159 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 16318) (w := 12288 * q + 8159) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 24478 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 8159) (w := 6144 * q + 4079) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 12239 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 24478) (w := 18432 * q + 12239) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 36718 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 12239) (w := 9216 * q + 6119) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 18359 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 36718) (w := 27648 * q + 18359) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 55078 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 18359) (w := 13824 * q + 9179) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 27539 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 55078) (w := 41472 * q + 27539) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 124416 * q + 82618 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sO (v := 41472 * q + 27539) (w := 20736 * q + 13769) (by ring)]; ring
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 41309 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 124416 * q + 82618) (w := 62208 * q + 41309) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 186624 * q + 123928 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sO (v := 62208 * q + 41309) (w := 31104 * q + 20654) (by ring)]; ring
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 61964 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 186624 * q + 123928) (w := 93312 * q + 61964) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 30982 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 61964) (w := 46656 * q + 30982) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 15491 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 30982) (w := 23328 * q + 15491) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 46474 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 23328 * q + 15491) (w := 11664 * q + 7745) (by ring)]; ring
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 23237 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 46474) (w := 34992 * q + 23237) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 104976 * q + 69712 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sO (v := 34992 * q + 23237) (w := 17496 * q + 11618) (by ring)]; ring
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 34856 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 104976 * q + 69712) (w := 52488 * q + 34856) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 17428 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 34856) (w := 26244 * q + 17428) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 8714 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 17428) (w := 13122 * q + 8714) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 4357 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 8714) (w := 6561 * q + 4357) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_5607 (n : ℕ) (h : n % 8192 = 5607) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5607 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 5607 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 16822 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 5607) (w := 4096 * q + 2803) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 8411 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 16822) (w := 12288 * q + 8411) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 25234 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 8411) (w := 6144 * q + 4205) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 12617 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 25234) (w := 18432 * q + 12617) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 37852 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 12617) (w := 9216 * q + 6308) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 18926 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 37852) (w := 27648 * q + 18926) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 13824 * q + 9463 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 27648 * q + 18926) (w := 13824 * q + 9463) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 28390 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 13824 * q + 9463) (w := 6912 * q + 4731) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 14195 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 28390) (w := 20736 * q + 14195) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 42586 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 20736 * q + 14195) (w := 10368 * q + 7097) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 21293 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 42586) (w := 31104 * q + 21293) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 63880 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 31104 * q + 21293) (w := 15552 * q + 10646) (by ring)]; ring
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 31940 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 63880) (w := 46656 * q + 31940) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 15970 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 31940) (w := 23328 * q + 15970) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 11664 * q + 7985 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 23328 * q + 15970) (w := 11664 * q + 7985) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 23956 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sO (v := 11664 * q + 7985) (w := 5832 * q + 3992) (by ring)]; ring
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 11978 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 23956) (w := 17496 * q + 11978) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 8748 * q + 5989 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 17496 * q + 11978) (w := 8748 * q + 5989) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 17968 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sO (v := 8748 * q + 5989) (w := 4374 * q + 2994) (by ring)]; ring
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 8984 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 17968) (w := 13122 * q + 8984) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 4492 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 8984) (w := 6561 * q + 4492) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_5615 (n : ℕ) (h : n % 8192 = 5615) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5615 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 5615 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 16846 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 5615) (w := 4096 * q + 2807) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 8423 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 16846) (w := 12288 * q + 8423) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 25270 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 8423) (w := 6144 * q + 4211) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 12635 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 25270) (w := 18432 * q + 12635) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 37906 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 12635) (w := 9216 * q + 6317) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 18953 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 37906) (w := 27648 * q + 18953) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 56860 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 18953) (w := 13824 * q + 9476) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 28430 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 56860) (w := 41472 * q + 28430) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 14215 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 28430) (w := 20736 * q + 14215) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 42646 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 20736 * q + 14215) (w := 10368 * q + 7107) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 21323 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 42646) (w := 31104 * q + 21323) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 63970 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 31104 * q + 21323) (w := 15552 * q + 10661) (by ring)]; ring
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 31985 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 63970) (w := 46656 * q + 31985) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 139968 * q + 95956 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sO (v := 46656 * q + 31985) (w := 23328 * q + 15992) (by ring)]; ring
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 47978 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 139968 * q + 95956) (w := 69984 * q + 47978) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 23989 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 47978) (w := 34992 * q + 23989) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 104976 * q + 71968 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sO (v := 34992 * q + 23989) (w := 17496 * q + 11994) (by ring)]; ring
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 35984 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 104976 * q + 71968) (w := 52488 * q + 35984) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 17992 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 35984) (w := 26244 * q + 17992) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 8996 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 17992) (w := 13122 * q + 8996) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 4498 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 8996) (w := 6561 * q + 4498) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_5723 (n : ℕ) (h : n % 8192 = 5723) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5723 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 5723 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 17170 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 5723) (w := 4096 * q + 2861) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 8585 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 17170) (w := 12288 * q + 8585) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 25756 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 8585) (w := 6144 * q + 4292) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 12878 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 25756) (w := 18432 * q + 12878) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 9216 * q + 6439 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sE (v := 18432 * q + 12878) (w := 9216 * q + 6439) (by ring)]
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 19318 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sO (v := 9216 * q + 6439) (w := 4608 * q + 3219) (by ring)]; ring
    have e7 : CollatzConjecture.collatzStep^[7] n = 13824 * q + 9659 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 27648 * q + 19318) (w := 13824 * q + 9659) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 28978 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 13824 * q + 9659) (w := 6912 * q + 4829) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 14489 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 28978) (w := 20736 * q + 14489) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 43468 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 20736 * q + 14489) (w := 10368 * q + 7244) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 21734 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 43468) (w := 31104 * q + 21734) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 15552 * q + 10867 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 31104 * q + 21734) (w := 15552 * q + 10867) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 32602 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 15552 * q + 10867) (w := 7776 * q + 5433) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 16301 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 32602) (w := 23328 * q + 16301) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 48904 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 23328 * q + 16301) (w := 11664 * q + 8150) (by ring)]; ring
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 24452 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 48904) (w := 34992 * q + 24452) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 12226 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 24452) (w := 17496 * q + 12226) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 8748 * q + 6113 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 17496 * q + 12226) (w := 8748 * q + 6113) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 18340 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sO (v := 8748 * q + 6113) (w := 4374 * q + 3056) (by ring)]; ring
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 9170 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 18340) (w := 13122 * q + 9170) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 4585 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 9170) (w := 6561 * q + 4585) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_5787 (n : ℕ) (h : n % 8192 = 5787) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5787 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 5787 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 17362 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 5787) (w := 4096 * q + 2893) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 8681 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 17362) (w := 12288 * q + 8681) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 26044 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 8681) (w := 6144 * q + 4340) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 13022 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 26044) (w := 18432 * q + 13022) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 9216 * q + 6511 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sE (v := 18432 * q + 13022) (w := 9216 * q + 6511) (by ring)]
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 19534 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sO (v := 9216 * q + 6511) (w := 4608 * q + 3255) (by ring)]; ring
    have e7 : CollatzConjecture.collatzStep^[7] n = 13824 * q + 9767 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 27648 * q + 19534) (w := 13824 * q + 9767) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 29302 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 13824 * q + 9767) (w := 6912 * q + 4883) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 14651 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 29302) (w := 20736 * q + 14651) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 43954 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 20736 * q + 14651) (w := 10368 * q + 7325) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 21977 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 43954) (w := 31104 * q + 21977) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 65932 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 31104 * q + 21977) (w := 15552 * q + 10988) (by ring)]; ring
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 32966 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 65932) (w := 46656 * q + 32966) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 16483 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 32966) (w := 23328 * q + 16483) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 49450 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 23328 * q + 16483) (w := 11664 * q + 8241) (by ring)]; ring
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 24725 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 49450) (w := 34992 * q + 24725) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 104976 * q + 74176 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sO (v := 34992 * q + 24725) (w := 17496 * q + 12362) (by ring)]; ring
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 37088 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 104976 * q + 74176) (w := 52488 * q + 37088) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 18544 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 37088) (w := 26244 * q + 18544) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 9272 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 18544) (w := 13122 * q + 9272) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 4636 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 9272) (w := 6561 * q + 4636) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_5871 (n : ℕ) (h : n % 8192 = 5871) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5871 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 5871 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 17614 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 5871) (w := 4096 * q + 2935) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 8807 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 17614) (w := 12288 * q + 8807) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 26422 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 8807) (w := 6144 * q + 4403) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 13211 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 26422) (w := 18432 * q + 13211) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 39634 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 13211) (w := 9216 * q + 6605) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 19817 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 39634) (w := 27648 * q + 19817) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 59452 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 19817) (w := 13824 * q + 9908) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 29726 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 59452) (w := 41472 * q + 29726) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 14863 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 29726) (w := 20736 * q + 14863) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 44590 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 20736 * q + 14863) (w := 10368 * q + 7431) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 22295 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 44590) (w := 31104 * q + 22295) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 66886 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 31104 * q + 22295) (w := 15552 * q + 11147) (by ring)]; ring
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 33443 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 66886) (w := 46656 * q + 33443) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 139968 * q + 100330 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sO (v := 46656 * q + 33443) (w := 23328 * q + 16721) (by ring)]; ring
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 50165 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 139968 * q + 100330) (w := 69984 * q + 50165) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 209952 * q + 150496 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sO (v := 69984 * q + 50165) (w := 34992 * q + 25082) (by ring)]; ring
    have e17 : CollatzConjecture.collatzStep^[17] n = 104976 * q + 75248 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 209952 * q + 150496) (w := 104976 * q + 75248) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 37624 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 104976 * q + 75248) (w := 52488 * q + 37624) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 18812 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 37624) (w := 26244 * q + 18812) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 9406 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 18812) (w := 13122 * q + 9406) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 4703 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 9406) (w := 6561 * q + 4703) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_5959 (n : ℕ) (h : n % 8192 = 5959) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5959 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 5959 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 17878 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 5959) (w := 4096 * q + 2979) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 8939 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 17878) (w := 12288 * q + 8939) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 26818 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 8939) (w := 6144 * q + 4469) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 13409 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 26818) (w := 18432 * q + 13409) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 40228 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 13409) (w := 9216 * q + 6704) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 20114 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 40228) (w := 27648 * q + 20114) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 13824 * q + 10057 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 27648 * q + 20114) (w := 13824 * q + 10057) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 30172 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 13824 * q + 10057) (w := 6912 * q + 5028) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 15086 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 30172) (w := 20736 * q + 15086) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 10368 * q + 7543 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 20736 * q + 15086) (w := 10368 * q + 7543) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 22630 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sO (v := 10368 * q + 7543) (w := 5184 * q + 3771) (by ring)]; ring
    have e12 : CollatzConjecture.collatzStep^[12] n = 15552 * q + 11315 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 31104 * q + 22630) (w := 15552 * q + 11315) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 33946 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 15552 * q + 11315) (w := 7776 * q + 5657) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 16973 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 33946) (w := 23328 * q + 16973) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 50920 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 23328 * q + 16973) (w := 11664 * q + 8486) (by ring)]; ring
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 25460 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 50920) (w := 34992 * q + 25460) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 12730 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 25460) (w := 17496 * q + 12730) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 8748 * q + 6365 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 17496 * q + 12730) (w := 8748 * q + 6365) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 19096 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sO (v := 8748 * q + 6365) (w := 4374 * q + 3182) (by ring)]; ring
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 9548 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 19096) (w := 13122 * q + 9548) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 4774 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 9548) (w := 6561 * q + 4774) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_5979 (n : ℕ) (h : n % 8192 = 5979) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5979 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 5979 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 17938 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 5979) (w := 4096 * q + 2989) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 8969 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 17938) (w := 12288 * q + 8969) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 26908 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 8969) (w := 6144 * q + 4484) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 13454 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 26908) (w := 18432 * q + 13454) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 9216 * q + 6727 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sE (v := 18432 * q + 13454) (w := 9216 * q + 6727) (by ring)]
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 20182 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sO (v := 9216 * q + 6727) (w := 4608 * q + 3363) (by ring)]; ring
    have e7 : CollatzConjecture.collatzStep^[7] n = 13824 * q + 10091 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 27648 * q + 20182) (w := 13824 * q + 10091) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 30274 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 13824 * q + 10091) (w := 6912 * q + 5045) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 15137 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 30274) (w := 20736 * q + 15137) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 45412 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 20736 * q + 15137) (w := 10368 * q + 7568) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 22706 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 45412) (w := 31104 * q + 22706) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 15552 * q + 11353 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 31104 * q + 22706) (w := 15552 * q + 11353) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 34060 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 15552 * q + 11353) (w := 7776 * q + 5676) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 17030 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 34060) (w := 23328 * q + 17030) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 11664 * q + 8515 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 23328 * q + 17030) (w := 11664 * q + 8515) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 25546 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sO (v := 11664 * q + 8515) (w := 5832 * q + 4257) (by ring)]; ring
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 12773 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 25546) (w := 17496 * q + 12773) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 38320 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sO (v := 17496 * q + 12773) (w := 8748 * q + 6386) (by ring)]; ring
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 19160 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 38320) (w := 26244 * q + 19160) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 9580 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 19160) (w := 13122 * q + 9580) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 4790 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 9580) (w := 6561 * q + 4790) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_6047 (n : ℕ) (h : n % 8192 = 6047) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 6047 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 6047 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 18142 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 6047) (w := 4096 * q + 3023) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 9071 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 18142) (w := 12288 * q + 9071) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 27214 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 9071) (w := 6144 * q + 4535) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 13607 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 27214) (w := 18432 * q + 13607) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 40822 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 13607) (w := 9216 * q + 6803) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 20411 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 40822) (w := 27648 * q + 20411) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 61234 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 20411) (w := 13824 * q + 10205) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 30617 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 61234) (w := 41472 * q + 30617) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 124416 * q + 91852 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sO (v := 41472 * q + 30617) (w := 20736 * q + 15308) (by ring)]; ring
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 45926 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 124416 * q + 91852) (w := 62208 * q + 45926) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 22963 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 45926) (w := 31104 * q + 22963) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 68890 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 31104 * q + 22963) (w := 15552 * q + 11481) (by ring)]; ring
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 34445 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 68890) (w := 46656 * q + 34445) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 139968 * q + 103336 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sO (v := 46656 * q + 34445) (w := 23328 * q + 17222) (by ring)]; ring
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 51668 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 139968 * q + 103336) (w := 69984 * q + 51668) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 25834 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 51668) (w := 34992 * q + 25834) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 12917 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 25834) (w := 17496 * q + 12917) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 38752 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sO (v := 17496 * q + 12917) (w := 8748 * q + 6458) (by ring)]; ring
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 19376 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 38752) (w := 26244 * q + 19376) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 9688 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 19376) (w := 13122 * q + 9688) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 4844 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 9688) (w := 6561 * q + 4844) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_6215 (n : ℕ) (h : n % 8192 = 6215) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 6215 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 6215 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 18646 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 6215) (w := 4096 * q + 3107) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 9323 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 18646) (w := 12288 * q + 9323) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 27970 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 9323) (w := 6144 * q + 4661) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 13985 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 27970) (w := 18432 * q + 13985) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 41956 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 13985) (w := 9216 * q + 6992) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 20978 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 41956) (w := 27648 * q + 20978) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 13824 * q + 10489 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 27648 * q + 20978) (w := 13824 * q + 10489) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 31468 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 13824 * q + 10489) (w := 6912 * q + 5244) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 15734 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 31468) (w := 20736 * q + 15734) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 10368 * q + 7867 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 20736 * q + 15734) (w := 10368 * q + 7867) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 23602 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sO (v := 10368 * q + 7867) (w := 5184 * q + 3933) (by ring)]; ring
    have e12 : CollatzConjecture.collatzStep^[12] n = 15552 * q + 11801 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 31104 * q + 23602) (w := 15552 * q + 11801) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 35404 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 15552 * q + 11801) (w := 7776 * q + 5900) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 17702 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 35404) (w := 23328 * q + 17702) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 11664 * q + 8851 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 23328 * q + 17702) (w := 11664 * q + 8851) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 26554 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sO (v := 11664 * q + 8851) (w := 5832 * q + 4425) (by ring)]; ring
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 13277 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 26554) (w := 17496 * q + 13277) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 39832 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sO (v := 17496 * q + 13277) (w := 8748 * q + 6638) (by ring)]; ring
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 19916 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 39832) (w := 26244 * q + 19916) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 9958 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 19916) (w := 13122 * q + 9958) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 4979 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 9958) (w := 6561 * q + 4979) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_6375 (n : ℕ) (h : n % 8192 = 6375) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 6375 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 6375 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 19126 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 6375) (w := 4096 * q + 3187) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 9563 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 19126) (w := 12288 * q + 9563) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 28690 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 9563) (w := 6144 * q + 4781) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 14345 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 28690) (w := 18432 * q + 14345) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 43036 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 14345) (w := 9216 * q + 7172) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 21518 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 43036) (w := 27648 * q + 21518) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 13824 * q + 10759 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 27648 * q + 21518) (w := 13824 * q + 10759) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 32278 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 13824 * q + 10759) (w := 6912 * q + 5379) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 16139 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 32278) (w := 20736 * q + 16139) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 48418 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 20736 * q + 16139) (w := 10368 * q + 8069) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 24209 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 48418) (w := 31104 * q + 24209) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 72628 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 31104 * q + 24209) (w := 15552 * q + 12104) (by ring)]; ring
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 36314 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 72628) (w := 46656 * q + 36314) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 18157 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 36314) (w := 23328 * q + 18157) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 54472 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 23328 * q + 18157) (w := 11664 * q + 9078) (by ring)]; ring
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 27236 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 54472) (w := 34992 * q + 27236) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 13618 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 27236) (w := 17496 * q + 13618) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 8748 * q + 6809 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 17496 * q + 13618) (w := 8748 * q + 6809) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 20428 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sO (v := 8748 * q + 6809) (w := 4374 * q + 3404) (by ring)]; ring
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 10214 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 20428) (w := 13122 * q + 10214) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 5107 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 10214) (w := 6561 * q + 5107) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_6559 (n : ℕ) (h : n % 8192 = 6559) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 6559 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 6559 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 19678 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 6559) (w := 4096 * q + 3279) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 9839 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 19678) (w := 12288 * q + 9839) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 29518 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 9839) (w := 6144 * q + 4919) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 14759 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 29518) (w := 18432 * q + 14759) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 44278 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 14759) (w := 9216 * q + 7379) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 22139 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 44278) (w := 27648 * q + 22139) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 66418 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 22139) (w := 13824 * q + 11069) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 33209 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 66418) (w := 41472 * q + 33209) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 124416 * q + 99628 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sO (v := 41472 * q + 33209) (w := 20736 * q + 16604) (by ring)]; ring
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 49814 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 124416 * q + 99628) (w := 62208 * q + 49814) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 24907 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 49814) (w := 31104 * q + 24907) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 74722 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 31104 * q + 24907) (w := 15552 * q + 12453) (by ring)]; ring
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 37361 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 74722) (w := 46656 * q + 37361) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 139968 * q + 112084 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sO (v := 46656 * q + 37361) (w := 23328 * q + 18680) (by ring)]; ring
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 56042 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 139968 * q + 112084) (w := 69984 * q + 56042) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 28021 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 56042) (w := 34992 * q + 28021) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 104976 * q + 84064 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sO (v := 34992 * q + 28021) (w := 17496 * q + 14010) (by ring)]; ring
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 42032 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 104976 * q + 84064) (w := 52488 * q + 42032) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 21016 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 42032) (w := 26244 * q + 21016) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 10508 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 21016) (w := 13122 * q + 10508) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 5254 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 10508) (w := 6561 * q + 5254) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_6607 (n : ℕ) (h : n % 8192 = 6607) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 6607 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 6607 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 19822 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 6607) (w := 4096 * q + 3303) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 9911 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 19822) (w := 12288 * q + 9911) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 29734 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 9911) (w := 6144 * q + 4955) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 14867 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 29734) (w := 18432 * q + 14867) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 44602 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 14867) (w := 9216 * q + 7433) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 22301 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 44602) (w := 27648 * q + 22301) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 66904 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 22301) (w := 13824 * q + 11150) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 33452 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 66904) (w := 41472 * q + 33452) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 16726 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 33452) (w := 20736 * q + 16726) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 10368 * q + 8363 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 20736 * q + 16726) (w := 10368 * q + 8363) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 25090 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sO (v := 10368 * q + 8363) (w := 5184 * q + 4181) (by ring)]; ring
    have e12 : CollatzConjecture.collatzStep^[12] n = 15552 * q + 12545 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 31104 * q + 25090) (w := 15552 * q + 12545) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 37636 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 15552 * q + 12545) (w := 7776 * q + 6272) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 18818 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 37636) (w := 23328 * q + 18818) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 11664 * q + 9409 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 23328 * q + 18818) (w := 11664 * q + 9409) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 28228 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sO (v := 11664 * q + 9409) (w := 5832 * q + 4704) (by ring)]; ring
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 14114 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 28228) (w := 17496 * q + 14114) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 8748 * q + 7057 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 17496 * q + 14114) (w := 8748 * q + 7057) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 21172 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sO (v := 8748 * q + 7057) (w := 4374 * q + 3528) (by ring)]; ring
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 10586 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 21172) (w := 13122 * q + 10586) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 5293 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 10586) (w := 6561 * q + 5293) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_6631 (n : ℕ) (h : n % 8192 = 6631) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 6631 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 6631 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 19894 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 6631) (w := 4096 * q + 3315) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 9947 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 19894) (w := 12288 * q + 9947) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 29842 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 9947) (w := 6144 * q + 4973) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 14921 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 29842) (w := 18432 * q + 14921) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 44764 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 14921) (w := 9216 * q + 7460) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 22382 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 44764) (w := 27648 * q + 22382) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 13824 * q + 11191 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 27648 * q + 22382) (w := 13824 * q + 11191) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 33574 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 13824 * q + 11191) (w := 6912 * q + 5595) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 16787 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 33574) (w := 20736 * q + 16787) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 50362 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 20736 * q + 16787) (w := 10368 * q + 8393) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 25181 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 50362) (w := 31104 * q + 25181) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 75544 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 31104 * q + 25181) (w := 15552 * q + 12590) (by ring)]; ring
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 37772 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 75544) (w := 46656 * q + 37772) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 18886 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 37772) (w := 23328 * q + 18886) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 11664 * q + 9443 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 23328 * q + 18886) (w := 11664 * q + 9443) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 28330 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sO (v := 11664 * q + 9443) (w := 5832 * q + 4721) (by ring)]; ring
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 14165 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 28330) (w := 17496 * q + 14165) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 42496 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sO (v := 17496 * q + 14165) (w := 8748 * q + 7082) (by ring)]; ring
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 21248 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 42496) (w := 26244 * q + 21248) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 10624 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 21248) (w := 13122 * q + 10624) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 5312 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 10624) (w := 6561 * q + 5312) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_6747 (n : ℕ) (h : n % 8192 = 6747) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 6747 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 6747 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 20242 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 6747) (w := 4096 * q + 3373) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 10121 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 20242) (w := 12288 * q + 10121) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 30364 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 10121) (w := 6144 * q + 5060) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 15182 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 30364) (w := 18432 * q + 15182) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 9216 * q + 7591 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sE (v := 18432 * q + 15182) (w := 9216 * q + 7591) (by ring)]
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 22774 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sO (v := 9216 * q + 7591) (w := 4608 * q + 3795) (by ring)]; ring
    have e7 : CollatzConjecture.collatzStep^[7] n = 13824 * q + 11387 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 27648 * q + 22774) (w := 13824 * q + 11387) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 34162 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 13824 * q + 11387) (w := 6912 * q + 5693) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 17081 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 34162) (w := 20736 * q + 17081) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 51244 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 20736 * q + 17081) (w := 10368 * q + 8540) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 25622 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 51244) (w := 31104 * q + 25622) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 15552 * q + 12811 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 31104 * q + 25622) (w := 15552 * q + 12811) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 38434 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 15552 * q + 12811) (w := 7776 * q + 6405) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 19217 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 38434) (w := 23328 * q + 19217) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 57652 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 23328 * q + 19217) (w := 11664 * q + 9608) (by ring)]; ring
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 28826 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 57652) (w := 34992 * q + 28826) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 14413 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 28826) (w := 17496 * q + 14413) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 43240 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sO (v := 17496 * q + 14413) (w := 8748 * q + 7206) (by ring)]; ring
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 21620 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 43240) (w := 26244 * q + 21620) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 10810 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 21620) (w := 13122 * q + 10810) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 5405 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 10810) (w := 6561 * q + 5405) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_6815 (n : ℕ) (h : n % 8192 = 6815) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 6815 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 6815 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 20446 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 6815) (w := 4096 * q + 3407) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 10223 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 20446) (w := 12288 * q + 10223) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 30670 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 10223) (w := 6144 * q + 5111) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 15335 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 30670) (w := 18432 * q + 15335) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 46006 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 15335) (w := 9216 * q + 7667) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 23003 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 46006) (w := 27648 * q + 23003) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 69010 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 23003) (w := 13824 * q + 11501) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 34505 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 69010) (w := 41472 * q + 34505) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 124416 * q + 103516 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sO (v := 41472 * q + 34505) (w := 20736 * q + 17252) (by ring)]; ring
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 51758 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 124416 * q + 103516) (w := 62208 * q + 51758) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 25879 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 51758) (w := 31104 * q + 25879) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 77638 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 31104 * q + 25879) (w := 15552 * q + 12939) (by ring)]; ring
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 38819 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 77638) (w := 46656 * q + 38819) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 139968 * q + 116458 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sO (v := 46656 * q + 38819) (w := 23328 * q + 19409) (by ring)]; ring
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 58229 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 139968 * q + 116458) (w := 69984 * q + 58229) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 209952 * q + 174688 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sO (v := 69984 * q + 58229) (w := 34992 * q + 29114) (by ring)]; ring
    have e17 : CollatzConjecture.collatzStep^[17] n = 104976 * q + 87344 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 209952 * q + 174688) (w := 104976 * q + 87344) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 43672 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 104976 * q + 87344) (w := 52488 * q + 43672) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 21836 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 43672) (w := 26244 * q + 21836) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 10918 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 21836) (w := 13122 * q + 10918) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 5459 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 10918) (w := 6561 * q + 5459) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_6983 (n : ℕ) (h : n % 8192 = 6983) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 6983 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 6983 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 20950 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 6983) (w := 4096 * q + 3491) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 10475 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 20950) (w := 12288 * q + 10475) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 31426 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 10475) (w := 6144 * q + 5237) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 15713 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 31426) (w := 18432 * q + 15713) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 47140 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 15713) (w := 9216 * q + 7856) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 23570 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 47140) (w := 27648 * q + 23570) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 13824 * q + 11785 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 27648 * q + 23570) (w := 13824 * q + 11785) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 35356 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 13824 * q + 11785) (w := 6912 * q + 5892) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 17678 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 35356) (w := 20736 * q + 17678) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 10368 * q + 8839 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 20736 * q + 17678) (w := 10368 * q + 8839) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 26518 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sO (v := 10368 * q + 8839) (w := 5184 * q + 4419) (by ring)]; ring
    have e12 : CollatzConjecture.collatzStep^[12] n = 15552 * q + 13259 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 31104 * q + 26518) (w := 15552 * q + 13259) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 39778 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 15552 * q + 13259) (w := 7776 * q + 6629) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 19889 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 39778) (w := 23328 * q + 19889) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 59668 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 23328 * q + 19889) (w := 11664 * q + 9944) (by ring)]; ring
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 29834 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 59668) (w := 34992 * q + 29834) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 14917 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 29834) (w := 17496 * q + 14917) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 44752 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sO (v := 17496 * q + 14917) (w := 8748 * q + 7458) (by ring)]; ring
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 22376 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 44752) (w := 26244 * q + 22376) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 11188 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 22376) (w := 13122 * q + 11188) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 5594 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 11188) (w := 6561 * q + 5594) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_7023 (n : ℕ) (h : n % 8192 = 7023) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7023 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 7023 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 21070 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 7023) (w := 4096 * q + 3511) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 10535 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 21070) (w := 12288 * q + 10535) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 31606 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 10535) (w := 6144 * q + 5267) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 15803 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 31606) (w := 18432 * q + 15803) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 47410 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 15803) (w := 9216 * q + 7901) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 23705 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 47410) (w := 27648 * q + 23705) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 71116 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 23705) (w := 13824 * q + 11852) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 35558 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 71116) (w := 41472 * q + 35558) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 17779 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 35558) (w := 20736 * q + 17779) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 53338 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 20736 * q + 17779) (w := 10368 * q + 8889) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 26669 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 53338) (w := 31104 * q + 26669) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 80008 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 31104 * q + 26669) (w := 15552 * q + 13334) (by ring)]; ring
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 40004 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 80008) (w := 46656 * q + 40004) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 20002 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 40004) (w := 23328 * q + 20002) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 11664 * q + 10001 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 23328 * q + 20002) (w := 11664 * q + 10001) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 30004 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sO (v := 11664 * q + 10001) (w := 5832 * q + 5000) (by ring)]; ring
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 15002 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 30004) (w := 17496 * q + 15002) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 8748 * q + 7501 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 17496 * q + 15002) (w := 8748 * q + 7501) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 22504 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sO (v := 8748 * q + 7501) (w := 4374 * q + 3750) (by ring)]; ring
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 11252 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 22504) (w := 13122 * q + 11252) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 5626 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 11252) (w := 6561 * q + 5626) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_7079 (n : ℕ) (h : n % 8192 = 7079) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7079 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 7079 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 21238 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 7079) (w := 4096 * q + 3539) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 10619 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 21238) (w := 12288 * q + 10619) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 31858 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 10619) (w := 6144 * q + 5309) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 15929 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 31858) (w := 18432 * q + 15929) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 47788 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 15929) (w := 9216 * q + 7964) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 23894 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 47788) (w := 27648 * q + 23894) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 13824 * q + 11947 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 27648 * q + 23894) (w := 13824 * q + 11947) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 35842 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 13824 * q + 11947) (w := 6912 * q + 5973) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 17921 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 35842) (w := 20736 * q + 17921) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 53764 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 20736 * q + 17921) (w := 10368 * q + 8960) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 26882 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 53764) (w := 31104 * q + 26882) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 15552 * q + 13441 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 31104 * q + 26882) (w := 15552 * q + 13441) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 40324 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 15552 * q + 13441) (w := 7776 * q + 6720) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 20162 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 40324) (w := 23328 * q + 20162) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 11664 * q + 10081 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 23328 * q + 20162) (w := 11664 * q + 10081) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 30244 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sO (v := 11664 * q + 10081) (w := 5832 * q + 5040) (by ring)]; ring
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 15122 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 30244) (w := 17496 * q + 15122) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 8748 * q + 7561 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 17496 * q + 15122) (w := 8748 * q + 7561) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 22684 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sO (v := 8748 * q + 7561) (w := 4374 * q + 3780) (by ring)]; ring
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 11342 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 22684) (w := 13122 * q + 11342) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 5671 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 11342) (w := 6561 * q + 5671) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_7259 (n : ℕ) (h : n % 8192 = 7259) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7259 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 7259 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 21778 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 7259) (w := 4096 * q + 3629) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 10889 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 21778) (w := 12288 * q + 10889) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 32668 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 10889) (w := 6144 * q + 5444) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 16334 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 32668) (w := 18432 * q + 16334) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 9216 * q + 8167 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sE (v := 18432 * q + 16334) (w := 9216 * q + 8167) (by ring)]
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 24502 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sO (v := 9216 * q + 8167) (w := 4608 * q + 4083) (by ring)]; ring
    have e7 : CollatzConjecture.collatzStep^[7] n = 13824 * q + 12251 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 27648 * q + 24502) (w := 13824 * q + 12251) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 36754 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 13824 * q + 12251) (w := 6912 * q + 6125) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 18377 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 36754) (w := 20736 * q + 18377) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 55132 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 20736 * q + 18377) (w := 10368 * q + 9188) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 27566 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 55132) (w := 31104 * q + 27566) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 15552 * q + 13783 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 31104 * q + 27566) (w := 15552 * q + 13783) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 41350 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 15552 * q + 13783) (w := 7776 * q + 6891) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 20675 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 41350) (w := 23328 * q + 20675) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 62026 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 23328 * q + 20675) (w := 11664 * q + 10337) (by ring)]; ring
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 31013 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 62026) (w := 34992 * q + 31013) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 104976 * q + 93040 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sO (v := 34992 * q + 31013) (w := 17496 * q + 15506) (by ring)]; ring
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 46520 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 104976 * q + 93040) (w := 52488 * q + 46520) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 23260 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 46520) (w := 26244 * q + 23260) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 11630 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 23260) (w := 13122 * q + 11630) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 5815 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 11630) (w := 6561 * q + 5815) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_7375 (n : ℕ) (h : n % 8192 = 7375) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7375 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 7375 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 22126 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 7375) (w := 4096 * q + 3687) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 11063 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 22126) (w := 12288 * q + 11063) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 33190 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 11063) (w := 6144 * q + 5531) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 16595 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 33190) (w := 18432 * q + 16595) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 49786 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 16595) (w := 9216 * q + 8297) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 24893 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 49786) (w := 27648 * q + 24893) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 74680 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 24893) (w := 13824 * q + 12446) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 37340 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 74680) (w := 41472 * q + 37340) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 18670 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 37340) (w := 20736 * q + 18670) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 10368 * q + 9335 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 20736 * q + 18670) (w := 10368 * q + 9335) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 28006 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sO (v := 10368 * q + 9335) (w := 5184 * q + 4667) (by ring)]; ring
    have e12 : CollatzConjecture.collatzStep^[12] n = 15552 * q + 14003 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 31104 * q + 28006) (w := 15552 * q + 14003) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 42010 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 15552 * q + 14003) (w := 7776 * q + 7001) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 21005 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 42010) (w := 23328 * q + 21005) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 63016 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 23328 * q + 21005) (w := 11664 * q + 10502) (by ring)]; ring
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 31508 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 63016) (w := 34992 * q + 31508) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 15754 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 31508) (w := 17496 * q + 15754) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 8748 * q + 7877 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 17496 * q + 15754) (w := 8748 * q + 7877) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 23632 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sO (v := 8748 * q + 7877) (w := 4374 * q + 3938) (by ring)]; ring
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 11816 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 23632) (w := 13122 * q + 11816) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 5908 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 11816) (w := 6561 * q + 5908) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_7399 (n : ℕ) (h : n % 8192 = 7399) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7399 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 7399 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 22198 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 7399) (w := 4096 * q + 3699) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 11099 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 22198) (w := 12288 * q + 11099) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 33298 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 11099) (w := 6144 * q + 5549) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 16649 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 33298) (w := 18432 * q + 16649) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 49948 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 16649) (w := 9216 * q + 8324) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 24974 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 49948) (w := 27648 * q + 24974) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 13824 * q + 12487 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 27648 * q + 24974) (w := 13824 * q + 12487) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 37462 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 13824 * q + 12487) (w := 6912 * q + 6243) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 18731 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 37462) (w := 20736 * q + 18731) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 56194 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 20736 * q + 18731) (w := 10368 * q + 9365) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 28097 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 56194) (w := 31104 * q + 28097) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 84292 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 31104 * q + 28097) (w := 15552 * q + 14048) (by ring)]; ring
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 42146 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 84292) (w := 46656 * q + 42146) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 21073 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 42146) (w := 23328 * q + 21073) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 63220 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 23328 * q + 21073) (w := 11664 * q + 10536) (by ring)]; ring
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 31610 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 63220) (w := 34992 * q + 31610) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 15805 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 31610) (w := 17496 * q + 15805) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 47416 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sO (v := 17496 * q + 15805) (w := 8748 * q + 7902) (by ring)]; ring
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 23708 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 47416) (w := 26244 * q + 23708) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 11854 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 23708) (w := 13122 * q + 11854) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 5927 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 11854) (w := 6561 * q + 5927) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_7495 (n : ℕ) (h : n % 8192 = 7495) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7495 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 7495 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 22486 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 7495) (w := 4096 * q + 3747) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 11243 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 22486) (w := 12288 * q + 11243) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 33730 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 11243) (w := 6144 * q + 5621) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 16865 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 33730) (w := 18432 * q + 16865) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 50596 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 16865) (w := 9216 * q + 8432) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 25298 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 50596) (w := 27648 * q + 25298) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 13824 * q + 12649 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 27648 * q + 25298) (w := 13824 * q + 12649) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 37948 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 13824 * q + 12649) (w := 6912 * q + 6324) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 18974 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 37948) (w := 20736 * q + 18974) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 10368 * q + 9487 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 20736 * q + 18974) (w := 10368 * q + 9487) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 28462 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sO (v := 10368 * q + 9487) (w := 5184 * q + 4743) (by ring)]; ring
    have e12 : CollatzConjecture.collatzStep^[12] n = 15552 * q + 14231 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 31104 * q + 28462) (w := 15552 * q + 14231) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 42694 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 15552 * q + 14231) (w := 7776 * q + 7115) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 21347 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 42694) (w := 23328 * q + 21347) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 64042 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 23328 * q + 21347) (w := 11664 * q + 10673) (by ring)]; ring
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 32021 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 64042) (w := 34992 * q + 32021) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 104976 * q + 96064 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sO (v := 34992 * q + 32021) (w := 17496 * q + 16010) (by ring)]; ring
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 48032 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 104976 * q + 96064) (w := 52488 * q + 48032) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 24016 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 48032) (w := 26244 * q + 24016) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 12008 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 24016) (w := 13122 * q + 12008) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 6004 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 12008) (w := 6561 * q + 6004) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_7631 (n : ℕ) (h : n % 8192 = 7631) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7631 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 7631 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 22894 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 7631) (w := 4096 * q + 3815) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 11447 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 22894) (w := 12288 * q + 11447) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 34342 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 11447) (w := 6144 * q + 5723) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 17171 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 34342) (w := 18432 * q + 17171) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 51514 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 17171) (w := 9216 * q + 8585) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 25757 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 51514) (w := 27648 * q + 25757) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 77272 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 25757) (w := 13824 * q + 12878) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 38636 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 77272) (w := 41472 * q + 38636) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 19318 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 38636) (w := 20736 * q + 19318) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 10368 * q + 9659 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 20736 * q + 19318) (w := 10368 * q + 9659) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 28978 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sO (v := 10368 * q + 9659) (w := 5184 * q + 4829) (by ring)]; ring
    have e12 : CollatzConjecture.collatzStep^[12] n = 15552 * q + 14489 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 31104 * q + 28978) (w := 15552 * q + 14489) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 43468 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 15552 * q + 14489) (w := 7776 * q + 7244) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 21734 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 43468) (w := 23328 * q + 21734) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 11664 * q + 10867 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 23328 * q + 21734) (w := 11664 * q + 10867) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 32602 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sO (v := 11664 * q + 10867) (w := 5832 * q + 5433) (by ring)]; ring
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 16301 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 32602) (w := 17496 * q + 16301) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 48904 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sO (v := 17496 * q + 16301) (w := 8748 * q + 8150) (by ring)]; ring
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 24452 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 48904) (w := 26244 * q + 24452) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 12226 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 24452) (w := 13122 * q + 12226) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 6113 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 12226) (w := 6561 * q + 6113) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_7791 (n : ℕ) (h : n % 8192 = 7791) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7791 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 7791 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 23374 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 7791) (w := 4096 * q + 3895) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 11687 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 23374) (w := 12288 * q + 11687) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 35062 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 11687) (w := 6144 * q + 5843) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 17531 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 35062) (w := 18432 * q + 17531) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 52594 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 17531) (w := 9216 * q + 8765) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 26297 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 52594) (w := 27648 * q + 26297) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 78892 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 26297) (w := 13824 * q + 13148) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 39446 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 78892) (w := 41472 * q + 39446) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 19723 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 39446) (w := 20736 * q + 19723) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 59170 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 20736 * q + 19723) (w := 10368 * q + 9861) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 29585 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 59170) (w := 31104 * q + 29585) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 88756 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 31104 * q + 29585) (w := 15552 * q + 14792) (by ring)]; ring
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 44378 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 88756) (w := 46656 * q + 44378) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 22189 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 44378) (w := 23328 * q + 22189) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 66568 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 23328 * q + 22189) (w := 11664 * q + 11094) (by ring)]; ring
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 33284 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 66568) (w := 34992 * q + 33284) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 16642 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 33284) (w := 17496 * q + 16642) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 8748 * q + 8321 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 17496 * q + 16642) (w := 8748 * q + 8321) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 24964 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sO (v := 8748 * q + 8321) (w := 4374 * q + 4160) (by ring)]; ring
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 12482 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 24964) (w := 13122 * q + 12482) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 6241 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 12482) (w := 6561 * q + 6241) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_7847 (n : ℕ) (h : n % 8192 = 7847) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7847 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 7847 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 23542 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 7847) (w := 4096 * q + 3923) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 11771 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 23542) (w := 12288 * q + 11771) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 35314 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 11771) (w := 6144 * q + 5885) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 17657 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 35314) (w := 18432 * q + 17657) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 52972 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 17657) (w := 9216 * q + 8828) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 26486 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 52972) (w := 27648 * q + 26486) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 13824 * q + 13243 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 27648 * q + 26486) (w := 13824 * q + 13243) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 39730 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 13824 * q + 13243) (w := 6912 * q + 6621) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 19865 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 39730) (w := 20736 * q + 19865) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 59596 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 20736 * q + 19865) (w := 10368 * q + 9932) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 29798 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 59596) (w := 31104 * q + 29798) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 15552 * q + 14899 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 31104 * q + 29798) (w := 15552 * q + 14899) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 44698 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 15552 * q + 14899) (w := 7776 * q + 7449) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 22349 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 44698) (w := 23328 * q + 22349) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 67048 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 23328 * q + 22349) (w := 11664 * q + 11174) (by ring)]; ring
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 33524 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 67048) (w := 34992 * q + 33524) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 16762 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 33524) (w := 17496 * q + 16762) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 8748 * q + 8381 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 17496 * q + 16762) (w := 8748 * q + 8381) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 25144 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sO (v := 8748 * q + 8381) (w := 4374 * q + 4190) (by ring)]; ring
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 12572 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 25144) (w := 13122 * q + 12572) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 6286 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 12572) (w := 6561 * q + 6286) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_7911 (n : ℕ) (h : n % 8192 = 7911) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7911 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 7911 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 23734 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 7911) (w := 4096 * q + 3955) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 11867 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 23734) (w := 12288 * q + 11867) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 35602 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 11867) (w := 6144 * q + 5933) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 17801 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 35602) (w := 18432 * q + 17801) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 53404 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 17801) (w := 9216 * q + 8900) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 26702 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 53404) (w := 27648 * q + 26702) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 13824 * q + 13351 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 27648 * q + 26702) (w := 13824 * q + 13351) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 40054 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 13824 * q + 13351) (w := 6912 * q + 6675) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 20027 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 40054) (w := 20736 * q + 20027) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 60082 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 20736 * q + 20027) (w := 10368 * q + 10013) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 30041 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 60082) (w := 31104 * q + 30041) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 90124 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 31104 * q + 30041) (w := 15552 * q + 15020) (by ring)]; ring
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 45062 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 90124) (w := 46656 * q + 45062) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 22531 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 45062) (w := 23328 * q + 22531) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 69984 * q + 67594 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sO (v := 23328 * q + 22531) (w := 11664 * q + 11265) (by ring)]; ring
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 33797 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 69984 * q + 67594) (w := 34992 * q + 33797) (by ring)]
    have e17 : CollatzConjecture.collatzStep^[17] n = 104976 * q + 101392 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sO (v := 34992 * q + 33797) (w := 17496 * q + 16898) (by ring)]; ring
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 50696 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 104976 * q + 101392) (w := 52488 * q + 50696) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 25348 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 50696) (w := 26244 * q + 25348) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 12674 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 25348) (w := 13122 * q + 12674) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 6337 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 12674) (w := 6561 * q + 6337) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_7967 (n : ℕ) (h : n % 8192 = 7967) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7967 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 7967 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 23902 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 7967) (w := 4096 * q + 3983) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 11951 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 23902) (w := 12288 * q + 11951) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 35854 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 11951) (w := 6144 * q + 5975) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 17927 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 35854) (w := 18432 * q + 17927) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 53782 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 17927) (w := 9216 * q + 8963) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 26891 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 53782) (w := 27648 * q + 26891) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 80674 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 26891) (w := 13824 * q + 13445) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 40337 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 80674) (w := 41472 * q + 40337) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 124416 * q + 121012 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sO (v := 41472 * q + 40337) (w := 20736 * q + 20168) (by ring)]; ring
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 60506 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 124416 * q + 121012) (w := 62208 * q + 60506) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 30253 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 60506) (w := 31104 * q + 30253) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 90760 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 31104 * q + 30253) (w := 15552 * q + 15126) (by ring)]; ring
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 45380 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 90760) (w := 46656 * q + 45380) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 22690 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 45380) (w := 23328 * q + 22690) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 11664 * q + 11345 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 23328 * q + 22690) (w := 11664 * q + 11345) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 34036 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sO (v := 11664 * q + 11345) (w := 5832 * q + 5672) (by ring)]; ring
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 17018 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 34036) (w := 17496 * q + 17018) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 8748 * q + 8509 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sE (v := 17496 * q + 17018) (w := 8748 * q + 8509) (by ring)]
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 25528 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sO (v := 8748 * q + 8509) (w := 4374 * q + 4254) (by ring)]; ring
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 12764 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 25528) (w := 13122 * q + 12764) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 6382 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 12764) (w := 6561 * q + 6382) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_8047 (n : ℕ) (h : n % 8192 = 8047) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 8047 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 8047 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 24142 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 8047) (w := 4096 * q + 4023) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 12071 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 24142) (w := 12288 * q + 12071) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 36214 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 12071) (w := 6144 * q + 6035) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 18107 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 36214) (w := 18432 * q + 18107) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 54322 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 18107) (w := 9216 * q + 9053) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 27161 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 54322) (w := 27648 * q + 27161) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 82944 * q + 81484 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 27648 * q + 27161) (w := 13824 * q + 13580) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 40742 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 82944 * q + 81484) (w := 41472 * q + 40742) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 20371 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 40742) (w := 20736 * q + 20371) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 61114 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 20736 * q + 20371) (w := 10368 * q + 10185) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 30557 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 61114) (w := 31104 * q + 30557) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 93312 * q + 91672 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 31104 * q + 30557) (w := 15552 * q + 15278) (by ring)]; ring
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 45836 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 93312 * q + 91672) (w := 46656 * q + 45836) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 22918 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 45836) (w := 23328 * q + 22918) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 11664 * q + 11459 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 23328 * q + 22918) (w := 11664 * q + 11459) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 34378 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sO (v := 11664 * q + 11459) (w := 5832 * q + 5729) (by ring)]; ring
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 17189 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 34378) (w := 17496 * q + 17189) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 51568 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sO (v := 17496 * q + 17189) (w := 8748 * q + 8594) (by ring)]; ring
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 25784 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 51568) (w := 26244 * q + 25784) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 12892 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 25784) (w := 13122 * q + 12892) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 6446 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 12892) (w := 6561 * q + 6446) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.C1135.d13_8103 (n : ℕ) (h : n % 8192 = 8103) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 8103 := ⟨n / 8192, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 8192 * q + 8103 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 24576 * q + 24310 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 8192 * q + 8103) (w := 4096 * q + 4051) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 12288 * q + 12155 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 24576 * q + 24310) (w := 12288 * q + 12155) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 36864 * q + 36466 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 12288 * q + 12155) (w := 6144 * q + 6077) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 18432 * q + 18233 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 36864 * q + 36466) (w := 18432 * q + 18233) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 55296 * q + 54700 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 18432 * q + 18233) (w := 9216 * q + 9116) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 27648 * q + 27350 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 55296 * q + 54700) (w := 27648 * q + 27350) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 13824 * q + 13675 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 27648 * q + 27350) (w := 13824 * q + 13675) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 41472 * q + 41026 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 13824 * q + 13675) (w := 6912 * q + 6837) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 20736 * q + 20513 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 41472 * q + 41026) (w := 20736 * q + 20513) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 62208 * q + 61540 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 20736 * q + 20513) (w := 10368 * q + 10256) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 31104 * q + 30770 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 62208 * q + 61540) (w := 31104 * q + 30770) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 15552 * q + 15385 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 31104 * q + 30770) (w := 15552 * q + 15385) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 46656 * q + 46156 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 15552 * q + 15385) (w := 7776 * q + 7692) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 23328 * q + 23078 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 46656 * q + 46156) (w := 23328 * q + 23078) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 11664 * q + 11539 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 23328 * q + 23078) (w := 11664 * q + 11539) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 34992 * q + 34618 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sO (v := 11664 * q + 11539) (w := 5832 * q + 5769) (by ring)]; ring
    have e17 : CollatzConjecture.collatzStep^[17] n = 17496 * q + 17309 := by
      rw [Function.iterate_succ_apply', e16, OMA.C1135.sE (v := 34992 * q + 34618) (w := 17496 * q + 17309) (by ring)]
    have e18 : CollatzConjecture.collatzStep^[18] n = 52488 * q + 51928 := by
      rw [Function.iterate_succ_apply', e17, OMA.C1135.sO (v := 17496 * q + 17309) (w := 8748 * q + 8654) (by ring)]; ring
    have e19 : CollatzConjecture.collatzStep^[19] n = 26244 * q + 25964 := by
      rw [Function.iterate_succ_apply', e18, OMA.C1135.sE (v := 52488 * q + 51928) (w := 26244 * q + 25964) (by ring)]
    have e20 : CollatzConjecture.collatzStep^[20] n = 13122 * q + 12982 := by
      rw [Function.iterate_succ_apply', e19, OMA.C1135.sE (v := 26244 * q + 25964) (w := 13122 * q + 12982) (by ring)]
    have e21 : CollatzConjecture.collatzStep^[21] n = 6561 * q + 6491 := by
      rw [Function.iterate_succ_apply', e20, OMA.C1135.sE (v := 13122 * q + 12982) (w := 6561 * q + 6491) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H2_R2.H3 := by
  intro n _ _ _ hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact OMA.C1135.d13_191 n h
  · exact OMA.C1135.d13_207 n h
  · exact OMA.C1135.d13_255 n h
  · exact OMA.C1135.d13_303 n h
  · exact OMA.C1135.d13_539 n h
  · exact OMA.C1135.d13_543 n h
  · exact OMA.C1135.d13_623 n h
  · exact OMA.C1135.d13_679 n h
  · exact OMA.C1135.d13_719 n h
  · exact OMA.C1135.d13_799 n h
  · exact OMA.C1135.d13_1071 n h
  · exact OMA.C1135.d13_1135 n h
  · exact OMA.C1135.d13_1191 n h
  · exact OMA.C1135.d13_1215 n h
  · exact OMA.C1135.d13_1247 n h
  · exact OMA.C1135.d13_1327 n h
  · exact OMA.C1135.d13_1563 n h
  · exact OMA.C1135.d13_1567 n h
  · exact OMA.C1135.d13_1727 n h
  · exact OMA.C1135.d13_1983 n h
  · exact OMA.C1135.d13_2015 n h
  · exact OMA.C1135.d13_2075 n h
  · exact OMA.C1135.d13_2079 n h
  · exact OMA.C1135.d13_2095 n h
  · exact OMA.C1135.d13_2271 n h
  · exact OMA.C1135.d13_2331 n h
  · exact OMA.C1135.d13_2431 n h
  · exact OMA.C1135.d13_2607 n h
  · exact OMA.C1135.d13_2663 n h
  · exact OMA.C1135.d13_3039 n h
  · exact OMA.C1135.d13_3067 n h
  · exact OMA.C1135.d13_3135 n h
  · exact OMA.C1135.d13_3455 n h
  · exact OMA.C1135.d13_3483 n h
  · exact OMA.C1135.d13_3551 n h
  · exact OMA.C1135.d13_3687 n h
  · exact OMA.C1135.d13_3835 n h
  · exact OMA.C1135.d13_3903 n h
  · exact OMA.C1135.d13_3967 n h
  · exact OMA.C1135.d13_4079 n h
  · exact OMA.C1135.d13_4091 n h
  · exact OMA.C1135.d13_4159 n h
  · exact OMA.C1135.d13_4199 n h
  · exact OMA.C1135.d13_4223 n h
  · exact OMA.C1135.d13_4251 n h
  · exact OMA.C1135.d13_4455 n h
  · exact OMA.C1135.d13_4507 n h
  · exact OMA.C1135.d13_4859 n h
  · exact OMA.C1135.d13_4927 n h
  · exact OMA.C1135.d13_4955 n h
  · exact OMA.C1135.d13_5023 n h
  · exact OMA.C1135.d13_5103 n h
  · exact OMA.C1135.d13_5191 n h
  · exact OMA.C1135.d13_5275 n h
  · exact OMA.C1135.d13_5371 n h
  · exact OMA.C1135.d13_5439 n h
  · exact OMA.C1135.d13_5607 n h
  · exact OMA.C1135.d13_5615 n h
  · exact OMA.C1135.d13_5723 n h
  · exact OMA.C1135.d13_5787 n h
  · exact OMA.C1135.d13_5871 n h
  · exact OMA.C1135.d13_5959 n h
  · exact OMA.C1135.d13_5979 n h
  · exact OMA.C1135.d13_6047 n h
  · exact OMA.C1135.d13_6215 n h
  · exact OMA.C1135.d13_6375 n h
  · exact OMA.C1135.d13_6559 n h
  · exact OMA.C1135.d13_6607 n h
  · exact OMA.C1135.d13_6631 n h
  · exact OMA.C1135.d13_6747 n h
  · exact OMA.C1135.d13_6815 n h
  · exact OMA.C1135.d13_6983 n h
  · exact OMA.C1135.d13_7023 n h
  · exact OMA.C1135.d13_7079 n h
  · exact OMA.C1135.d13_7259 n h
  · exact OMA.C1135.d13_7375 n h
  · exact OMA.C1135.d13_7399 n h
  · exact OMA.C1135.d13_7495 n h
  · exact OMA.C1135.d13_7631 n h
  · exact OMA.C1135.d13_7791 n h
  · exact OMA.C1135.d13_7847 n h
  · exact OMA.C1135.d13_7911 n h
  · exact OMA.C1135.d13_7967 n h
  · exact OMA.C1135.d13_8047 n h
  · exact OMA.C1135.d13_8103 n h
