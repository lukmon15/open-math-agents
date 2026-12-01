import OMAStatements.S_oeis_a235063

namespace OMA.S_oeis_a235063_proof

open OMA.S_oeis_a235063

-- Section 1: 2x2 matrices and continued fraction folding

private structure Mat2 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

private def Mat2.one : Mat2 := ⟨1, 0, 0, 1⟩

private def Mat2.step (x : ℕ) : Mat2 := ⟨(x : ℤ), 1, 1, 0⟩

private def Mat2.mul (M N : Mat2) : Mat2 :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩

private def Mat2.transpose (M : Mat2) : Mat2 := ⟨M.a, M.c, M.b, M.d⟩

private def Mat2.det (M : Mat2) : ℤ := M.a * M.d - M.b * M.c

private lemma Mat2.one_mul (M : Mat2) : Mat2.mul Mat2.one M = M := by
  cases M; simp [Mat2.mul, Mat2.one]

private lemma Mat2.mul_one (M : Mat2) : Mat2.mul M Mat2.one = M := by
  cases M; simp [Mat2.mul, Mat2.one]

private lemma Mat2.mul_assoc (A B C : Mat2) :
    Mat2.mul (Mat2.mul A B) C = Mat2.mul A (Mat2.mul B C) := by
  cases A; cases B; cases C
  simp only [Mat2.mul, Mat2.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

private lemma Mat2.transpose_mul (A B : Mat2) :
    (Mat2.mul A B).transpose = Mat2.mul B.transpose A.transpose := by
  cases A; cases B
  simp only [Mat2.mul, Mat2.transpose, Mat2.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

private lemma Mat2.transpose_one : Mat2.one.transpose = Mat2.one := rfl

private lemma Mat2.transpose_step (x : ℕ) : (Mat2.step x).transpose = Mat2.step x := rfl

private lemma Mat2.det_mul (A B : Mat2) : (Mat2.mul A B).det = A.det * B.det := by
  cases A; cases B; simp only [Mat2.mul, Mat2.det]; ring

private lemma Mat2.det_one : Mat2.one.det = 1 := by simp [Mat2.one, Mat2.det]

private lemma Mat2.det_step (x : ℕ) : (Mat2.step x).det = -1 := by
  simp [Mat2.step, Mat2.det]

private lemma Mat2.step_zero_collapse (x y : ℕ) :
    Mat2.mul (Mat2.mul (Mat2.step x) (Mat2.step 0)) (Mat2.step y) = Mat2.step (x + y) := by
  simp only [Mat2.mul, Mat2.step, Mat2.mk.injEq, Nat.cast_add]
  exact ⟨by ring, by ring, by ring, by ring⟩

private def matProd : List ℕ → Mat2
  | [] => Mat2.one
  | x :: xs => Mat2.mul (Mat2.step x) (matProd xs)

private lemma matProd_append (xs ys : List ℕ) :
    matProd (xs ++ ys) = Mat2.mul (matProd xs) (matProd ys) := by
  induction xs with
  | nil => simp [matProd, Mat2.one_mul]
  | cons x xs ih => simp [matProd, ih, Mat2.mul_assoc]

private lemma matProd_reverse (xs : List ℕ) :
    matProd xs.reverse = (matProd xs).transpose := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.reverse_cons, matProd_append, matProd, ih, Mat2.mul_one,
      Mat2.transpose_mul, Mat2.transpose_step]

private lemma det_matProd (xs : List ℕ) : (matProd xs).det = (-1 : ℤ) ^ xs.length := by
  induction xs with
  | nil => simp [matProd, Mat2.det_one]
  | cons x xs ih =>
    simp [matProd, Mat2.det_mul, Mat2.det_step, ih, pow_succ']

private lemma matProd_nonneg (xs : List ℕ) :
    0 ≤ (matProd xs).a ∧ 0 ≤ (matProd xs).b ∧ 0 ≤ (matProd xs).c ∧ 0 ≤ (matProd xs).d := by
  induction xs with
  | nil => simp [matProd, Mat2.one]
  | cons x xs ih =>
    rcases ih with ⟨ha, hb, hc, hd⟩
    simp only [matProd, Mat2.mul, Mat2.step, one_mul, zero_mul, add_zero]
    exact ⟨by positivity, by positivity, ha, hb⟩

private lemma matProd_pos_a (xs : List ℕ) (h : ∀ a ∈ xs, 1 ≤ a) : 0 < (matProd xs).a := by
  induction xs with
  | nil => simp [matProd, Mat2.one]
  | cons x xs ih =>
    have hx : (1 : ℤ) ≤ (x : ℤ) := by exact_mod_cast h x (by simp)
    have ha : 0 < (matProd xs).a := ih fun a ha => h a (by simp [ha])
    have hc : 0 ≤ (matProd xs).c := (matProd_nonneg xs).2.2.1
    simp only [matProd, Mat2.mul, Mat2.step, one_mul]
    nlinarith

private lemma folding_identity_one (U : Mat2) (hdet : U.det = -1) :
    let M := Mat2.mul U (Mat2.step 1)
    let M' := Mat2.mul (Mat2.mul (Mat2.mul U (Mat2.step 2)) (Mat2.step 0)) U.transpose
    M'.a = M.a ^ 2 ∧ M'.c = M.c * M.a + 1 := by
  cases U with
  | mk u1 u2 u3 u4 =>
    simp only [Mat2.det] at hdet
    simp only [Mat2.mul, Mat2.step, Mat2.transpose]
    constructor
    · ring
    · linear_combination -hdet

-- Section 2: The folding list for A007400 and its closed-form sequence d

private def d (n : ℕ) : ℕ :=
  if n = 0 then 4
  else match n % 8 with
    | 0 => d (n / 2)
    | 1 => 2
    | 2 => 4
    | 3 => if (n / 8) % 2 = 0 then 4 else 6
    | 4 => if (n / 8) % 2 = 0 then 6 else 4
    | 5 => 4
    | 6 => 2
    | _ => d (n / 2)
termination_by n
decreasing_by all_goals omega

private lemma d_zero : d 0 = 4 := by rw [d]; simp

private lemma d_mod8_0 {n : ℕ} (h : n % 8 = 0) : d n = d (n / 2) := by
  by_cases h0 : n = 0
  · subst h0; rfl
  · conv_lhs => rw [d]
    simp [h0, h]

private lemma d_mod8_1 {n : ℕ} (h : n % 8 = 1) : d n = 2 := by
  conv_lhs => rw [d]
  have hne : n ≠ 0 := by omega
  simp [hne, h]

private lemma d_mod8_2 {n : ℕ} (h : n % 8 = 2) : d n = 4 := by
  conv_lhs => rw [d]
  have hne : n ≠ 0 := by omega
  simp [hne, h]

private lemma d_mod8_3 {n : ℕ} (h : n % 8 = 3) :
    d n = if (n / 8) % 2 = 0 then 4 else 6 := by
  conv_lhs => rw [d]
  have hne : n ≠ 0 := by omega
  simp [hne, h]

private lemma d_mod8_4 {n : ℕ} (h : n % 8 = 4) :
    d n = if (n / 8) % 2 = 0 then 6 else 4 := by
  conv_lhs => rw [d]
  have hne : n ≠ 0 := by omega
  simp [hne, h]

private lemma d_mod8_5 {n : ℕ} (h : n % 8 = 5) : d n = 4 := by
  conv_lhs => rw [d]
  have hne : n ≠ 0 := by omega
  simp [hne, h]

private lemma d_mod8_6 {n : ℕ} (h : n % 8 = 6) : d n = 2 := by
  conv_lhs => rw [d]
  have hne : n ≠ 0 := by omega
  simp [hne, h]

private lemma d_mod8_7 {n : ℕ} (h : n % 8 = 7) : d n = d (n / 2) := by
  conv_lhs => rw [d]
  have hne : n ≠ 0 := by omega
  simp [hne, h]

private lemma d_ge_two_and_even (n : ℕ) : 2 ≤ d n ∧ Even (d n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n = 0
    · subst h0; rw [d_zero]; exact ⟨by omega, ⟨2, rfl⟩⟩
    · have hdiv : n / 2 < n := by omega
      have hmod : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨
          n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by omega
      rcases hmod with h | h | h | h | h | h | h | h
      · rw [d_mod8_0 h]; exact ih _ hdiv
      · rw [d_mod8_1 h]; exact ⟨by omega, ⟨1, rfl⟩⟩
      · rw [d_mod8_2 h]; exact ⟨by omega, ⟨2, rfl⟩⟩
      · rw [d_mod8_3 h]; split_ifs <;> exact ⟨by omega, by first | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩⟩
      · rw [d_mod8_4 h]; split_ifs <;> exact ⟨by omega, by first | exact ⟨3, rfl⟩ | exact ⟨2, rfl⟩⟩
      · rw [d_mod8_5 h]; exact ⟨by omega, ⟨2, rfl⟩⟩
      · rw [d_mod8_6 h]; exact ⟨by omega, ⟨1, rfl⟩⟩
      · rw [d_mod8_7 h]; exact ih _ hdiv

private lemma d_pow_two (k : ℕ) : d (2 ^ (k + 2)) = 6 := by
  induction k with
  | zero =>
    rw [show 2 ^ (0 + 2) = 4 by norm_num, d_mod8_4 (by omega)]
    simp
  | succ k ih =>
    have hpow : 2 ^ (k + 1 + 2) = 2 * 2 ^ (k + 2) := by
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ']
    have h8 : 8 ∣ 2 ^ (k + 1 + 2) := by
      rw [show k + 1 + 2 = k + 3 by omega, pow_add]
      exact ⟨2 ^ k, by ring⟩
    rw [d_mod8_0 (Nat.mod_eq_zero_of_dvd h8), hpow, Nat.mul_div_cancel_left _ (by omega), ih]

private lemma d_pow_two_sub_one (k : ℕ) : d (2 ^ (k + 2) - 1) = 4 := by
  induction k with
  | zero =>
    rw [show 2 ^ (0 + 2) - 1 = 3 by norm_num, d_mod8_3 (by omega)]
    simp
  | succ k ih =>
    have h8 : 8 ∣ 2 ^ (k + 1 + 2) := by
      rw [show k + 1 + 2 = k + 3 by omega, pow_add]
      exact ⟨2 ^ k, by ring⟩
    rcases h8 with ⟨M, hM⟩
    have hMpos : 1 ≤ M := by
      have : 0 < 2 ^ (k + 1 + 2) := pow_pos (by omega) _
      omega
    have hmod7 : (2 ^ (k + 1 + 2) - 1) % 8 = 7 := by omega
    have hdiv : (2 ^ (k + 1 + 2) - 1) / 2 = 2 ^ (k + 2) - 1 := by
      have hpow : 2 ^ (k + 1 + 2) = 2 * 2 ^ (k + 2) := by
        rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ']
      have hp : 1 ≤ 2 ^ (k + 2) := Nat.one_le_pow _ _ (by omega)
      omega
    rw [d_mod8_7 hmod7, hdiv, ih]

private lemma d_reflect (k : ℕ) :
    ∀ j : ℕ, 1 ≤ j → j < 2 ^ (k + 2) → d (2 ^ (k + 2) + j) = d (2 ^ (k + 2) - 1 - j) := by
  induction k with
  | zero =>
    intro j hj1 hj2
    have hj : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj with rfl | rfl | rfl
    · rw [show 2 ^ (0 + 2) + 1 = 5 by norm_num, show 2 ^ (0 + 2) - 1 - 1 = 2 by norm_num,
        d_mod8_5 (by omega), d_mod8_2 (by omega)]
    · rw [show 2 ^ (0 + 2) + 2 = 6 by norm_num, show 2 ^ (0 + 2) - 1 - 2 = 1 by norm_num,
        d_mod8_6 (by omega), d_mod8_1 (by omega)]
    · rw [show 2 ^ (0 + 2) + 3 = 7 by norm_num, show 2 ^ (0 + 2) - 1 - 3 = 0 by norm_num,
        d_mod8_7 (by omega), show 7 / 2 = 3 by norm_num, d_mod8_3 (by omega), d_zero]
      simp
  | succ k ih =>
    intro j hj1 hj2
    set m := 2 ^ (k + 2)
    have hm_ge : 4 ≤ m := by
      have : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa [m] using this
    have hm2 : 2 ^ (k + 1 + 2) = 2 * m := by
      dsimp only [m]
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ']
    have h8 : 8 ∣ 2 * m := by
      have : 4 ∣ m := by
        dsimp only [m]
        rw [pow_add]
        exact ⟨2 ^ k, by ring⟩
      omega
    rcases h8 with ⟨M, hM⟩
    rw [hm2] at hj2 ⊢
    have hmod : j % 8 = 0 ∨ j % 8 = 1 ∨ j % 8 = 2 ∨ j % 8 = 3 ∨
        j % 8 = 4 ∨ j % 8 = 5 ∨ j % 8 = 6 ∨ j % 8 = 7 := by omega
    rcases hmod with h | h | h | h | h | h | h | h
    · -- j % 8 = 0
      rw [d_mod8_0 (n := 2 * m + j) (by omega),
          d_mod8_7 (n := 2 * m - 1 - j) (by omega)]
      have h1 : (2 * m + j) / 2 = m + j / 2 := by omega
      have h2 : (2 * m - 1 - j) / 2 = m - 1 - j / 2 := by omega
      rw [h1, h2]
      exact ih (j / 2) (by omega) (by omega)
    · -- j % 8 = 1
      rw [d_mod8_1 (by omega), d_mod8_6 (by omega)]
    · -- j % 8 = 2
      rw [d_mod8_2 (by omega), d_mod8_5 (by omega)]
    · -- j % 8 = 3
      rw [d_mod8_3 (by omega), d_mod8_4 (by omega)]
      have hopp : ((2 * m + j) / 8 + (2 * m - 1 - j) / 8) % 2 = 1 := by omega
      split_ifs <;> first | rfl | omega
    · -- j % 8 = 4
      rw [d_mod8_4 (by omega), d_mod8_3 (by omega)]
      have hopp : ((2 * m + j) / 8 + (2 * m - 1 - j) / 8) % 2 = 1 := by omega
      split_ifs <;> first | rfl | omega
    · -- j % 8 = 5
      rw [d_mod8_5 (by omega), d_mod8_2 (by omega)]
    · -- j % 8 = 6
      rw [d_mod8_6 (by omega), d_mod8_1 (by omega)]
    · -- j % 8 = 7
      rw [d_mod8_7 (n := 2 * m + j) (by omega),
          d_mod8_0 (n := 2 * m - 1 - j) (by omega)]
      have h1 : (2 * m + j) / 2 = m + j / 2 := by omega
      have h2 : (2 * m - 1 - j) / 2 = m - 1 - j / 2 := by omega
      rw [h1, h2]
      exact ih (j / 2) (by omega) (by omega)

private def foldList : ℕ → List ℕ
  | 0 => [4, 2, 4, 4]
  | k + 1 => foldList k ++ [6] ++ (foldList k).dropLast.reverse

private lemma foldList_length (k : ℕ) : (foldList k).length = 2 ^ (k + 2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [foldList, List.length_append, List.length_reverse, List.length_dropLast,
      List.length_cons, List.length_nil, ih]
    have hpos : 1 ≤ 2 ^ (k + 2) := Nat.one_le_pow _ _ (by omega)
    have h2 : 2 ^ (k + 1 + 2) = 2 * 2 ^ (k + 2) := by
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ']
    omega

private lemma foldList_getElem (k : ℕ) :
    ∀ i (hi : i < (foldList k).length), (foldList k)[i] = d i := by
  induction k with
  | zero =>
    intro i hi
    have hi4 : i < 4 := hi
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · simp [foldList, d_zero]
    · simp [foldList, d_mod8_1 (by omega : 1 % 8 = 1)]
    · simp [foldList, d_mod8_2 (by omega : 2 % 8 = 2)]
    · simp [foldList, d_mod8_3 (by omega : 3 % 8 = 3)]
  | succ k ih =>
    intro i hi
    set m := 2 ^ (k + 2)
    have hlen_k : (foldList k).length = m := foldList_length k
    have hm_pos : 1 ≤ m := Nat.one_le_pow _ _ (by omega)
    have hlen_next : (foldList (k + 1)).length = 2 * m := by
      rw [foldList_length, show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ']
    have hi2m : i < 2 * m := by omega
    simp only [foldList]
    by_cases h1 : i < m
    · rw [List.getElem_append_left (by simp [hlen_k]; omega),
          List.getElem_append_left (by omega)]
      exact ih i (by omega)
    · by_cases h2 : i = m
      · subst h2
        rw [List.getElem_append_left (by simp [hlen_k]),
            List.getElem_append_right (by omega)]
        simp [hlen_k, m, d_pow_two k]
      · rw [List.getElem_append_right (by simp [hlen_k]; omega)]
        have hlen_pre : (foldList k ++ [6]).length = m + 1 := by simp [hlen_k]
        have hlen_drop : (foldList k).dropLast.length = m - 1 := by
          rw [List.length_dropLast, hlen_k]
        rw [List.getElem_reverse]
        have hidx : (foldList k).dropLast.length - 1 - (i - (foldList k ++ [6]).length) =
            m - 1 - (i - m) := by omega
        rw [List.getElem_dropLast]
        have heq_idx :
            (foldList k)[(foldList k).dropLast.length - 1 - (i - (foldList k ++ [6]).length)]'(by omega) =
              (foldList k)[m - 1 - (i - m)]'(by omega) := by
          congr 1
        rw [heq_idx, ih (m - 1 - (i - m)) (by omega)]
        have href := d_reflect k (i - m) (by omega) (by omega)
        have him : m + (i - m) = i := by omega
        rw [him] at href
        exact href.symm

private lemma foldList_dropLast_append_four (k : ℕ) :
    (foldList k).dropLast ++ [4] = foldList k := by
  have hlen : (foldList k).length = 2 ^ (k + 2) := foldList_length k
  have hpos : 1 ≤ (foldList k).length := by
    rw [hlen]; exact Nat.one_le_pow _ _ (by omega)
  have hne : foldList k ≠ [] := by
    intro h; rw [h] at hpos; simp at hpos
  have hlast : (foldList k).getLast hne = 4 := by
    rw [List.getLast_eq_getElem, foldList_getElem k ((foldList k).length - 1) (by omega), hlen]
    exact d_pow_two_sub_one k
  rw [← hlast, List.dropLast_append_getLast hne]

private def uList (k : ℕ) : List ℕ := 1 :: foldList k

private lemma matProd_uList (k : ℕ) :
    (matProd (uList k ++ [1])).a = (2 : ℤ) ^ (2 ^ (k + 3)) ∧
      ((matProd (uList k ++ [1])).c : ℝ) / ((matProd (uList k ++ [1])).a : ℝ) =
        ∑ r ∈ Finset.range (k + 4), (1 : ℝ) / (2 : ℝ) ^ (2 ^ r) := by
  induction k with
  | zero =>
    have ha : (matProd (uList 0 ++ [1])).a = 256 := by
      simp [uList, foldList, matProd, Mat2.mul, Mat2.step, Mat2.one]
    have hc : (matProd (uList 0 ++ [1])).c = 209 := by
      simp [uList, foldList, matProd, Mat2.mul, Mat2.step, Mat2.one]
    refine ⟨by rw [ha]; norm_num, ?_⟩
    rw [ha, hc]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  | succ k ih =>
    rcases ih with ⟨ha_k, hsum_k⟩
    set U := matProd (uList k)
    have hdet_U : U.det = -1 := by
      dsimp only [U]
      rw [det_matProd]
      have hlen : (uList k).length = 2 ^ (k + 2) + 1 := by
        simp [uList, foldList_length]
      rw [hlen]
      have heven : Even (2 ^ (k + 2)) := by
        rw [show k + 2 = (k + 1) + 1 by omega, pow_succ']
        exact even_two_mul _
      rcases heven with ⟨t, ht⟩
      have hodd : Odd (2 ^ (k + 2) + 1) := ⟨t, by omega⟩
      exact hodd.neg_one_pow
    have hM_eq : matProd (uList k ++ [1]) = Mat2.mul U (Mat2.step 1) := by
      rw [matProd_append]
      simp [U, matProd, Mat2.mul_one]
    have hrev : (uList k).reverse = 4 :: (foldList k).dropLast.reverse ++ [1] := by
      have h1 : uList k = [1] ++ (foldList k).dropLast ++ [4] := by
        simp only [uList, List.cons_append]
        congr 1
        exact (foldList_dropLast_append_four k).symm
      rw [h1]
      simp [List.reverse_append]
    have hM'_eq :
        matProd (uList (k + 1) ++ [1]) =
          Mat2.mul (Mat2.mul (Mat2.mul U (Mat2.step 2)) (Mat2.step 0)) U.transpose := by
      have h1 : U.transpose = matProd (uList k).reverse := (matProd_reverse (uList k)).symm
      rw [h1, hrev]
      have h2 : matProd (4 :: (foldList k).dropLast.reverse ++ [1]) =
          Mat2.mul (Mat2.step 4) (Mat2.mul (matProd (foldList k).dropLast.reverse) (Mat2.step 1)) := by
        simp only [List.cons_append, matProd, matProd_append, Mat2.mul_one]
      rw [h2]
      have h3 :
          Mat2.mul (Mat2.mul (Mat2.mul U (Mat2.step 2)) (Mat2.step 0))
              (Mat2.mul (Mat2.step 4)
                (Mat2.mul (matProd (foldList k).dropLast.reverse) (Mat2.step 1))) =
            Mat2.mul U
              (Mat2.mul (Mat2.mul (Mat2.mul (Mat2.step 2) (Mat2.step 0)) (Mat2.step 4))
                (Mat2.mul (matProd (foldList k).dropLast.reverse) (Mat2.step 1))) := by
        simp only [Mat2.mul_assoc]
      rw [h3, Mat2.step_zero_collapse 2 4]
      simp only [uList, foldList, List.cons_append, matProd, matProd_append, Mat2.mul_one,
        Mat2.mul_assoc, U]
    have hfold := folding_identity_one U hdet_U
    rw [← hM_eq, ← hM'_eq] at hfold
    rcases hfold with ⟨ha_next, hc_next⟩
    have ha_final : (matProd (uList (k + 1) ++ [1])).a = (2 : ℤ) ^ (2 ^ (k + 1 + 3)) := by
      rw [ha_next, ha_k, ← pow_mul, ← pow_succ]
    refine ⟨ha_final, ?_⟩
    rw [hc_next, ha_next, Finset.sum_range_succ, ← hsum_k]
    have hqk_ne : ((matProd (uList k ++ [1])).a : ℝ) ≠ 0 := by
      rw [ha_k]
      exact_mod_cast (pow_ne_zero _ (by omega : (2 : ℤ) ≠ 0))
    have hqk_sq : (((matProd (uList k ++ [1])).a : ℝ) ^ 2) = (2 : ℝ) ^ (2 ^ (k + 4)) := by
      have h1 : ((matProd (uList k ++ [1])).a : ℝ) = (2 : ℝ) ^ (2 ^ (k + 3)) := by
        exact_mod_cast ha_k
      rw [h1, ← pow_mul, ← pow_succ]
    push_cast
    rw [sq, add_div, mul_div_mul_right _ _ hqk_ne, ← sq, hqk_sq]

-- Section 3: Evaluating finite continued fractions, scaling by 1/2, and matching r / c

private noncomputable def cfEval : List ℕ → ℝ → ℝ
  | [], t => t
  | a :: ds, t => 1 / ((a : ℝ) + cfEval ds t)

private lemma cfEval_bounds (ds : List ℕ) (t : ℝ)
    (hds : ∀ a ∈ ds, 1 ≤ a) (ht0 : 0 < t) (ht1 : t < 1) :
    0 < cfEval ds t ∧ cfEval ds t < 1 := by
  induction ds with
  | nil => exact ⟨ht0, ht1⟩
  | cons a ds ih =>
    have ha : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hds a (by simp)
    rcases ih (fun b hb => hds b (by simp [hb])) with ⟨h0, _⟩
    have hden : (1 : ℝ) < (a : ℝ) + cfEval ds t := by linarith
    simp only [cfEval]
    refine ⟨by positivity, ?_⟩
    exact (div_lt_one (by linarith)).mpr hden

private lemma cfEval_pos (ds : List ℕ) (t : ℝ) (ht0 : 0 < t) : 0 < cfEval ds t := by
  induction ds with
  | nil => exact ht0
  | cons a ds ih =>
    simp only [cfEval]
    positivity

private lemma cfEval_eq_matProd (ds : List ℕ) (t : ℝ)
    (hds : ∀ a ∈ ds, 1 ≤ a) (ht0 : 0 < t) :
    cfEval ds t =
      (((matProd ds).c : ℝ) + ((matProd ds).d : ℝ) * t) /
        (((matProd ds).a : ℝ) + ((matProd ds).b : ℝ) * t) := by
  induction ds with
  | nil => simp [cfEval, matProd, Mat2.one]
  | cons a ds ih =>
    have hds' : ∀ b ∈ ds, 1 ≤ b := fun b hb => hds b (by simp [hb])
    have ih' := ih hds'
    have hNa : (0 : ℝ) < ((matProd ds).a : ℝ) := by exact_mod_cast matProd_pos_a ds hds'
    have hNb : (0 : ℝ) ≤ ((matProd ds).b : ℝ) := by exact_mod_cast (matProd_nonneg ds).2.1
    have hNc : (0 : ℝ) ≤ ((matProd ds).c : ℝ) := by exact_mod_cast (matProd_nonneg ds).2.2.1
    have hNd : (0 : ℝ) ≤ ((matProd ds).d : ℝ) := by exact_mod_cast (matProd_nonneg ds).2.2.2
    have hden_pos : (0 : ℝ) < ((matProd ds).a : ℝ) + ((matProd ds).b : ℝ) * t := by nlinarith
    have ha_pos : (0 : ℝ) < (a : ℝ) := by
      have := hds a (by simp)
      exact_mod_cast (by omega : 0 < a)
    have hden2_pos :
        (0 : ℝ) <
          ((a : ℝ) * ((matProd ds).a : ℝ) + ((matProd ds).c : ℝ)) +
            ((a : ℝ) * ((matProd ds).b : ℝ) + ((matProd ds).d : ℝ)) * t := by nlinarith
    simp only [cfEval, matProd, Mat2.mul, Mat2.step, one_mul, zero_mul, add_zero, ih']
    push_cast
    field_simp [ne_of_gt hden_pos, ne_of_gt hden2_pos]
    ring

private def scaleCF : List ℕ → List ℕ
  | [] => []
  | [a] => [2 * a]
  | a :: b :: rest => (2 * a) :: (b / 2) :: scaleCF rest

private lemma scaleCF_length (ds : List ℕ) : (scaleCF ds).length = ds.length := by
  induction ds using scaleCF.induct with
  | case1 => rfl
  | case2 a => rfl
  | case3 a b rest ih => simp [scaleCF, ih]

private lemma scaleCF_getElem (ds : List ℕ) :
    ∀ i (hi : i < ds.length),
      (scaleCF ds)[i]'(by rw [scaleCF_length]; exact hi) =
        if i % 2 = 0 then 2 * ds[i] else ds[i] / 2 := by
  induction ds using scaleCF.induct with
  | case1 => intro i hi; simp at hi
  | case2 a =>
    intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; simp [scaleCF]
  | case3 a b rest ih =>
    intro i hi
    cases i with
    | zero => simp [scaleCF]
    | succ j =>
      cases j with
      | zero => simp [scaleCF]
      | succ k =>
        have hk : k < rest.length := by simp at hi; omega
        have hmod : (k + 2) % 2 = k % 2 := by omega
        simpa [scaleCF, hmod] using ih k hk

private lemma cfEval_scaleCF (ds : List ℕ) (t : ℝ)
    (heven_len : Even ds.length)
    (heven_odd : ∀ i (hi : i < ds.length), i % 2 = 1 → Even ds[i])
    (ht0 : 0 < t) :
    cfEval (scaleCF ds) (t / 2) = cfEval ds t / 2 := by
  induction ds using scaleCF.induct with
  | case1 => simp [scaleCF, cfEval]
  | case2 a =>
    simp at heven_len
  | case3 a b rest ih =>
    have heven_rest : Even rest.length := by
      simp only [List.length_cons] at heven_len
      rcases heven_len with ⟨m, hm⟩
      exact ⟨m - 1, by omega⟩
    have heven_odd_rest : ∀ i (hi : i < rest.length), i % 2 = 1 → Even rest[i] := by
      intro i hi hmod
      have := heven_odd (i + 2) (by simp; omega) (by omega)
      simpa using this
    have hb_even : Even b := by
      have := heven_odd 1 (by simp) (by omega)
      simpa using this
    rcases hb_even with ⟨b', hb'⟩
    have hb_div : ((b / 2 : ℕ) : ℝ) = (b : ℝ) / 2 := by
      have : b / 2 = b' := by omega
      rw [this, hb']
      push_cast
      ring
    have hrest_pos : 0 < cfEval rest t := cfEval_pos rest t ht0
    have hih := ih heven_rest heven_odd_rest
    simp only [scaleCF, cfEval, hih, hb_div]
    push_cast
    have hd1 : (b : ℝ) + cfEval rest t ≠ 0 := by positivity
    have hd2 : (b : ℝ) / 2 + cfEval rest t / 2 ≠ 0 := by positivity
    have hd3 : (a : ℝ) + 1 / ((b : ℝ) + cfEval rest t) ≠ 0 := by positivity
    have hd4 : 2 * (a : ℝ) + 1 / ((b : ℝ) / 2 + cfEval rest t / 2) ≠ 0 := by positivity
    field_simp [hd1, hd2, hd3, hd4]

private noncomputable def rSeq (z : ℝ) : ℕ → ℝ
  | 0 => z
  | i + 1 => (Int.fract (rSeq z i))⁻¹

private lemma rSeq_x_eq_r (i : ℕ) : rSeq x i = r i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [rSeq, r, ih]

private lemma rSeq_int_add (a : ℤ) (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (i : ℕ) :
    rSeq ((a : ℝ) + z) (i + 1) = rSeq z (i + 1) := by
  induction i with
  | zero =>
    simp only [rSeq]
    rw [Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨le_of_lt hz0, hz1⟩]
  | succ i ih =>
    change (Int.fract (rSeq ((a : ℝ) + z) (i + 1)))⁻¹ = (Int.fract (rSeq z (i + 1)))⁻¹
    rw [ih]

private lemma floor_rSeq_cfEval (ds : List ℕ) (t : ℝ)
    (hds : ∀ a ∈ ds, 1 ≤ a) (ht0 : 0 < t) (ht1 : t < 1) :
    ∀ i (hi : i < ds.length), ⌊rSeq (cfEval ds t) (i + 1)⌋ = (ds[i] : ℤ) := by
  induction ds with
  | nil => intro i hi; simp at hi
  | cons a ds ih =>
    intro i hi
    have hds' : ∀ b ∈ ds, 1 ≤ b := fun b hb => hds b (by simp [hb])
    rcases cfEval_bounds ds t hds' ht0 ht1 with ⟨hy0, hy1⟩
    rcases cfEval_bounds (a :: ds) t hds ht0 ht1 with ⟨hv0, hv1⟩
    have hfv : Int.fract (cfEval (a :: ds) t) = cfEval (a :: ds) t :=
      Int.fract_eq_self.mpr ⟨le_of_lt hv0, hv1⟩
    have hinv : (Int.fract (cfEval (a :: ds) t))⁻¹ = ((a : ℤ) : ℝ) + cfEval ds t := by
      rw [hfv]
      simp only [cfEval, one_div, inv_inv, Int.cast_natCast]
    cases i with
    | zero =>
      simp only [rSeq, hinv, List.getElem_cons_zero]
      exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    | succ j =>
      have hstep : ∀ m : ℕ, rSeq (cfEval (a :: ds) t) (m + 1) =
          rSeq (((a : ℤ) : ℝ) + cfEval ds t) m := by
        intro m
        induction m with
        | zero => simp [rSeq, hinv]
        | succ m ihm =>
          change (Int.fract (rSeq (cfEval (a :: ds) t) (m + 1)))⁻¹ =
            (Int.fract (rSeq (((a : ℤ) : ℝ) + cfEval ds t) m))⁻¹
          rw [ihm]
      rw [hstep (j + 1), rSeq_int_add (a : ℤ) (cfEval ds t) hy0 hy1 j]
      exact ih hds' j (by simpa using hi)

-- Section 4: Analytic bounds on y = 2 * x

private noncomputable def y : ℝ := ∑' i : ℕ, (1 : ℝ) / (2 : ℝ) ^ (2 ^ i)

private lemma summable_y : Summable fun i : ℕ => (1 : ℝ) / (2 : ℝ) ^ (2 ^ i) := by
  have hgeom : Summable fun i : ℕ => ((1 / 2 : ℝ)) ^ i :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) hgeom
  rw [one_div, one_div, inv_pow]
  have hi : i ≤ 2 ^ i := Nat.le_of_lt Nat.lt_two_pow_self
  have hpow : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ (2 ^ i) := pow_le_pow_right₀ (by norm_num) hi
  exact inv_anti₀ (by positivity) hpow

private lemma x_eq_y_div_two : x = y / 2 := by
  have hx : x = ∑' i : ℕ, (1 / 2 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (2 ^ i)) := by
    unfold x
    congr 1
    ext i
    rw [pow_succ, one_div, one_div, inv_pow]
    ring
  rw [hx, tsum_mul_left]
  unfold y
  ring

private lemma pow_two_add_two_mul_le (j r : ℕ) (hj : 1 ≤ j) : 2 ^ j + 2 * r ≤ 2 ^ (r + j) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h2j : 2 ≤ 2 ^ j := by
      have : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj
      simpa using this
    rw [show r + 1 + j = (r + j) + 1 by omega, pow_succ']
    omega

private lemma y_tail_bounds (j : ℕ) (hj : 1 ≤ j) :
    let eps := y - ∑ r ∈ Finset.range j, (1 : ℝ) / (2 : ℝ) ^ (2 ^ r)
    0 < eps ∧ eps < 2 / (2 : ℝ) ^ (2 ^ j) := by
  intro eps
  have hsplit := summable_y.sum_add_tsum_nat_add j
  have heps : eps = ∑' r : ℕ, (1 : ℝ) / (2 : ℝ) ^ (2 ^ (r + j)) := by
    dsimp only [eps, y]
    linarith [hsplit]
  have hsum_shift : Summable fun r : ℕ => (1 : ℝ) / (2 : ℝ) ^ (2 ^ (r + j)) :=
    (summable_nat_add_iff j).mpr summable_y
  have hpos : 0 < eps := by
    rw [heps]
    have h0 : (0 : ℝ) < (1 : ℝ) / (2 : ℝ) ^ (2 ^ (0 + j)) := by positivity
    have hle := hsum_shift.le_tsum 0 (fun r _ => by positivity)
    linarith
  have hlt : eps < 2 / (2 : ℝ) ^ (2 ^ j) := by
    rw [heps]
    have hgeom : Summable fun r : ℕ => ((1 / 4 : ℝ)) ^ r :=
      summable_geometric_of_lt_one (by positivity) (by norm_num)
    have hdom : Summable fun r : ℕ => ((1 : ℝ) / (2 : ℝ) ^ (2 ^ j)) * ((1 / 4 : ℝ)) ^ r :=
      hgeom.mul_left _
    have hle :
        (∑' r : ℕ, (1 : ℝ) / (2 : ℝ) ^ (2 ^ (r + j))) ≤
          ∑' r : ℕ, ((1 : ℝ) / (2 : ℝ) ^ (2 ^ j)) * ((1 / 4 : ℝ)) ^ r := by
      refine hsum_shift.tsum_le_tsum (fun r => ?_) hdom
      have hexp : (2 : ℝ) ^ (2 ^ j + 2 * r) ≤ (2 : ℝ) ^ (2 ^ (r + j)) :=
        pow_le_pow_right₀ (by norm_num) (pow_two_add_two_mul_le j r hj)
      have hinv : (1 : ℝ) / (2 : ℝ) ^ (2 ^ (r + j)) ≤ (1 : ℝ) / (2 : ℝ) ^ (2 ^ j + 2 * r) := by
        rw [one_div, one_div]
        exact inv_anti₀ (by positivity) hexp
      refine le_trans hinv (le_of_eq ?_)
      rw [pow_add, pow_mul, one_div, mul_inv, ← one_div, ← inv_pow]
      norm_num
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)] at hle
    have hq_pos : (0 : ℝ) < 1 / (2 : ℝ) ^ (2 ^ j) := by positivity
    have h43 : (1 - (1 / 4 : ℝ))⁻¹ < 2 := by norm_num
    have hmul : (1 / (2 : ℝ) ^ (2 ^ j)) * (1 - (1 / 4 : ℝ))⁻¹ < (1 / (2 : ℝ) ^ (2 ^ j)) * 2 :=
      mul_lt_mul_of_pos_left h43 hq_pos
    linarith [hle, hmul, show (1 / (2 : ℝ) ^ (2 ^ j)) * 2 = 2 / (2 : ℝ) ^ (2 ^ j) by ring]
  exact ⟨hpos, hlt⟩

-- Section 5: Computing c n for all n >= 1

private lemma c_eq_scaleCF_uList (k i : ℕ) (hi : i < 2 ^ (k + 2)) :
    c (i + 1) =
      ((scaleCF ((uList k).dropLast))[i]'(by
        rw [scaleCF_length, List.length_dropLast]
        simp [uList, foldList_length]; exact hi) : ℤ) := by
  set v := (uList k).dropLast
  have hv_eq : v = 1 :: (foldList k).dropLast := by
    have hne : foldList k ≠ [] := by
      intro h
      have hlen := foldList_length k
      rw [h, List.length_nil] at hlen
      have hpos : 0 < 2 ^ (k + 2) := pow_pos (by omega) _
      omega
    simp [v, uList, List.dropLast_cons_of_ne_nil hne]
  have hv_len : v.length = 2 ^ (k + 2) := by
    rw [hv_eq, List.length_cons, List.length_dropLast, foldList_length]
    have : 1 ≤ 2 ^ (k + 2) := Nat.one_le_pow _ _ (by omega)
    omega
  have hv_append : v ++ [4, 1] = uList k ++ [1] := by
    rw [hv_eq]
    simp only [uList, List.cons_append]
    congr 1
    have := foldList_dropLast_append_four k
    simpa [List.append_assoc] using congrArg (· ++ [1]) this
  set M := matProd v
  have hM_full : matProd (uList k ++ [1]) = Mat2.mul (Mat2.mul M (Mat2.step 4)) (Mat2.step 1) := by
    rw [← hv_append, matProd_append]
    simp [M, matProd, Mat2.mul_one, Mat2.mul_assoc]
  have hdet_v : M.det = 1 := by
    dsimp only [M]
    rw [det_matProd, hv_len]
    have heven : Even (2 ^ (k + 2)) := by
      rw [show k + 2 = (k + 1) + 1 by omega, pow_succ']
      exact even_two_mul _
    exact heven.neg_one_pow
  rcases matProd_uList k with ⟨hq_eq, hsum_eq⟩
  set q : ℝ := ((matProd (uList k ++ [1])).a : ℝ)
  set p : ℝ := ((matProd (uList k ++ [1])).c : ℝ)
  have hq_val : q = (2 : ℝ) ^ (2 ^ (k + 3)) := by dsimp only [q]; exact_mod_cast hq_eq
  have hq_pos : 0 < q := by rw [hq_val]; positivity
  have hq_def : q = 5 * (M.a : ℝ) + (M.b : ℝ) := by
    have : (matProd (uList k ++ [1])).a = 5 * M.a + M.b := by
      simp only [hM_full, Mat2.mul, Mat2.step]
      ring
    dsimp only [q]; exact_mod_cast this
  have hp_def : p = 5 * (M.c : ℝ) + (M.d : ℝ) := by
    have : (matProd (uList k ++ [1])).c = 5 * M.c + M.d := by
      simp only [hM_full, Mat2.mul, Mat2.step]
      ring
    dsimp only [p]; exact_mod_cast this
  have hdet_r : (M.a : ℝ) * (M.d : ℝ) - (M.b : ℝ) * (M.c : ℝ) = 1 := by
    exact_mod_cast hdet_v
  have hv_get : ∀ j (hj : j < v.length),
      v[j] = if j = 0 then 1 else d (j - 1) := by
    intro j hj
    cases j with
    | zero => simp [hv_eq]
    | succ j' =>
      have hj' : j' < (foldList k).dropLast.length := by
        rw [hv_eq] at hj; simpa using hj
      have h1 : v[j' + 1] = (1 :: (foldList k).dropLast)[j' + 1]'(by simpa using hj') := by
        simp [hv_eq]
      rw [h1, List.getElem_cons_succ, List.getElem_dropLast]
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      exact foldList_getElem k j' (by rw [List.length_dropLast] at hj'; omega)
  have hv_ge1 : ∀ a ∈ v, 1 ≤ a := by
    intro a ha
    rcases List.mem_iff_getElem.mp ha with ⟨j, hj, rfl⟩
    rw [hv_get j hj]
    split_ifs
    · omega
    · have := (d_ge_two_and_even (j - 1)).1; omega
  have hMa_pos : (0 : ℝ) < (M.a : ℝ) := by exact_mod_cast matProd_pos_a v hv_ge1
  have hMb_nonneg : (0 : ℝ) ≤ (M.b : ℝ) := by exact_mod_cast (matProd_nonneg v).2.1
  set eps := y - p / q
  have heps_bounds : 0 < eps ∧ eps < 2 / q ^ 2 := by
    have htb := y_tail_bounds (k + 4) (by omega)
    have hq2 : q ^ 2 = (2 : ℝ) ^ (2 ^ (k + 4)) := by
      rw [hq_val, ← pow_mul, ← pow_succ]
    have heq : eps = y - ∑ r ∈ Finset.range (k + 4), (1 : ℝ) / (2 : ℝ) ^ (2 ^ r) := by
      dsimp only [eps]
      rw [hsum_eq]
    rw [heq, hq2]
    exact htb
  rcases heps_bounds with ⟨heps_pos, heps_lt⟩
  set N : ℝ := (M.a : ℝ) * y - (M.c : ℝ)
  set D : ℝ := (M.d : ℝ) - (M.b : ℝ) * y
  have hN_eq : N = 1 / q + (M.a : ℝ) * eps := by
    have h1 : (M.a : ℝ) * p - (M.c : ℝ) * q = 1 := by
      rw [hq_def, hp_def]; linear_combination hdet_r
    have h2 : y = p / q + eps := by dsimp only [eps]; ring
    dsimp only [N]
    rw [h2]
    field_simp [ne_of_gt hq_pos]
    linear_combination h1
  have hD_eq : D = 5 / q - (M.b : ℝ) * eps := by
    have h1 : (M.d : ℝ) * q - (M.b : ℝ) * p = 5 := by
      rw [hq_def, hp_def]; linear_combination 5 * hdet_r
    have h2 : y = p / q + eps := by dsimp only [eps]; ring
    dsimp only [D]
    rw [h2]
    field_simp [ne_of_gt hq_pos]
    linear_combination h1
  have hN_pos : 0 < N := by
    rw [hN_eq]; positivity
  have hN_lt_D : N < D := by
    rw [hN_eq, hD_eq]
    have hsum_ab : ((M.a : ℝ) + (M.b : ℝ)) * eps < 2 / q := by
      have hab_le : (M.a : ℝ) + (M.b : ℝ) ≤ q := by linarith
      have hmul : ((M.a : ℝ) + (M.b : ℝ)) * eps < ((M.a : ℝ) + (M.b : ℝ)) * (2 / q ^ 2) :=
        mul_lt_mul_of_pos_left heps_lt (by linarith)
      have hmul2 : ((M.a : ℝ) + (M.b : ℝ)) * (2 / q ^ 2) ≤ q * (2 / q ^ 2) :=
        mul_le_mul_of_nonneg_right hab_le (by positivity)
      have hq_simp : q * (2 / q ^ 2) = 2 / q := by field_simp [ne_of_gt hq_pos]
      linarith
    have h4 : 2 / q < 4 / q := by
      rw [div_lt_div_iff₀ hq_pos hq_pos]; linarith
    have hdiff : (5 : ℝ) / q - 1 / q = 4 / q := by ring
    linarith
  have hD_pos : 0 < D := lt_trans hN_pos hN_lt_D
  set t : ℝ := N / D
  have ht0 : 0 < t := div_pos hN_pos hD_pos
  have ht1 : t < 1 := (div_lt_one hD_pos).mpr hN_lt_D
  have hy_cf : cfEval v t = y := by
    rw [cfEval_eq_matProd v t hv_ge1 ht0]
    change (((M.c : ℝ) + (M.d : ℝ) * t) / ((M.a : ℝ) + (M.b : ℝ) * t)) = y
    have hden_pos : (0 : ℝ) < (M.a : ℝ) + (M.b : ℝ) * t := by nlinarith
    rw [div_eq_iff (ne_of_gt hden_pos)]
    have htD : t * D = N := div_mul_cancel₀ N (ne_of_gt hD_pos)
    apply mul_right_cancel₀ (ne_of_gt hD_pos)
    calc
      ((M.c : ℝ) + (M.d : ℝ) * t) * D = (M.c : ℝ) * D + (M.d : ℝ) * (t * D) := by ring
      _ = (M.c : ℝ) * D + (M.d : ℝ) * N := by rw [htD]
      _ = y * ((M.a : ℝ) * D + (M.b : ℝ) * N) := by dsimp only [N, D]; ring
      _ = y * ((M.a : ℝ) * D + (M.b : ℝ) * (t * D)) := by rw [htD]
      _ = y * ((M.a : ℝ) + (M.b : ℝ) * t) * D := by ring
  have hv_even_len : Even v.length := by
    rw [hv_len, show k + 2 = (k + 1) + 1 by omega, pow_succ']
    exact even_two_mul _
  have hv_even_odd : ∀ j (hj : j < v.length), j % 2 = 1 → Even v[j] := by
    intro j hj hmod
    rw [hv_get j hj]
    have hne : j ≠ 0 := by omega
    simp only [hne, ite_false]
    exact (d_ge_two_and_even (j - 1)).2
  have hx_cf : cfEval (scaleCF v) (t / 2) = x := by
    rw [cfEval_scaleCF v t hv_even_len hv_even_odd ht0, hy_cf, x_eq_y_div_two]
  have hscale_ge1 : ∀ a ∈ scaleCF v, 1 ≤ a := by
    intro a ha
    rcases List.mem_iff_getElem.mp ha with ⟨j, hj, rfl⟩
    have hj' : j < v.length := by rwa [scaleCF_length] at hj
    rw [scaleCF_getElem v j hj', hv_get j hj']
    split_ifs with hmod h0 h0
    · omega
    · have := (d_ge_two_and_even (j - 1)).1; omega
    · omega
    · have := (d_ge_two_and_even (j - 1)).1; omega
  have hfloor := floor_rSeq_cfEval (scaleCF v) (t / 2) hscale_ge1 (by linarith) (by linarith) i
    (by rw [scaleCF_length, hv_len]; exact hi)
  rw [hx_cf, rSeq_x_eq_r] at hfloor
  exact hfloor

private lemma c_one : c 1 = 2 := by
  have h := c_eq_scaleCF_uList 0 0 (by norm_num)
  rw [scaleCF_getElem _ 0 (by simp [uList, foldList])] at h
  simpa [uList, foldList] using h

private lemma c_ge_two (n : ℕ) (hn : 2 ≤ n) :
    c n = if (n - 1) % 2 = 0 then (2 * d (n - 2) : ℤ) else ((d (n - 2) / 2 : ℕ) : ℤ) := by
  have hlt : n - 1 < 2 ^ (n + 2) := by
    have : n < 2 ^ n := Nat.lt_two_pow_self
    have : 2 ^ n ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h := c_eq_scaleCF_uList n (n - 1) hlt
  have hn1 : n - 1 + 1 = n := by omega
  rw [hn1] at h
  have hv_len : n - 1 < (uList n).dropLast.length := by
    rw [List.length_dropLast]; simp [uList, foldList_length]; exact hlt
  rw [h, scaleCF_getElem _ (n - 1) hv_len]
  have hv_eq : (uList n).dropLast = 1 :: (foldList n).dropLast := by
    have hne : foldList n ≠ [] := by
      intro h0
      have hlen := foldList_length n
      rw [h0, List.length_nil] at hlen
      have hpos : 0 < 2 ^ (n + 2) := pow_pos (by omega) _
      omega
    simp [uList, List.dropLast_cons_of_ne_nil hne]
  have hget : ((uList n).dropLast)[n - 1]'hv_len = d (n - 2) := by
    have hidx : n - 1 = (n - 2) + 1 := by omega
    have hj' : n - 2 < (foldList n).dropLast.length := by
      rw [List.length_dropLast, foldList_length]; omega
    have h1 : ((uList n).dropLast)[n - 1]'hv_len =
        (1 :: (foldList n).dropLast)[(n - 2) + 1]'(by simpa using hj') := by
      simp [hv_eq, hidx]
    rw [h1, List.getElem_cons_succ, List.getElem_dropLast]
    exact foldList_getElem n (n - 2) (by rw [foldList_length]; omega)
  rw [hget]
  split_ifs <;> push_cast <;> rfl

private lemma c_odd (n : ℕ) (hn : 2 ≤ n) (hodd : n % 2 = 1) :
    c n = 2 * (d (n - 2) : ℤ) := by
  rw [c_ge_two n hn]
  have : (n - 1) % 2 = 0 := by omega
  simp [this]

private lemma c_even (n : ℕ) (hn : 2 ≤ n) (heven : n % 2 = 0) :
    c n = ((d (n - 2) / 2 : ℕ) : ℤ) := by
  rw [c_ge_two n hn]
  have : (n - 1) % 2 ≠ 0 := by omega
  simp [this]

end OMA.S_oeis_a235063_proof

theorem OMA.solution : type_of% @OMA.S_oeis_a235063.main := by
  open OMA.S_oeis_a235063_proof in
  refine ⟨c_one, ?_, ?_, ?_⟩
  · rw [c_even 2 (by omega) (by omega)]; simp [d_zero]
  · rw [c_odd 3 (by omega) (by omega), d_mod8_1 (by omega)]; norm_num
  · intro n
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- c (8 * (n + 1)) = 1
      rw [c_even (8 * (n + 1)) (by omega) (by omega), d_mod8_6 (by omega)]
      norm_num
    · -- c (8 * n + 4) = 2
      rw [c_even (8 * n + 4) (by omega) (by omega), d_mod8_2 (by omega)]
      norm_num
    · -- c (16 * n + 14) = 2
      rw [c_even (16 * n + 14) (by omega) (by omega),
          show 16 * n + 14 - 2 = 16 * n + 12 by omega, d_mod8_4 (by omega)]
      have h : (16 * n + 12) / 8 % 2 = 1 := by omega
      simp [h]
    · -- c (32 * n + 26) = 2
      rw [c_even (32 * n + 26) (by omega) (by omega), d_mod8_0 (by omega)]
      have hdiv : (32 * n + 26 - 2) / 2 = 16 * n + 12 := by omega
      rw [hdiv, d_mod8_4 (by omega)]
      have h : (16 * n + 12) / 8 % 2 = 1 := by omega
      simp [h]
    · -- c (16 * n + 6) = 3
      rw [c_even (16 * n + 6) (by omega) (by omega),
          show 16 * n + 6 - 2 = 16 * n + 4 by omega, d_mod8_4 (by omega)]
      have h : (16 * n + 4) / 8 % 2 = 0 := by omega
      simp [h]
    · -- c (32 * n + 10) = 3
      rw [c_even (32 * n + 10) (by omega) (by omega), d_mod8_0 (by omega)]
      have hdiv : (32 * n + 10 - 2) / 2 = 16 * n + 4 := by omega
      rw [hdiv, d_mod8_4 (by omega)]
      have h : (16 * n + 4) / 8 % 2 = 0 := by omega
      simp [h]
    · -- c (8 * n + 3) = 4
      rw [c_odd (8 * n + 3) (by omega) (by omega), d_mod8_1 (by omega)]
      norm_num
    · -- c (8 * n + 7) = 8
      rw [c_odd (8 * n + 7) (by omega) (by omega), d_mod8_5 (by omega)]
      norm_num
    · -- c (16 * n + 5) = 8
      rw [c_odd (16 * n + 5) (by omega) (by omega),
          show 16 * n + 5 - 2 = 16 * n + 3 by omega, d_mod8_3 (by omega)]
      have h : (16 * n + 3) / 8 % 2 = 0 := by omega
      simp [h]
    · -- c (32 * n + 9) = 8
      rw [c_odd (32 * n + 9) (by omega) (by omega), d_mod8_7 (by omega)]
      have hdiv : (32 * n + 9 - 2) / 2 = 16 * n + 3 := by omega
      rw [hdiv, d_mod8_3 (by omega)]
      have h : (16 * n + 3) / 8 % 2 = 0 := by omega
      simp [h]
    · -- c (16 * n + 13) = 12
      rw [c_odd (16 * n + 13) (by omega) (by omega),
          show 16 * n + 13 - 2 = 16 * n + 11 by omega, d_mod8_3 (by omega)]
      have h : (16 * n + 11) / 8 % 2 = 1 := by omega
      simp [h]
    · -- c (32 * n + 25) = 12
      rw [c_odd (32 * n + 25) (by omega) (by omega), d_mod8_7 (by omega)]
      have hdiv : (32 * n + 25 - 2) / 2 = 16 * n + 11 := by omega
      rw [hdiv, d_mod8_3 (by omega)]
      have h : (16 * n + 11) / 8 % 2 = 1 := by omega
      simp [h]
    · -- c (8 * n + 1) = c (4 * n + 1)
      cases n with
      | zero => rfl
      | succ m =>
        rw [c_odd (8 * (m + 1) + 1) (by omega) (by omega),
            c_odd (4 * (m + 1) + 1) (by omega) (by omega),
            d_mod8_7 (by omega)]
        have hdiv : (8 * (m + 1) + 1 - 2) / 2 = 4 * (m + 1) + 1 - 2 := by omega
        rw [hdiv]
    · -- c (8 * n + 2) = c (4 * n + 2)
      cases n with
      | zero => rfl
      | succ m =>
        rw [c_even (8 * (m + 1) + 2) (by omega) (by omega),
            c_even (4 * (m + 1) + 2) (by omega) (by omega),
            d_mod8_0 (by omega)]
        have hdiv : (8 * (m + 1) + 2 - 2) / 2 = 4 * (m + 1) + 2 - 2 := by omega
        rw [hdiv]
