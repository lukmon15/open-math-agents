import OMAStatements.S_mo_177286

namespace OMA.P_mo_177286

open OMA.S_mo_177286

private def X0 : Matrix (Fin 5) (Fin 4) ℝ :=
  Matrix.of fun i j => if i.1 = j.1 then 1 else 0

private def Y0 : Matrix (Fin 4) (Fin 5) ℝ :=
  Matrix.of fun i j =>
    if j.1 = i.1 then 1 else if j.1 = (i.1 + 1) % 4 then -1 else 0

private def M0 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    if j.1 = i.1 then 1 else if j.1 = (i.1 + 1) % 4 then -1 else 0

private def W8 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![3, 1, -1, -3; -3, 3, 1, -1; -1, -3, 3, 1; 1, -1, -3, 3]

private def M3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, -1, 0; 0, 1, -1; 0, 0, 1]

private def M3Inv : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 1, 1; 0, 1, 1; 0, 0, 1]

private lemma entryL1Norm_X0 : entryL1Norm X0 = 4 := by
  unfold entryL1Norm X0
  simp [Fin.sum_univ_five, Fin.sum_univ_four]
  norm_num

private lemma entryL1Norm_Y0 : entryL1Norm Y0 = 8 := by
  unfold entryL1Norm Y0
  simp [Fin.sum_univ_four, Fin.sum_univ_five]
  norm_num

private lemma rank_Y0_lt_four : Y0.rank < 4 := by
  unfold Matrix.rank
  have hne : LinearMap.range Y0.mulVecLin ≠ (⊤ : Submodule ℝ (Fin 4 → ℝ)) := by
    intro htop
    have hmem : (fun i : Fin 4 => if i = 0 then (1 : ℝ) else 0) ∈ LinearMap.range Y0.mulVecLin := by
      rw [htop]
      trivial
    rcases hmem with ⟨v, hv⟩
    have hsum1 : ∑ i : Fin 4, (Y0.mulVecLin v) i = 0 := by
      simp [Matrix.mulVec, dotProduct, Y0, Fin.sum_univ_four, Fin.sum_univ_five]
      ring
    have hsum2 : ∑ i : Fin 4, (if i = (0 : Fin 4) then (1 : ℝ) else 0) = 1 := by
      simp
    rw [hv] at hsum1
    linarith
  have hfin := Submodule.finrank_lt hne
  simpa [Module.finrank_fin_fun] using hfin

private lemma X0_mul_Y0_topLeft (i j : Fin 4) :
    (X0 * Y0) i.castSucc j.castSucc = M0 i j := by
  simp only [Matrix.mul_apply, X0, Y0, M0, Matrix.of_apply, Fin.val_castSucc]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four]

private lemma M3_mul_M3Inv : M3 * M3Inv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, M3, M3Inv, Fin.sum_univ_three]

private lemma M3Inv_mul_M3 : M3Inv * M3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, M3, M3Inv, Fin.sum_univ_three]

private lemma M0_topLeft (i j : Fin 3) :
    M0 i.castSucc j.castSucc = M3 i j := by
  fin_cases i <;> fin_cases j <;> simp [M0, M3]

private lemma sum_M0_col (j : Fin 4) : ∑ i : Fin 4, M0 i j = 0 := by
  fin_cases j <;> simp [M0, Fin.sum_univ_four]

private lemma sum_M0_row (i : Fin 4) : ∑ j : Fin 4, M0 i j = 0 := by
  fin_cases i <;> simp [M0, Fin.sum_univ_four]

private lemma M0_mul_W8 (i j : Fin 4) :
    (M0 * W8) i j = (if i = j then 8 else 0) - 2 := by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, M0, W8, Fin.sum_univ_four] <;> norm_num

private lemma abs_le_half_l1_of_sum_zero {v : Fin 4 → ℝ} (hv : ∑ i : Fin 4, v i = 0) (k : Fin 4) :
    2 * |v k| ≤ ∑ i : Fin 4, |v i| := by
  rw [Fin.sum_univ_four] at hv ⊢
  have habs0 : -|v 0| ≤ v 0 ∧ v 0 ≤ |v 0| := ⟨neg_abs_le _, le_abs_self _⟩
  have habs1 : -|v 1| ≤ v 1 ∧ v 1 ≤ |v 1| := ⟨neg_abs_le _, le_abs_self _⟩
  have habs2 : -|v 2| ≤ v 2 ∧ v 2 ≤ |v 2| := ⟨neg_abs_le _, le_abs_self _⟩
  have habs3 : -|v 3| ≤ v 3 ∧ v 3 ≤ |v 3| := ⟨neg_abs_le _, le_abs_self _⟩
  fin_cases k <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · have : |v 0| ≤ |v 1| + |v 2| + |v 3| := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · have : |v 1| ≤ |v 0| + |v 2| + |v 3| := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · have : |v 2| ≤ |v 0| + |v 1| + |v 3| := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · have : |v 3| ≤ |v 0| + |v 1| + |v 2| := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith

private lemma bilinear_W8_bound {u v : Fin 4 → ℝ}
    (hu : ∑ i : Fin 4, u i = 0) (hv : ∑ i : Fin 4, v i = 0) :
    |∑ i : Fin 4, ∑ j : Fin 4, v i * W8 i j * u j| ≤
      2 * (∑ i : Fin 4, |v i|) * (∑ j : Fin 4, |u j|) := by
  let z : Fin 4 → ℝ := fun j => ∑ i : Fin 4, W8 i j * v i
  have hv4 : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using hv
  have hS : ∑ i : Fin 4, |v i| = |v 0| + |v 1| + |v 2| + |v 3| := Fin.sum_univ_four _
  have hhalf : ∀ k : Fin 4, 2 * |v k| ≤ |v 0| + |v 1| + |v 2| + |v 3| := by
    intro k
    simpa [hS] using abs_le_half_l1_of_sum_zero hv k
  have hdiff : ∀ a b : Fin 4, |z a - z b| ≤ 4 * (∑ i : Fin 4, |v i|) := by
    intro a b
    rw [hS]
    have h0 : z 0 = 3 * v 0 - 3 * v 1 - v 2 + v 3 := by
      simp [z, W8, Fin.sum_univ_four]; ring
    have h1 : z 1 = v 0 + 3 * v 1 - 3 * v 2 - v 3 := by
      simp [z, W8, Fin.sum_univ_four]; ring
    have h2 : z 2 = -v 0 + v 1 + 3 * v 2 - 3 * v 3 := by
      simp [z, W8, Fin.sum_univ_four]; ring
    have h3 : z 3 = -3 * v 0 - v 1 + v 2 + 3 * v 3 := by
      simp [z, W8, Fin.sum_univ_four]; ring
    have hv0 := hhalf 0
    have hv1 := hhalf 1
    have hv2 := hhalf 2
    have hv3 := hhalf 3
    have habs0 : -|v 0| ≤ v 0 ∧ v 0 ≤ |v 0| := ⟨neg_abs_le _, le_abs_self _⟩
    have habs1 : -|v 1| ≤ v 1 ∧ v 1 ≤ |v 1| := ⟨neg_abs_le _, le_abs_self _⟩
    have habs2 : -|v 2| ≤ v 2 ∧ v 2 ≤ |v 2| := ⟨neg_abs_le _, le_abs_self _⟩
    have habs3 : -|v 3| ≤ v 3 ∧ v 3 ≤ |v 3| := ⟨neg_abs_le _, le_abs_self _⟩
    fin_cases a <;> fin_cases b <;>
      dsimp only <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      rw [abs_le] <;> constructor <;> linarith
  have hne : (Finset.univ.image z).Nonempty :=
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 4)).Nonempty).image z
  let Mz : ℝ := (Finset.univ.image z).max' hne
  let mz : ℝ := (Finset.univ.image z).min' hne
  let c : ℝ := (Mz + mz) / 2
  have hMz_mem : Mz ∈ Finset.univ.image z := Finset.max'_mem _ hne
  have hmz_mem : mz ∈ Finset.univ.image z := Finset.min'_mem _ hne
  rcases Finset.mem_image.mp hMz_mem with ⟨aMax, _, haMax⟩
  rcases Finset.mem_image.mp hmz_mem with ⟨aMin, _, haMin⟩
  have hrange : Mz - mz ≤ 4 * (∑ i : Fin 4, |v i|) := by
    have h1 := hdiff aMax aMin
    rw [haMax, haMin] at h1
    exact le_trans (le_abs_self _) h1
  have hz_bound : ∀ j : Fin 4, |z j - c| ≤ 2 * (∑ i : Fin 4, |v i|) := by
    intro j
    have hle : z j ≤ Mz := Finset.le_max' _ _ (Finset.mem_image_of_mem z (Finset.mem_univ j))
    have hge : mz ≤ z j := Finset.min'_le _ _ (Finset.mem_image_of_mem z (Finset.mem_univ j))
    rw [abs_le]
    constructor <;> dsimp only [c] <;> linarith
  have hsum_eq : ∑ i : Fin 4, ∑ j : Fin 4, v i * W8 i j * u j =
      ∑ j : Fin 4, (z j - c) * u j := by
    calc
      ∑ i : Fin 4, ∑ j : Fin 4, v i * W8 i j * u j
          = ∑ j : Fin 4, ∑ i : Fin 4, v i * W8 i j * u j := Finset.sum_comm
      _ = ∑ j : Fin 4, (∑ i : Fin 4, W8 i j * v i) * u j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ j : Fin 4, z j * u j := rfl
      _ = ∑ j : Fin 4, z j * u j - c * (∑ j : Fin 4, u j) := by rw [hu, mul_zero, sub_zero]
      _ = ∑ j : Fin 4, (z j - c) * u j := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum_eq]
  calc
    |∑ j : Fin 4, (z j - c) * u j|
        ≤ ∑ j : Fin 4, |(z j - c) * u j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin 4, |z j - c| * |u j| := by
          refine Finset.sum_congr rfl fun j _ => abs_mul _ _
    _ ≤ ∑ j : Fin 4, (2 * ∑ i : Fin 4, |v i|) * |u j| := by
          refine Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (hz_bound j) (abs_nonneg _)
    _ = 2 * (∑ i : Fin 4, |v i|) * (∑ j : Fin 4, |u j|) := by
          rw [← Finset.mul_sum]

private lemma pair_amgm {a1 b1 a2 b2 : ℝ}
    (ha1 : 0 ≤ a1) (hb1 : 0 ≤ b1) (ha2 : 0 ≤ a2) (hb2 : 0 ≤ b2)
    (h1 : 4 ≤ a1 * b1) (h2 : 4 ≤ a2 * b2) :
    8 ≤ a1 * b2 + a2 * b1 := by
  have hsq : 64 ≤ (a1 * b2 + a2 * b1) ^ 2 := by
    have hprod : 16 ≤ (a1 * b1) * (a2 * b2) := by nlinarith
    have hid : (a1 * b2 + a2 * b1) ^ 2 = (a1 * b2 - a2 * b1) ^ 2 + 4 * ((a1 * b1) * (a2 * b2)) := by
      ring
    nlinarith [sq_nonneg (a1 * b2 - a2 * b1)]
  have hnn : 0 ≤ a1 * b2 + a2 * b1 := by positivity
  nlinarith

lemma main_aux : type_of% @OMA.S_mo_177286.main := by
  intro hall
  obtain ⟨X', Y', hmul, hX', hY'⟩ := hall 5 5 4 (by omega) (by omega) (by omega) X0 Y0 rank_Y0_lt_four
  let U : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of fun i k => X' i.castSucc k
  let V : Matrix (Fin 3) (Fin 4) ℝ := Matrix.of fun k j => Y' k j.castSucc
  have hUV : U * V = M0 := by
    ext i j
    have h1 : (X' * Y') i.castSucc j.castSucc = (X0 * Y0) i.castSucc j.castSucc := by
      rw [hmul]
    rw [X0_mul_Y0_topLeft] at h1
    simpa [U, V, Matrix.mul_apply] using h1
  let U0 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i k => U i.castSucc k
  let V0 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun k j => V k j.castSucc
  have hU0V0 : U0 * V0 = M3 := by
    ext i j
    have h1 : (U * V) i.castSucc j.castSucc = M0 i.castSucc j.castSucc := by rw [hUV]
    rw [M0_topLeft] at h1
    simpa [U0, V0, Matrix.mul_apply] using h1
  have hU0_right : U0 * (V0 * M3Inv) = 1 := by
    rw [← Matrix.mul_assoc, hU0V0, M3_mul_M3Inv]
  have hU0_left : (V0 * M3Inv) * U0 = 1 := mul_eq_one_comm.mp hU0_right
  have hV0_left : (M3Inv * U0) * V0 = 1 := by
    rw [Matrix.mul_assoc, hU0V0, M3Inv_mul_M3]
  have hV0_right : V0 * (M3Inv * U0) = 1 := mul_eq_one_comm.mp hV0_left
  -- Every column of U sums to 0
  have hU_col_sum : ∀ k : Fin 3, ∑ i : Fin 4, U i k = 0 := by
    let sU : Fin 3 → ℝ := fun k => ∑ i : Fin 4, U i k
    have hsUV0 : Matrix.vecMul sU V0 = 0 := by
      ext j
      change ∑ k : Fin 3, (∑ i : Fin 4, U i k) * V k j.castSucc = 0
      calc
        ∑ k : Fin 3, (∑ i : Fin 4, U i k) * V k j.castSucc
            = ∑ k : Fin 3, ∑ i : Fin 4, U i k * V k j.castSucc := by
                refine Finset.sum_congr rfl fun k _ => Finset.sum_mul _ _ _
        _ = ∑ i : Fin 4, ∑ k : Fin 3, U i k * V k j.castSucc := Finset.sum_comm
        _ = ∑ i : Fin 4, (U * V) i j.castSucc := rfl
        _ = ∑ i : Fin 4, M0 i j.castSucc := by rw [hUV]
        _ = 0 := sum_M0_col j.castSucc
    have hsU : sU = 0 := by
      calc
        sU = Matrix.vecMul sU (1 : Matrix (Fin 3) (Fin 3) ℝ) := (Matrix.vecMul_one sU).symm
        _ = Matrix.vecMul sU (V0 * (M3Inv * U0)) := by rw [hV0_right]
        _ = Matrix.vecMul (Matrix.vecMul sU V0) (M3Inv * U0) := by rw [Matrix.vecMul_vecMul]
        _ = Matrix.vecMul 0 (M3Inv * U0) := by rw [hsUV0]
        _ = 0 := Matrix.zero_vecMul _
    intro k
    exact congrFun hsU k
  -- Every row of V sums to 0
  have hV_row_sum : ∀ k : Fin 3, ∑ j : Fin 4, V k j = 0 := by
    let sV : Fin 3 → ℝ := fun k => ∑ j : Fin 4, V k j
    have hU0sV : Matrix.mulVec U0 sV = 0 := by
      ext i
      change ∑ k : Fin 3, U i.castSucc k * ∑ j : Fin 4, V k j = 0
      calc
        ∑ k : Fin 3, U i.castSucc k * ∑ j : Fin 4, V k j
            = ∑ k : Fin 3, ∑ j : Fin 4, U i.castSucc k * V k j := by
                refine Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
        _ = ∑ j : Fin 4, ∑ k : Fin 3, U i.castSucc k * V k j := Finset.sum_comm
        _ = ∑ j : Fin 4, (U * V) i.castSucc j := rfl
        _ = ∑ j : Fin 4, M0 i.castSucc j := by rw [hUV]
        _ = 0 := sum_M0_row i.castSucc
    have hsV : sV = 0 := by
      calc
        sV = Matrix.mulVec (1 : Matrix (Fin 3) (Fin 3) ℝ) sV := (Matrix.one_mulVec sV).symm
        _ = Matrix.mulVec ((V0 * M3Inv) * U0) sV := by rw [hU0_left]
        _ = Matrix.mulVec (V0 * M3Inv) (Matrix.mulVec U0 sV) := by rw [← Matrix.mulVec_mulVec]
        _ = Matrix.mulVec (V0 * M3Inv) 0 := by rw [hU0sV]
        _ = 0 := Matrix.mulVec_zero _
    intro k
    exact congrFun hsV k
  -- V * W8 * U = 8 • 1
  have hVW8U : V * W8 * U = (8 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    have hUVW8U : U * (V * W8 * U) = (8 : ℝ) • U := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUV]
      ext i k
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
      calc
        ∑ j : Fin 4, (M0 * W8) i j * U j k
            = ∑ j : Fin 4, ((if i = j then (8 : ℝ) else 0) - 2) * U j k := by
                refine Finset.sum_congr rfl fun j _ => by rw [M0_mul_W8]
        _ = (∑ j : Fin 4, (if i = j then (8 : ℝ) else 0) * U j k) -
              2 * ∑ j : Fin 4, U j k := by
                simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
        _ = 8 * U i k - 2 * 0 := by
                rw [hU_col_sum k]
                simp
        _ = 8 * U i k := by ring
    have hU0_eq : U0 * (V * W8 * U) = U0 * ((8 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
      rw [Matrix.mul_smul, Matrix.mul_one]
      ext i k
      have h1 : (U * (V * W8 * U)) i.castSucc k = ((8 : ℝ) • U) i.castSucc k := by
        rw [hUVW8U]
      simpa [U0, Matrix.mul_apply] using h1
    calc
      V * W8 * U = 1 * (V * W8 * U) := (Matrix.one_mul _).symm
      _ = ((V0 * M3Inv) * U0) * (V * W8 * U) := by rw [hU0_left]
      _ = (V0 * M3Inv) * (U0 * (V * W8 * U)) := by rw [Matrix.mul_assoc]
      _ = (V0 * M3Inv) * (U0 * ((8 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) := by rw [hU0_eq]
      _ = ((V0 * M3Inv) * U0) * ((8 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
            rw [← Matrix.mul_assoc]
      _ = 1 * ((8 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by rw [hU0_left]
      _ = (8 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := Matrix.one_mul _
  -- Lower bound 4 ≤ a_k * b_k for each k : Fin 3
  let a : Fin 3 → ℝ := fun k => ∑ i : Fin 4, |U i k|
  let b : Fin 3 → ℝ := fun k => ∑ j : Fin 4, |V k j|
  have hab : ∀ k : Fin 3, 4 ≤ a k * b k := by
    intro k
    have hdiag : (V * W8 * U) k k = 8 := by
      rw [hVW8U]
      simp
    have hform : (V * W8 * U) k k = ∑ i : Fin 4, ∑ j : Fin 4, V k i * W8 i j * U j k := by
      simp only [Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_comm
    have hbd := bilinear_W8_bound (u := fun j => U j k) (v := fun i => V k i)
      (hU_col_sum k) (hV_row_sum k)
    rw [← hform, hdiag] at hbd
    have h8 : |(8 : ℝ)| = 8 := by norm_num
    rw [h8] at hbd
    have hba : b k * a k = a k * b k := mul_comm _ _
    dsimp only [a, b]
    linarith
  have ha_nn : ∀ k : Fin 3, 0 ≤ a k := fun k => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hb_nn : ∀ k : Fin 3, 0 ≤ b k := fun k => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hprod_ge : 36 ≤ (∑ k : Fin 3, a k) * (∑ k : Fin 3, b k) := by
    simp only [Fin.sum_univ_three]
    have h00 := hab 0
    have h11 := hab 1
    have h22 := hab 2
    have h01 := pair_amgm (ha_nn 0) (hb_nn 0) (ha_nn 1) (hb_nn 1) h00 h11
    have h02 := pair_amgm (ha_nn 0) (hb_nn 0) (ha_nn 2) (hb_nn 2) h00 h22
    have h12 := pair_amgm (ha_nn 1) (hb_nn 1) (ha_nn 2) (hb_nn 2) h11 h22
    nlinarith
  have hU_le : ∑ k : Fin 3, a k ≤ entryL1Norm X' := by
    calc
      ∑ k : Fin 3, a k = ∑ i : Fin 4, ∑ k : Fin 3, |U i k| := Finset.sum_comm
      _ = ∑ i : Fin 4, ∑ k : Fin 3, |X' i.castSucc k| := rfl
      _ ≤ ∑ i : Fin 5, ∑ k : Fin 3, |X' i k| := by
            conv_rhs => rw [Fin.sum_univ_castSucc]
            have hlast : 0 ≤ ∑ k : Fin 3, |X' (Fin.last 4) k| :=
              Finset.sum_nonneg fun _ _ => abs_nonneg _
            linarith
      _ = entryL1Norm X' := rfl
  have hV_le : ∑ k : Fin 3, b k ≤ entryL1Norm Y' := by
    unfold entryL1Norm
    refine Finset.sum_le_sum fun k _ => ?_
    dsimp only [b, V, Matrix.of_apply]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    have hlast : 0 ≤ |Y' k (Fin.last 4)| := abs_nonneg _
    linarith
  rw [entryL1Norm_X0] at hX'
  rw [entryL1Norm_Y0] at hY'
  have hsum_a_le : ∑ k : Fin 3, a k ≤ 4 := le_trans hU_le hX'
  have hsum_b_le : ∑ k : Fin 3, b k ≤ 8 := le_trans hV_le hY'
  have hsum_a_nn : 0 ≤ ∑ k : Fin 3, a k := Finset.sum_nonneg fun k _ => ha_nn k
  have hsum_b_nn : 0 ≤ ∑ k : Fin 3, b k := Finset.sum_nonneg fun k _ => hb_nn k
  nlinarith

end OMA.P_mo_177286

theorem OMA.solution : type_of% @OMA.S_mo_177286.main :=
  OMA.P_mo_177286.main_aux
