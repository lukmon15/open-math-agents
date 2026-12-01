import OMAStatements.S_mo_209778

open OMA.S_mo_209778

theorem OMA.solution : type_of% @OMA.S_mo_209778.main := by
  rintro ⟨F, hF⟩
  let B : ℝ := max 0 (F 0 1 1) + 1
  have hBpos : 0 < B := by linarith [le_max_left (0 : ℝ) (F 0 1 1)]
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![0, (B : ℂ) ^ 2; 0, 0]
  let u : Fin 2 → ℂ := ![0, 1]
  let v : Fin 2 → ℂ := ![1, 0]
  have hu : euclNorm u = 1 := by simp [euclNorm, u, Fin.sum_univ_two]
  have hv : euclNorm v = 1 := by simp [euclNorm, v, Fin.sum_univ_two]
  have hspecA : specRad A = 0 := by
    have hset : {r : ℝ | ∃ μ : ℂ, IsEigenvalue A μ ∧ r = ‖μ‖} = {0} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨μ, ⟨x, hx0, hAx⟩, rfl⟩
        have h0 : (B : ℂ) ^ 2 * x 1 = μ * x 0 := by
          simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hAx 0
        have h1 : (0 : ℂ) = μ * x 1 := by
          simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hAx 1
        by_cases hμ : μ = 0
        · simp [hμ]
        · have hx1 : x 1 = 0 := (mul_eq_zero.mp h1.symm).resolve_left hμ
          rw [hx1, mul_zero] at h0
          have hx0' : x 0 = 0 := (mul_eq_zero.mp h0.symm).resolve_left hμ
          exact absurd (funext fun i => by fin_cases i <;> assumption) hx0
      · rintro rfl
        refine ⟨0, ⟨![1, 0], fun h => one_ne_zero (congrFun h 0), ?_⟩, by simp⟩
        ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [specRad, hset, csSup_singleton]
  have heig : IsEigenvalue (A + Matrix.vecMulVec u v) (B : ℂ) := by
    refine ⟨![(B : ℂ), 1], fun h => one_ne_zero (congrFun h 1), ?_⟩
    ext i
    fin_cases i
    · simp [A, u, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    · simp [A, u, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hbdd : BddAbove {r : ℝ | ∃ μ : ℂ, IsEigenvalue (A + Matrix.vecMulVec u v) μ ∧ r = ‖μ‖} := by
    refine ⟨B, fun r hr => ?_⟩
    rcases hr with ⟨μ, ⟨x, hx0, hMx⟩, rfl⟩
    have h0 : (B : ℂ) ^ 2 * x 1 = μ * x 0 := by
      simpa [A, u, v, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Fin.sum_univ_two] using
        congrFun hMx 0
    have h1 : x 0 = μ * x 1 := by
      simpa [A, u, v, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Fin.sum_univ_two] using
        congrFun hMx 1
    have hx1 : x 1 ≠ 0 := fun hx1 => by
      rw [hx1, mul_zero] at h1; exact hx0 (funext fun i => by fin_cases i <;> assumption)
    rw [h1] at h0
    have hnsq : ‖μ‖ ^ 2 = B ^ 2 := by
      have h := congrArg norm
        (mul_right_cancel₀ hx1 (show μ ^ 2 * x 1 = (B : ℂ) ^ 2 * x 1 by rw [h0]; ring))
      rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hBpos] at h; exact h
    nlinarith [norm_nonneg μ]
  have hBle : B ≤ specRad (A + Matrix.vecMulVec u v) :=
    le_csSup hbdd ⟨(B : ℂ), heig, by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hBpos]⟩
  have hle := hF 2 A u v
  rw [hspecA, hu, hv] at hle
  linarith [le_max_right (0 : ℝ) (F 0 1 1)]
