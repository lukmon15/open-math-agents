import OMAStatements.S_mo_182413

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_182413.main := by
  intro n
  refine ⟨(X 0 ^ 2 - X 1 ^ 2) ^ n, ?_, ?_⟩
  · have degreeSquare (i : Fin 2) : (X (R := ℤ) i ^ 2).totalDegree ≤ 2 := by
      calc
        _ ≤ 2 * (X (R := ℤ) i).totalDegree := totalDegree_pow _ _
        _ = 2 := by rw [totalDegree_X, mul_one]
    have baseDegree : (X 0 ^ 2 - X 1 ^ 2 : MvPolynomial (Fin 2) ℤ).totalDegree ≤ 2 :=
      (totalDegree_sub _ _).trans (max_le (degreeSquare 0) (degreeSquare 1))
    rw [Nat.mul_comm 2 n]
    exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left n baseDegree)
  · have rootPower : Real.sqrt ((2 : ℝ) ^ n) = Real.sqrt 2 ^ n := by
      simpa only [Finset.prod_const, Finset.card_range] using
        Real.sqrt_prod (Finset.range n) (x := fun _ => (2 : ℝ)) (fun _ _ => by norm_num)
    simp only [map_pow, map_sub, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← Real.cos_two_mul', show 2 * (Real.pi / 8) = Real.pi / 4 by ring,
      Real.cos_pi_div_four, Real.sqrt_div_self', div_pow, one_pow, rootPower]
