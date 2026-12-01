import OMAStatements.S_mo_316312

theorem OMA.solution : type_of% @OMA.S_mo_316312.main := by
  intro n α w hw hα hα'
  let t := min 1 (α / (w * (1 - α)))
  let s := (Finset.range (n + 1)).filter (fun (i : ℕ) => (i : ℝ) ≤ α * n)
  change (∑ i ∈ s, (n.choose i : ℝ) * w ^ i) ≤ (1 + w * t) ^ n / t ^ (α * n)
  have hw0 : 0 < w := lt_trans zero_lt_one hw
  have ht : 0 < t := lt_min zero_lt_one (div_pos hα (mul_pos hw0 (sub_pos.mpr hα')))
  have ht1 : t ≤ 1 := min_le_left _ _
  apply (le_div_iff₀ (Real.rpow_pos_of_pos ht _)).mpr
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ i ∈ s, (n.choose i : ℝ) * (w * t) ^ i := by
      apply Finset.sum_le_sum
      intro i hi
      have hpow := Real.rpow_le_rpow_of_exponent_ge ht ht1 (Finset.mem_filter.mp hi).2
      rw [Real.rpow_natCast] at hpow
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (w * t) ^ i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro i _ _
      positivity
    _ = _ := by
      rw [add_comm (1 : ℝ), add_pow]
      simp [mul_comm]
