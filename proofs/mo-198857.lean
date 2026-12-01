import OMAStatements.S_mo_198857

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem pw_aux (a c : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∀ n : ℕ, |a ^ n - c ^ n| ≤ n * |a - c| := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a ^ (n+1) - c ^ (n+1) = a * (a ^ n - c ^ n) + c ^ n * (a - c) := by ring
    rw [e]
    have h1 : |a * (a ^ n - c ^ n)| ≤ |a ^ n - c ^ n| := by
      rw [abs_mul, abs_of_nonneg ha0]
      exact mul_le_of_le_one_left (abs_nonneg _) ha1
    have h2 : |c ^ n * (a - c)| ≤ |a - c| := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hc0 n)]
      exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hc0 hc1)
    calc _ ≤ |a * (a ^ n - c ^ n)| + |c ^ n * (a - c)| := abs_add_le _ _
      _ ≤ _ := by push_cast; linarith

theorem OMA.solution : type_of% @OMA.S_mo_198857.main := by
  intro b N hb p hp hsum
  intro u tv
  have h1 : ∀ i, ∑ x : Fin N → Fin b, (∏ j, p (x j)) * (if ∀ j, x j ≠ i then (1:ℝ) else 0) = (1 - p i)^N := by
    intro i
    have e : ∀ x : Fin N → Fin b, (∏ j, p (x j)) * (if ∀ j, x j ≠ i then (1:ℝ) else 0)
        = ∏ j, (if x j ≠ i then p (x j) else 0) := by
      intro x
      by_cases h : ∀ j, x j ≠ i
      · simp [h]
      · push_neg at h
        obtain ⟨j, hj⟩ := h
        have : ∏ j, (if x j ≠ i then p (x j) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
        rw [this]
        simp [hj]
        intro h; exact absurd (h j) (by simp [hj])
    simp only [e]
    have := Finset.prod_univ_sum (fun _ : Fin N => (Finset.univ : Finset (Fin b)))
      (fun _ k => if k ≠ i then p k else 0)
    simp only [Fintype.piFinset_univ] at this
    have hs : ∑ k : Fin b, (if k ≠ i then p k else 0) = 1 - p i := by
      have : ∀ k, (if k ≠ i then p k else 0) = p k - if k = i then p i else 0 := by
        intro k; by_cases h : k = i <;> simp [h]
      simp [this, Finset.sum_sub_distrib, hsum]
    rw [← this, hs]
    simp
  have hE : OMA.S_mo_198857.expectedMissed N p = ∑ i, (1 - p i)^N := by
    unfold OMA.S_mo_198857.expectedMissed
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => h1 i)
  refine ⟨hE, ?_⟩
  rw [hE]
  have hpl : ∀ i, p i ≤ 1 := by
    intro i
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
  have hbpos : (0:ℝ) < b := by exact_mod_cast hb
  have hu0 : 0 ≤ u := by show (0:ℝ) ≤ 1 / b; positivity
  have hu1 : u ≤ 1 := by
    show (1:ℝ)/b ≤ 1
    rw [div_le_one hbpos]; exact_mod_cast hb
  have hb' : (b:ℝ) * (1 - u)^N = ∑ _i : Fin b, (1 - u)^N := by simp
  rw [hb', ← Finset.sum_sub_distrib]
  calc |∑ i, ((1 - p i)^N - (1 - u)^N)| ≤ ∑ i, |(1 - p i)^N - (1 - u)^N| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ((N:ℝ) * |p i - u|) := by
        apply Finset.sum_le_sum
        intro i _
        have := pw_aux (1 - p i) (1 - u) (by linarith [hpl i]) (by linarith [hp i])
          (by linarith) (by linarith) N
        rwa [show (1 - p i) - (1 - u) = -(p i - u) by ring, abs_neg] at this
    _ = 2 * N * tv := by
        show _ = 2 * (N:ℝ) * ((∑ i, |p i - u|) / 2)
        rw [← Finset.mul_sum]; ring
