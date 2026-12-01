import OMAReductions.R_OeisA218656_conjecture_1_R1

theorem OMA.solution : OMA.R_OeisA218656_conjecture_1_R1.H1 := by
  intro n _ _
  have k x (h : 1 ≤ x ∧ x ≤ n ∧ (x ^ 4 + (2 * n + 1 - x) ^ 4).Prime) : 0 < OeisA218656.a n :=
    Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨x, Finset.mem_Icc.2 ⟨h.1, h.2.1⟩, by simp [h.2.2]⟩
  interval_cases n
  exacts [k 1 (by norm_num), k 1 (by norm_num), k 1 (by norm_num), k 2 (by norm_num), k 2 (by norm_num), k 2 (by norm_num), k 4 (by norm_num), k 1 (by norm_num), k 2 (by norm_num), k 1 (by norm_num), k 3 (by norm_num), k 1 (by norm_num), k 4 (by norm_num), k 1 (by norm_num), k 6 (by norm_num), k 7 (by norm_num), k 1 (by norm_num), k 3 (by norm_num), k 2 (by norm_num), k 3 (by norm_num), k 2 (by norm_num), k 8 (by norm_num), k 1 (by norm_num), k 1 (by norm_num), k 2 (by norm_num), k 2 (by norm_num), k 1 (by norm_num), k 1 (by norm_num), k 2 (by norm_num), k 2 (by norm_num), k 2 (by norm_num), k 7 (by norm_num), k 8 (by norm_num), k 11 (by norm_num), k 3 (by norm_num), k 2 (by norm_num), k 1 (by norm_num), k 5 (by norm_num), k 3 (by norm_num), k 1 (by norm_num), k 1 (by norm_num), k 13 (by norm_num), k 2 (by norm_num), k 1 (by norm_num), k 1 (by norm_num), k 2 (by norm_num), k 8 (by norm_num), k 6 (by norm_num), k 2 (by norm_num), k 3 (by norm_num), k 3 (by norm_num), k 4 (by norm_num), k 1 (by norm_num), k 3 (by norm_num), k 5 (by norm_num), k 3 (by norm_num), k 14 (by norm_num), k 7 (by norm_num), k 1 (by norm_num), k 3 (by norm_num)]
