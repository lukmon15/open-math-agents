import OMAReductions.R_OeisA196698_conjecture_1_R1

theorem OMA.solution : OMA.R_OeisA196698_conjecture_1_R1.H1 := by
  intro n _ _
  have k j (h : j < n ∧ ((3^n+3^j+1).Prime ∨ (3^n+3^j-1).Prime ∨ (3^n-3^j+1).Prime ∨ (3^n-3^j-1).Prime)) :
      0 < OeisA196698.a n := by
    obtain ⟨hj, h | h | h | h⟩ := h <;>
      exact Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj, by simp⟩, h⟩⟩
  interval_cases n <;> first | (apply k 0; norm_num; done) | (apply k 2; norm_num; done) | (apply k 3; norm_num; done) | (apply k 4; norm_num; done)
