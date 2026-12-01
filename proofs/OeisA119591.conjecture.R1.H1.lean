import OMAReductions.R_OeisA119591_conjecture_R1

theorem OMA.solution : OMA.R_OeisA119591_conjecture_R1.H1 := by
  intro n _ _
  interval_cases n <;> first | (use 1; norm_num; done) | (use 2; norm_num; done) | (use 4; norm_num; done)
