import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R2_H3_R2

-- Step Erdos101.erdos_101.R1.H2.R1.H2.R2.H2.R2.H3.R2.H3: hypothesis H3 of reduction Erdos101.erdos_101.R1.H2.R1.H2.R2.H2.R2.H3.R2
-- Credit: @eltociear

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R2_H3_R2.H3 := by
  intro h1 h2 h3 s1 t e1 e2
  linear_combination e1 - e2
