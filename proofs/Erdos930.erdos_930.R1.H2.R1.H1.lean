import OMAReductions.R_Erdos930_erdos_930_R1_H2_R1

-- Step Erdos930.erdos_930.R1.H2.R1.H1: hypothesis H1 of reduction Erdos930.erdos_930.R1.H2.R1
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos930_erdos_930_R1_H2_R1.H1 := by
  intro r I₁ I₂ hp hpow
  obtain ⟨p, _, hp1⟩ := hp
  obtain ⟨m, l, hl, hml⟩ := hpow
  rw [← hml, Nat.factorization_pow] at hp1
  simp only [Finsupp.smul_apply, smul_eq_mul] at hp1
  have := Nat.eq_one_of_mul_eq_one_right hp1
  omega
