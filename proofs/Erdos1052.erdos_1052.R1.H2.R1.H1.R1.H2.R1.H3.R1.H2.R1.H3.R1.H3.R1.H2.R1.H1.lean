import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1

private theorem liftFactor (t p k : ℕ) (hp : p.Prime) (hne : p ≠ 2)
    (hm : p % 3 = 2) (hd : p ∣ 5 ^ t + 1) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ 1 + 5 ^ (t * (2*k+1)) ∧ q % 3 = 2 := by
  refine ⟨p, hp, hne, ?_, hm⟩
  have ho : Odd (2*k+1) := ⟨k, rfl⟩
  rw [Nat.add_comm, pow_mul]
  exact hd.trans (by simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow (5^t) 1)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro t ht k
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with h | h | h | h | h | h | h | h <;> subst t
  · exact liftFactor 183296 366593 k (by norm_num1) (by decide) (by decide) (by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      reduce_mod_char)
  · exact liftFactor 214016 428033 k (by norm_num1) (by decide) (by decide) (by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      reduce_mod_char)
  · exact liftFactor 232448 464897 k (by norm_num1) (by decide) (by decide) (by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      reduce_mod_char)
  · exact liftFactor 278528 557057 k (by norm_num1) (by decide) (by decide) (by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      reduce_mod_char)
  · exact liftFactor 324608 649217 k (by norm_num1) (by decide) (by decide) (by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      reduce_mod_char)
  · exact liftFactor 398336 796673 k (by norm_num1) (by decide) (by decide) (by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      reduce_mod_char)
  · exact liftFactor 416768 833537 k (by norm_num1) (by decide) (by decide) (by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      reduce_mod_char)
  · exact liftFactor 429056 858113 k (by norm_num1) (by decide) (by decide) (by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      reduce_mod_char)
