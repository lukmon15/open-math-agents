import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R2_H3_R3

/-!
Modulo 3, a residue of 2 is -1, so `1 + p ^ e` is divisible by 3 exactly
when that residue occurs to an odd power. A residue of 1 never produces a multiple of 3.
-/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R2_H3_R3.H1 := by
  intro p e
  have hcast : ((1 + p ^ e : ℕ) : ZMod 3) = 0 ↔ 3 ∣ 1 + p ^ e :=
    ZMod.natCast_eq_zero_iff (1 + p ^ e) 3
  constructor
  · rintro ⟨hp, he⟩
    refine hcast.mp ?_
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow]
    have hpz : (p : ZMod 3) = 2 := by
      rw [← ZMod.natCast_mod, hp]
      decide
    rw [hpz]
    have h2 : (2 : ZMod 3) = -1 := by decide
    rw [h2, Odd.neg_one_pow he]
    ring
  · intro h hdvd
    have hZ : ((1 + p ^ e : ℕ) : ZMod 3) = 0 := hcast.mpr hdvd
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow] at hZ
    rcases h with hp | ⟨hp, he⟩
    · have hpz : (p : ZMod 3) = 1 := by
        rw [← ZMod.natCast_mod, hp]
        decide
      rw [hpz, one_pow] at hZ
      exact absurd hZ (by decide)
    · have hpz : (p : ZMod 3) = 2 := by
        rw [← ZMod.natCast_mod, hp]
        decide
      have h2 : (2 : ZMod 3) = -1 := by decide
      rw [hpz, h2, Even.neg_one_pow he] at hZ
      exact absurd hZ (by decide)
