import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H3_R2

-- Step Erdos1052.erdos_1052.R4.H2.R2.H2.R2.H3.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R4.H2.R2.H2.R2.H3.R2
-- Credit: @josusanmartin
-- If p divides q ^ e + 1 and q ^ (p - 1) is 1 modulo p ^ 2 then q ^ e is -1 modulo p ^ 2, and half of gcd(2 e, p - 1) is the wanted d.

lemma oma_lift (q r e : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (h1 : q ∣ 1 + r ^ e)
    (h2 : ((r : ZMod (q ^ 2))) ^ (q - 1) = 1) :
    ∃ d j : ℕ, e = d * (2 * j + 1) ∧ 2 * d ∣ q - 1 ∧ q ^ 2 ∣ 1 + r ^ d := by
  haveI : NeZero (q ^ 2) := ⟨pow_ne_zero 2 hq.ne_zero⟩
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  have hint : ((q : ℕ) : ℤ) ∣ ((r : ℤ) ^ e) - (-1) := by
    have h0 : ((q : ℤ)) ∣ ((1 + r ^ e : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr h1
    push_cast at h0
    have e1 : ((r : ℤ) ^ e) - (-1) = 1 + (r : ℤ) ^ e := by ring
    rw [e1]
    exact h0
  have hl := dvd_sub_pow_of_dvd_sub hint 1
  rw [pow_one, Odd.neg_one_pow hqodd] at hl
  have hz : ((((r : ℤ) ^ e) ^ q - -1 : ℤ) : ZMod (q ^ 2)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simpa using hl
  push_cast at hz
  have hpow : (((r : ZMod (q ^ 2))) ^ e) ^ q = ((r : ZMod (q ^ 2))) ^ e := by
    calc (((r : ZMod (q ^ 2))) ^ e) ^ q = (((r : ZMod (q ^ 2))) ^ e) ^ (q - 1 + 1) := by
          rw [Nat.sub_add_cancel hq.one_le]
      _ = (((r : ZMod (q ^ 2))) ^ (q - 1)) ^ e * ((r : ZMod (q ^ 2))) ^ e := by
          rw [← pow_mul, ← pow_mul, ← pow_add]
          congr 1
          ring
      _ = ((r : ZMod (q ^ 2))) ^ e := by rw [h2, one_pow, one_mul]
  have hxe : ((r : ZMod (q ^ 2))) ^ e = -1 := by linear_combination hz - hpow
  have hne : (-1 : ZMod (q ^ 2)) ≠ 1 := by
    intro h
    have h2' : ((2 : ℕ) : ZMod (q ^ 2)) = 0 := by
      push_cast
      linear_combination -h
    rw [ZMod.natCast_eq_zero_iff] at h2'
    have := Nat.le_of_dvd (by norm_num) h2'
    nlinarith
  have h2e : ((r : ZMod (q ^ 2))) ^ (2 * e) = 1 := by
    rw [pow_mul', hxe]
    norm_num
  obtain ⟨D, hDdef⟩ : ∃ D, D = Nat.gcd (2 * e) (q - 1) := ⟨_, rfl⟩
  have hD : ((r : ZMod (q ^ 2))) ^ D = 1 := by
    rw [hDdef]
    exact pow_gcd_eq_one.mpr ⟨h2e, h2⟩
  have hDe : ¬ D ∣ e := by
    rintro ⟨t, ht⟩
    apply hne
    rw [← hxe, ht, pow_mul, hD, one_pow]
  have hD2 : D ∣ 2 * e := hDdef ▸ Nat.gcd_dvd_left _ _
  have hDq : D ∣ q - 1 := hDdef ▸ Nat.gcd_dvd_right _ _
  obtain ⟨d, hd⟩ : Even D := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have hodd' := Nat.odd_iff.mp hodd
    have hc : Nat.Coprime D 2 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      omega
    apply hDe
    have hD2' : D ∣ e * 2 := by rwa [mul_comm] at hD2
    exact hc.dvd_of_dvd_mul_right hD2'
  have hde : d ∣ e := by
    have h22 : 2 * d ∣ 2 * e := by
      rw [show 2 * d = D by omega]
      exact hD2
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h22
  obtain ⟨j, hj⟩ := hde
  rcases Nat.even_or_odd j with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact absurd ⟨i, by rw [hj, hi, hd]; ring⟩ hDe
  · refine ⟨d, i, by rw [hj, hi], by rw [show 2 * d = D by omega]; exact hDq, ?_⟩
    have hsplit : ((r : ZMod (q ^ 2))) ^ e = (((r : ZMod (q ^ 2))) ^ D) ^ i * ((r : ZMod (q ^ 2))) ^ d := by
      rw [← pow_mul, ← pow_add]
      congr 1
      rw [hj, hi, hd]
      ring
    rw [hD, one_pow, one_mul, hxe] at hsplit
    have hfin : ((1 + r ^ d : ℕ) : ZMod (q ^ 2)) = 0 := by
      push_cast
      rw [← hsplit]
      ring
    exact (ZMod.natCast_eq_zero_iff _ _).mp hfin

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H3_R2.H1 := by
  intro p q e hp hp2 hq he h1 h2
  haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have h1' : p ∣ 1 + q ^ e := by rwa [add_comm]
  have h2' : ((q ^ (p - 1) - 1 : ℕ) : ZMod (p ^ 2)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h2
  rw [Nat.cast_sub (Nat.one_le_pow _ _ hq.pos)] at h2'
  push_cast at h2'
  have h2'' : ((q : ZMod (p ^ 2))) ^ (p - 1) = 1 := sub_eq_zero.mp h2'
  obtain ⟨d, j, hej, hd2, hd⟩ := oma_lift p q e hp hp2 h1' h2''
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · rw [h, zero_mul] at hej
      exact absurd hej he
    · exact h
  refine ⟨d, ⟨2 * j + 1, hej⟩, ?_, hd2, by rwa [add_comm] at hd⟩
  rw [hej, Nat.mul_div_cancel_left _ hd0]
  exact odd_two_mul_add_one j
