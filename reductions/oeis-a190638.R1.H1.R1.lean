import OMAReductions.R_oeis_a190638_R1

-- A term divisible by 3 has cofactor n / 3 coprime to 3 and with
-- at least two distinct prime factors. The two hypotheses split
-- this remaining range according to the number of such factors.
-- uses note #471974

namespace OMA.R_oeis_a190638_R1_H1_R1

open OMA.S_oeis_a190638
open OMA.R_oeis_a190638_R1 (cast_mod_dvd)

/-- The cofactor has exactly two distinct prime factors. -/
def H1 : Prop := ∀ m : ℕ, ¬ 3 ∣ m → m.primeFactors.card = 2 → ¬ isTerm (3 * m)

/-- The cofactor has at least three distinct prime factors. -/
def H2 : Prop := ∀ m : ℕ, ¬ 3 ∣ m → 3 ≤ m.primeFactors.card → ¬ isTerm (3 * m)

lemma first_base_pow_eq_one {n p : ℕ} (hn : isTerm n) (hpn : p ∣ n) :
    (2 : ZMod p) ^ (n * (2 * n - 1) - 1) = 1 := by
  obtain ⟨_, hx, _, _⟩ := hn
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right n (2 * n - 1))] at hx
  have hd := hpn.trans (Nat.dvd_of_mod_eq_zero hx)
  have hcast := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hcast
  exact sub_eq_zero.mp hcast

lemma prime_power_cofactor_condition (a p k : ℕ) (ha : 1 ≤ a) (hp : p.Prime)
    (hk : 0 < k) (hn : isTerm (a * p ^ k)) :
    p ∣ 2 ^ ((a - 1) * (2 * a + 1)) - 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let n := a * p ^ k
  let e := n * (2 * n - 1) - 1
  have hp2 := hp.two_le
  have hnpos : 0 < n := Nat.mul_pos ha (pow_pos hp.pos _)
  have hpn : p ∣ n := (dvd_pow_self p hk.ne').trans (Nat.dvd_mul_left _ _)
  have hn2 : 2 ≤ n := hp2.trans (Nat.le_of_dvd hnpos hpn)
  have hm : 1 ≤ 2 * n - 1 := by omega
  have hb : 2 ≤ n * (2 * n - 1) := by
    simpa using Nat.mul_le_mul hn2 hm
  have hz : (2 : ZMod p) ^ e = 1 := first_base_pow_eq_one hn hpn
  have he : 0 < e := by dsimp [e]; omega
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow he.ne'] at hz
    exact zero_ne_one hz
  have hpmod : p ≡ 1 [MOD p - 1] := by
    have h : p - 1 ∣ p - 1 := dvd_refl _
    exact (Nat.modEq_iff_dvd' (by omega)).2 h |>.symm
  have hnmod : n ≡ a [MOD p - 1] := by
    simpa [n] using (hpmod.pow k).mul_left a
  have h1 := (hnmod.mul_left 2).sub (by omega : 1 ≤ 2 * n)
    (by omega : 1 ≤ 2 * a) (Nat.ModEq.refl 1)
  have h2 := (hnmod.mul h1).sub (by omega : 1 ≤ n * (2 * n - 1))
    (by have : 0 < 2 * a - 1 := by omega
        exact Nat.mul_pos ha this : 1 ≤ a * (2 * a - 1))
    (Nat.ModEq.refl 1)
  have haexp : a * (2 * a - 1) - 1 = (a - 1) * (2 * a + 1) := by
    obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
    have hu : 2 * (c + 1) - 1 = 2 * c + 1 := by omega
    rw [hu]
    simp only [Nat.add_sub_cancel]
    exact Nat.sub_eq_of_eq_add (by ring)
  rw [haexp] at h2
  have horder := ZMod.orderOf_dvd_card_sub_one htwo
  have hfin : IsOfFinOrder (2 : ZMod p) := isOfFinOrder_iff_pow_eq_one.mpr ⟨e, he, hz⟩
  have hpow := hfin.pow_eq_pow_iff_modEq.mpr (h2.of_dvd horder)
  change (2 : ZMod p) ^ e = _ at hpow
  rw [hz] at hpow
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, ← hpow, sub_self]

lemma prime_square_condition {n p : ℕ} (hn : isTerm n) (hp : p.Prime)
    (hp2 : p ≠ 2) (hpn : p ^ 2 ∣ n) : (2 : ZMod (p ^ 2)) ^ (p - 1) = 1 := by
  let b := n * (2 * n - 1)
  let e := b - 1
  have hnp : 1 ≤ n := hn.1
  have hb : 1 ≤ b := Nat.mul_pos hnp (by omega)
  have hpb : p ∣ b := (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)).trans
    (hpn.trans (Nat.dvd_mul_right _ _))
  have hpe : ¬ p ∣ e := by
    intro h
    have hd := Nat.dvd_sub hpb h
    rw [show b - e = 1 by dsimp [e]; omega] at hd
    exact hp.ne_one (Nat.dvd_one.mp hd)
  have hcop : (2 : ℕ).Coprime (p ^ 2) :=
    ((Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm).pow_right 2
  let _ : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hu := pow_card_eq_one (x := ZMod.unitOfCoprime 2 hcop)
  rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by decide)] at hu
  have heuler : (2 : ZMod (p ^ 2)) ^ (p * (p - 1)) = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one, ZMod.coe_unitOfCoprime, Nat.cast_ofNat,
      show (2 : ℕ) - 1 = 1 by decide, pow_one] using
      congrArg (fun u : (ZMod (p ^ 2))ˣ => (u : ZMod (p ^ 2))) hu
  have horder : orderOf (2 : ZMod (p ^ 2)) ∣ e :=
    orderOf_dvd_of_pow_eq_one (first_base_pow_eq_one hn hpn)
  have hc : (orderOf (2 : ZMod (p ^ 2))).Coprime p :=
    ((hp.coprime_iff_not_dvd.mpr hpe).symm).coprime_dvd_left horder
  exact orderOf_dvd_iff_pow_eq_one.mp
    (hc.dvd_of_dvd_mul_left (orderOf_dvd_of_pow_eq_one heuler))

lemma second_base_pow_eq_neg_one {n : ℕ} (h : isTerm n) (hn2 : 2 ≤ n) :
    (2 : ZMod (2 * n - 1)) ^ (n * (2 * n - 1)) = -1 := by
  let m := 2 * n - 1
  let b := n * m
  obtain ⟨_, _, _, hyx⟩ := h
  change ((m ^ (b - 1) - 1) % b) - ((2 ^ (b - 1) - 1) % b) = n at hyx
  have hdiff : (m ^ (b - 1) - 1) % b = (2 ^ (b - 1) - 1) % b + n := by omega
  have hc := congrArg (Nat.cast : ℕ → ZMod m) hdiff
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hb : 2 ≤ b := by dsimp [b]; nlinarith
  have hmb : m ∣ b := Nat.dvd_mul_left m n
  push_cast [cast_mod_dvd hmb] at hc
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_sub Nat.one_le_two_pow] at hc
  push_cast at hc
  rw [ZMod.natCast_self, zero_pow (by omega)] at hc
  have hcast : (2 * n : ZMod m) = 1 := by
    have hh : 2 * n = m + 1 := by dsimp [m]; omega
    have hh' := congrArg (Nat.cast : ℕ → ZMod m) hh
    push_cast at hh'
    simpa using hh'
  change (2 : ZMod m) ^ b = -1
  rw [show b = (b - 1) + 1 by omega, pow_succ]
  linear_combination (-2) * hc - hcast

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma not_three_times_prime_power (p k : ℕ) (hp : p.Prime) :
    ¬ isTerm (3 * p ^ k) := by
  intro ht
  by_cases hk : k = 0
  · subst k
    have hh : isTerm 3 := by simpa using ht
    exact (by decide : (2 : ZMod 5) ^ 15 ≠ -1) (second_base_pow_eq_neg_one hh (by decide))
  have hd := prime_power_cofactor_condition 3 p k (by decide) hp (by omega) ht
  change p ∣ 16383 at hd
  have hf : p ∣ 3 * (43 * 127) := hd
  have hp_cases : p = 3 ∨ p = 43 ∨ p = 127 := by
    rcases hp.dvd_mul.mp hf with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)
    · rcases hp.dvd_mul.mp h with h | h
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h))
  by_cases hk2 : 2 ≤ k
  · have hpd : p ^ 2 ∣ 3 * p ^ k :=
      (pow_dvd_pow p hk2).trans (Nat.dvd_mul_left _ _)
    have hne : p ≠ 2 := by rcases hp_cases with rfl | rfl | rfl <;> decide
    have hpow := prime_square_condition ht hp hne hpd
    rcases hp_cases with rfl | rfl | rfl
    · exact (by decide : (2 : ZMod 9) ^ 2 ≠ 1) hpow
    · exact (by decide : (2 : ZMod 1849) ^ 42 ≠ 1) hpow
    · exact (by decide : (2 : ZMod 16129) ^ 126 ≠ 1) hpow
  have hk1 : k = 1 := by omega
  subst k
  rcases hp_cases with rfl | rfl | rfl
  · let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
    have he : (2 : ZMod 17) ^ (9 * 17) ≠ -1 := by
      rw [mul_comm 9 17, pow_mul, ZMod.pow_card]
      decide
    exact he (second_base_pow_eq_neg_one ht (by decide))
  · let _ : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    have he : (2 : ZMod 257) ^ (129 * 257) ≠ -1 := by
      rw [mul_comm 129 257, pow_mul, ZMod.pow_card]
      decide
    exact he (second_base_pow_eq_neg_one ht (by decide))
  · let _ : Fact (Nat.Prime 761) := ⟨by norm_num⟩
    have he : (2 : ZMod 761) ^ (381 * 761) ≠ -1 := by
      rw [mul_comm 381 761, pow_mul, ZMod.pow_card]
      decide
    exact he (second_base_pow_eq_neg_one ht (by decide))

theorem main : H1 → H2 → OMA.R_oeis_a190638_R1.H1 := by
  intro twoFactor manyFactors n hn hz
  obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hz
  have hnpos := hn.1
  have hm : 2 ≤ m := by
    by_contra! h
    interval_cases m
    · omega
    · have hh : isTerm 3 := by simpa using hn
      exact (not_three_times_prime_power 3 0 Nat.prime_three) (by simpa using hh)
  have hm3 : ¬ 3 ∣ m := by
    intro hd
    have h9 : (3 : ℕ) ^ 2 ∣ 3 * m := by
      simpa [pow_two] using (Nat.mul_dvd_mul_left 3 hd)
    have hc := prime_square_condition hn Nat.prime_three (by decide) h9
    exact (by decide : (2 : ZMod 9) ^ 2 ≠ 1) hc
  have hnot : ¬ IsPrimePow m := by
    intro hp
    obtain ⟨p, k, hprime, _, rfl⟩ := (isPrimePow_def m).mp hp
    exact not_three_times_prime_power p k (Nat.prime_iff.mpr hprime) hn
  have hcard : 1 < m.primeFactors.card := Finset.one_lt_card_iff_nontrivial.mpr
    ((Nat.not_isPrimePow_iff_nontrivial_of_two_le hm).mp hnot)
  by_cases htwo : m.primeFactors.card = 2
  · exact twoFactor m hm3 htwo hn
  · exact manyFactors m hm3 (by omega) hn

end OMA.R_oeis_a190638_R1_H1_R1
