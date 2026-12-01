import OMAStatements.S_mo_308886

/-!
# A power-of-two bound for the generalized Lucas test

Source: https://mathoverflow.net/questions/308886

Write b = 2^s u with u odd and let B = 2^(s n). The Lucas trace in the
test has index k b^n / 4. At every prime divisor q of a passing candidate,
the element 2 + √3, raised to k u^n, has order B. Frobenius therefore
forces B to divide q - 1 or q + 1. A candidate with k u^n < B must
then be prime. In particular this proves the test when b is a power of 2.
The remaining cases are split by the congruence of the smallest prime factor.
-/

namespace OMA.R_mo_308886_R1

open OMA.S_mo_308886
open scoped QuadraticAlgebra

private def traceIndex (k b i : ℕ) : ℕ := (k * b / 2) * (b / 2) * b ^ i

private theorem cast_trace {R : Type} [CommRing R] {x : ℤ} {a c : R}
    (hs : a + c = (x : R)) (hp : a * c = 1) :
    ∀ i : ℕ, (P i x : R) = a ^ i + c ^ i
  | 0 => by norm_num [P]
  | 1 => by simpa [P] using hs.symm
  | i + 2 => by
    have h1 : a * c ^ (i + 1) = c ^ i := by rw [pow_succ', ← mul_assoc, hp, one_mul]
    have h2 : c * a ^ (i + 1) = a ^ i := by
      rw [pow_succ', ← mul_assoc, mul_comm c a, hp, one_mul]
    rw [P, Int.cast_sub, Int.cast_mul, cast_trace hs hp (i + 1), cast_trace hs hp i, ← hs]
    rw [pow_succ' a (i + 1), pow_succ' c (i + 1)]
    linear_combination h1 + h2

private theorem cast_iter {R : Type} [CommRing R] {a c : R}
    (hs : a + c = ((4 : ℤ) : R)) (hp : a * c = 1) (k b i : ℕ) :
    (S k b i : R) = a ^ traceIndex k b i + c ^ traceIndex k b i := by
  induction i with
  | zero =>
    have h := cast_trace hs hp (b / 2)
    have hmul : a ^ (b / 2) * c ^ (b / 2) = 1 := by rw [← mul_pow, hp, one_pow]
    rw [S, cast_trace h.symm hmul, ← pow_mul, ← pow_mul]
    simp [traceIndex, mul_comm]
  | succ i hi =>
    have hmul : a ^ traceIndex k b i * c ^ traceIndex k b i = 1 := by
      rw [← mul_pow, hp, one_pow]
    rw [S, cast_trace hi.symm hmul, ← pow_mul, ← pow_mul]
    simp [traceIndex, pow_succ, mul_assoc]

private theorem four_index {k b n : ℕ} (hb : Even b) (hn : 2 ≤ n) :
    4 * traceIndex k b (n - 2) = k * b ^ n := by
  obtain ⟨u, hu⟩ := hb.two_dvd
  have hkb : k * b / 2 = k * u := by
    rw [hu, show k * (2 * u) = 2 * (k * u) by ring]
    omega
  have hb2 : b / 2 = u := by omega
  have hpow : b ^ n = b ^ 2 * b ^ (n - 2) := by
    rw [← pow_add, show 2 + (n - 2) = n by omega]
  rw [traceIndex, hkb, hb2, hpow]
  calc
    4 * (k * u * u * b ^ (n - 2)) = k * (2 * u) ^ 2 * b ^ (n - 2) := by ring
    _ = k * (b ^ 2 * b ^ (n - 2)) := by rw [← hu, mul_assoc]

private abbrev Q (q : ℕ) := QuadraticAlgebra (ZMod q) 3 0

private theorem quadratic_period {q : ℕ} (hq : q.Prime) (hlarge : 3 < q)
    (a : Q q) (ha : a = 2 + (⟨0, 1⟩ : Q q)) :
    a ^ (q - 1) = 1 ∨ a ^ (q + 1) = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hqzero : (q : Q q) = 0 := by
    ext <;> simp
  have : CharP (Q q) q := (CharP.charP_iff_prime_eq_zero (R := Q q) hq).mpr hqzero
  let g : Q q := ⟨0, 1⟩
  let c : Q q := 2 - g
  let C := algebraMap (ZMod q) (Q q)
  have hg2 : g ^ 2 = C (3 : ZMod q) := by
    ext <;> norm_num [g, C, pow_two, QuadraticAlgebra.algebraMap_eq]
  have hac : a * c = 1 := by
    change a * (2 - g) = 1
    rw [show a = 2 + g from ha]
    have hg2' : g ^ 2 = (3 : Q q) := by simpa only [C, map_ofNat] using hg2
    linear_combination -hg2'
  obtain ⟨w, hw⟩ := hq.odd_of_ne_two (by omega)
  have hthree : (3 : ZMod q) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using hz)
    exact (not_le_of_gt hlarge) (Nat.le_of_dvd (by decide) hd)
  have hsign : ((3 : ZMod q) ^ w) ^ 2 = 1 := by
    rw [← pow_mul, show w * 2 = q - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hthree
  have hgf : g ^ q = g * C ((3 : ZMod q) ^ w) := by
    calc
      g ^ q = g ^ (2 * w + 1) := congrArg (fun e : ℕ => g ^ e) hw
      _ = g * (g ^ 2) ^ w := by rw [pow_succ', pow_mul]
      _ = g * C ((3 : ZMod q) ^ w) := by rw [hg2, map_pow]
  have htwo : (2 : Q q) ^ q = 2 := by
    simpa only [map_pow, map_ofNat] using congrArg C (ZMod.pow_card (2 : ZMod q))
  have hF : a ^ q = a ∨ a ^ q = c := by
    rw [show a ^ q = (2 : Q q) + g * C ((3 : ZMod q) ^ w) by
      rw [show a = 2 + g from ha, add_pow_char, htwo, hgf]]
    rcases sq_eq_one_iff.mp hsign with he | he
    · left
      rw [he, map_one, mul_one]
      exact ha.symm
    · right
      rw [he, map_neg, map_one, mul_neg, mul_one]
      exact (sub_eq_add_neg _ _).symm
  rcases hF with hf | hf
  · left
    calc
      a ^ (q - 1) = (a ^ (q - 1) * a) * c := by rw [mul_assoc, hac, mul_one]
      _ = a ^ q * c := by rw [← pow_succ, Nat.sub_add_cancel hq.one_lt.le]
      _ = 1 := by rw [hf, hac]
  · right
    rw [pow_succ, hf, mul_comm, hac]

private theorem divisor_congruence {k b n m t q : ℕ} (hb : Even b) (hn : 2 < n)
    (hm : 3 ≤ m) (ht : 0 < t) (hY : k * b ^ n = 2 ^ m * t)
    (hq : q.Prime) (hqD : q ∣ k * b ^ n - 1)
    (hpass : ((k * b ^ n - 1 : ℕ) : ℤ) ∣ S k b (n - 2)) :
    2 ^ m ∣ q - 1 ∨ 2 ^ m ∣ q + 1 := by
  have hB : 8 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hm
  have hBpos : 0 < 2 ^ m := by positivity
  have hYpos : 0 < k * b ^ n := hY.symm ▸ Nat.mul_pos hBpos ht
  have h2Y : 2 ∣ k * b ^ n := by
    rw [hY]
    exact dvd_mul_of_dvd_left (by simpa using (pow_dvd_pow (2 : ℕ) (by omega : 1 ≤ m))) t
  have hq2 : 2 < q := by
    have htwo := hq.two_le
    by_contra! he
    have heq : q = 2 := by omega
    rw [heq] at hqD
    obtain ⟨x, hx⟩ := hqD
    obtain ⟨y, hy⟩ := h2Y
    omega
  have hpassq : (q : ℤ) ∣ S k b (n - 2) := (Int.natCast_dvd_natCast.mpr hqD).trans hpass
  have hq3 : 3 < q := by
    by_contra! he
    have heq : q = 3 := by omega
    subst q
    have hsum : (-1 : ZMod 3) + -1 = ((4 : ℤ) : ZMod 3) := by decide
    have hmul : (-1 : ZMod 3) * -1 = 1 := by decide
    have htwo : (2 : ZMod 3) ≠ 0 := by decide
    have hneg : (-1 : ZMod 3) ≠ 0 := by decide
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hz := (CharP.intCast_eq_zero_iff (ZMod 3) 3 _).mpr hpassq
    rw [cast_iter hsum hmul, ← two_mul] at hz
    exact (mul_ne_zero htwo (pow_ne_zero _ hneg)) hz
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (2 < q) := ⟨hq2⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hqzero : (q : Q q) = 0 := by ext <;> simp
  have : CharP (Q q) q := (CharP.charP_iff_prime_eq_zero (R := Q q) hq).mpr hqzero
  let a : Q q := ⟨2, 1⟩
  let c : Q q := ⟨2, -1⟩
  have ha : a = 2 + (⟨0, 1⟩ : Q q) := by ext <;> norm_num [a]
  have hac : a * c = 1 := by
    ext <;> norm_num [a, c, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have hs : a + c = ((4 : ℤ) : Q q) := by ext <;> norm_num [a, c]
  have hz := (CharP.intCast_eq_zero_iff (Q q) q _).mpr hpassq
  rw [cast_iter hs hac] at hz
  let j := traceIndex k b (n - 2)
  change a ^ j + c ^ j = 0 at hz
  have hneg : a ^ (2 * j) = -1 := by
    have hp : a ^ j * c ^ j = 1 := by rw [← mul_pow, hac, one_pow]
    rw [two_mul, pow_add]
    linear_combination a ^ j * hz - hp
  have hpow : (2 : ℕ) ^ m = 4 * 2 ^ (m - 2) := by
    conv_lhs => rw [show m = 2 + (m - 2) by omega]
    rw [pow_add]
    rfl
  have hidx : j = 2 ^ (m - 2) * t := by
    have he : 4 * j = 2 ^ m * t := (four_index hb (by omega)).trans hY
    rw [hpow, mul_assoc] at he
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) he
  have hexp : t * 2 ^ (m - 1) = 2 * j := by
    rw [hidx, show m - 1 = (m - 2) + 1 by omega, pow_succ]
    ring
  let z := a ^ t
  have hzneg : z ^ (2 ^ (m - 1)) = -1 := by
    change (a ^ t) ^ (2 ^ (m - 1)) = -1
    rw [← pow_mul, hexp, hneg]
  have hzone : z ^ (2 ^ m) = 1 := by
    rw [show (2 : ℕ) ^ m = 2 ^ (m - 1) * 2 by
      conv_lhs => rw [show m = (m - 1) + 1 by omega]
      rw [pow_succ], pow_mul, hzneg]
    norm_num
  have ho : orderOf z = 2 ^ m := by
    have ho' := orderOf_eq_prime_pow (p := 2) (n := m - 1)
      (hzneg.trans_ne (CharP.neg_one_ne_one (Q q) q)) (by
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)])
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ m)] using ho'
  rcases quadratic_period hq hq3 a ha with he | he
  · left
    rw [← ho]
    apply orderOf_dvd_of_pow_eq_one
    change (a ^ t) ^ (q - 1) = 1
    rw [← pow_mul, mul_comm, pow_mul, he, one_pow]
  · right
    rw [← ho]
    apply orderOf_dvd_of_pow_eq_one
    change (a ^ t) ^ (q + 1) = 1
    rw [← pow_mul, mul_comm, pow_mul, he, one_pow]

private theorem no_small_cofactor {B t q : ℕ} (hB : 8 ≤ B) (ht : 0 < t)
    (hq : q.Prime) (hd : q ∣ B * t - 1) (hsq : q ^ 2 ≤ B * t - 1)
    (hc : B ∣ q - 1 ∨ B ∣ q + 1) (hn : ¬ (B * t - 1).Prime) : B ≤ t := by
  by_contra! hlt
  have hprod : B * t < B * B := Nat.mul_lt_mul_of_pos_left hlt (by omega)
  have hqlo : 2 ≤ q := hq.two_le
  have hqhi : q < B := by
    by_contra! hge
    have hle := (Nat.pow_le_pow_left hge 2).trans hsq
    rw [pow_two] at hle
    omega
  have he : q + 1 = B := by
    rcases hc with hminus | hplus
    · have := Nat.le_of_dvd (by omega : 0 < q - 1) hminus
      omega
    · have := Nat.le_of_dvd (by omega : 0 < q + 1) hplus
      omega
  rw [← he, Nat.add_mul, one_mul, Nat.add_sub_assoc (by omega : 1 ≤ t)] at hd
  have htminus : q ∣ t - 1 := (Nat.dvd_add_iff_right (dvd_mul_right q t)).mpr hd
  have hz : t - 1 = 0 := Nat.eq_zero_of_dvd_of_lt htminus (by omega : t - 1 < q)
  have htone : t = 1 := by omega
  apply hn
  simpa [htone, ← he] using hq

private theorem composite_constraints {k b n m t : ℕ}
    (hb : Even b) (hn : 2 < n) (hm : 3 ≤ m) (ht : 0 < t)
    (hY : k * b ^ n = 2 ^ m * t)
    (hpass : ((k * b ^ n - 1 : ℕ) : ℤ) ∣ S k b (n - 2))
    (hN : ¬ (k * b ^ n - 1).Prime) :
    2 ^ m ≤ t ∧
      (2 ^ m ∣ (k * b ^ n - 1).minFac - 1 ∨ 2 ^ m ∣ (k * b ^ n - 1).minFac + 1) := by
  let N := k * b ^ n - 1
  have hB : 8 ≤ (2 : ℕ) ^ m := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hm
  have hNlarge : 7 ≤ N := by
    have hle : 2 ^ m ≤ 2 ^ m * t := by
      simpa using Nat.mul_le_mul_left (2 ^ m) (show 1 ≤ t from ht)
    dsimp [N]
    omega
  let q := N.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega : N ≠ 1)
  have hqD : q ∣ N := Nat.minFac_dvd N
  have hqSq : q ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega : 0 < N) hN
  have hc := divisor_congruence hb hn hm ht hY hq hqD hpass
  have hN' : N = 2 ^ m * t - 1 := by simp only [N, hY]
  exact ⟨no_small_cofactor hB ht hq (hN' ▸ hqD) (hN' ▸ hqSq) hc (hN' ▸ hN), hc⟩

private theorem power_of_two_case {k s n : ℕ} (hk : 0 < k) (hkn : k < 2 ^ n)
    (hs : 0 < s) (hn : 2 < n)
    (hpass : ((k * (2 ^ s) ^ n - 1 : ℕ) : ℤ) ∣ S k (2 ^ s) (n - 2)) :
    (k * (2 ^ s) ^ n - 1).Prime := by
  have hns : n ≤ s * n := by
    simpa using Nat.mul_le_mul_right n (show 1 ≤ s from hs)
  have hB : (2 : ℕ) ^ n ≤ 2 ^ (s * n) := Nat.pow_le_pow_right (by decide) hns
  have hb : Even ((2 : ℕ) ^ s) := by
    apply even_iff_two_dvd.mpr
    simpa using (pow_dvd_pow (2 : ℕ) (show 1 ≤ s from hs))
  have hpow : k * (2 ^ s) ^ n = 2 ^ (s * n) * k := by rw [pow_mul, mul_comm]
  by_contra hc
  have ht := (composite_constraints hb hn (by omega : 3 ≤ s * n) hk hpow hpass hc).1
  omega

/-- Large odd-part cases whose smallest prime divisor is 1 modulo B. -/
def H1 : Prop :=
  ∀ k s u n : ℕ, 0 < k → ¬ 3 ∣ k → k < 2 ^ n → 0 < s → Odd u → ¬ 3 ∣ u → 2 < n →
    let B := 2 ^ (s * n)
    let N := B * (k * u ^ n) - 1
    B ≤ k * u ^ n → B ∣ N.minFac - 1 →
    (N : ℤ) ∣ S k (2 ^ s * u) (n - 2) → N.Prime

/-- Large odd-part cases whose smallest prime divisor is -1 modulo B. -/
def H2 : Prop :=
  ∀ k s u n : ℕ, 0 < k → ¬ 3 ∣ k → k < 2 ^ n → 0 < s → Odd u → ¬ 3 ∣ u → 2 < n →
    let B := 2 ^ (s * n)
    let N := B * (k * u ^ n) - 1
    B ≤ k * u ^ n → B ∣ N.minFac + 1 →
    (N : ℤ) ∣ S k (2 ^ s * u) (n - 2) → N.Prime

theorem main : H1 → H2 → type_of% @OMA.S_mo_308886.main := by
  intro h1 h2 k b n hk hk3 hkn hb hb2 hb3 hn hpass
  obtain ⟨s, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hb.ne'
  have hs : 0 < s := by
    by_contra! hzero
    have hs0 : s = 0 := by omega
    exact hu.not_two_dvd_nat (by simpa [hs0] using hb2.two_dvd)
  have hu3 : ¬ 3 ∣ u := fun hd => hb3 (dvd_mul_of_dvd_right hd _)
  have hsm : 3 ≤ s * n := by
    have hm := Nat.mul_le_mul_right n (show 1 ≤ s from hs)
    simp only [one_mul] at hm
    omega
  let B := 2 ^ (s * n)
  let t := k * u ^ n
  let N := B * t - 1
  have hY : k * (2 ^ s * u) ^ n = B * t := by
    simp only [B, t, mul_pow, pow_mul]
    ring
  have ht : 0 < t := by
    have hup : 0 < u := by rcases hu with ⟨r, hr⟩; omega
    exact Nat.mul_pos hk (pow_pos hup _)
  by_contra hN
  obtain ⟨hlarge, hc⟩ := composite_constraints hb2 hn hsm ht hY hpass hN
  rw [hY] at hpass hN hc
  rcases hc with hm | hm
  · exact hN (h1 k s u n hk hk3 hkn hs hu hu3 hn hlarge hm hpass)
  · exact hN (h2 k s u n hk hk3 hkn hs hu hu3 hn hlarge hm hpass)

end OMA.R_mo_308886_R1