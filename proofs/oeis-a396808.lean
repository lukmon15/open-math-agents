import OMAStatements.S_oeis_a396808
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Original proof by @Volkopat.
namespace OMA.P_oeis_a396808

open PowerSeries

private abbrev Series := PowerSeries (ZMod 2)

private theorem coeff_sq_zmod2 (f : PowerSeries (ZMod 2)) (n : ℕ) :
    coeff n (f ^ 2) = if Even n then coeff (n / 2) f else 0 := by
  have hsq : ∀ x : ZMod 2, x ^ 2 = x := by decide
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfrob : frobenius (ZMod 2) 2 = RingHom.id _ := RingHom.ext hsq
  have hs : f ^ 2 = f.expand 2 (by decide) := by
    simpa only [hfrob, MvPowerSeries.map_id, RingHom.id_apply, PowerSeries.expand] using
      (MvPowerSeries.map_frobenius_expand 2 (by decide) (f := f)).symm
  simp only [hs, PowerSeries.coeff_expand, even_iff_two_dvd]

private theorem pow_two_iff {n : ℕ} (hn : n ≠ 1) :
    (∃ k : ℕ, n = 2 ^ k) ↔ Even n ∧ ∃ k : ℕ, n / 2 = 2 ^ k := by
  constructor
  · rintro ⟨_ | k, rfl⟩
    · exact (hn rfl).elim
    · rw [pow_succ']
      exact ⟨⟨2 ^ k, by omega⟩, k, by omega⟩
  · rintro ⟨⟨m, rfl⟩, k, hk⟩
    exact ⟨k + 1, by rw [pow_succ']; omega⟩

private lemma odd_iff_zmod2_eq_one (z : ℤ) : Odd z ↔ (z : ZMod 2) = 1 := by
  constructor
  · rintro ⟨k, rfl⟩; push_cast; have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul, zero_add]
  · intro h
    rcases Int.even_or_odd z with ⟨k, rfl⟩ | hodd
    · push_cast at h
      have h2 : (k : ZMod 2) + (k : ZMod 2) = 0 := by
        generalize (k : ZMod 2) = x; revert x; decide
      rw [h2] at h; exact absurd h (by decide)
    · exact hodd

private lemma sq_even (f : Series) (r : ℕ) :
    coeff (2 * r) (f ^ 2) = coeff r f := by
  rw [coeff_sq_zmod2, if_pos (show Even (2 * r) from ⟨r, by omega⟩),
    show 2 * r / 2 = r by omega]

private lemma sq_odd (f : Series) (r : ℕ) : coeff (2 * r + 1) (f ^ 2) = 0 := by
  rw [coeff_sq_zmod2, if_neg (show ¬Even (2 * r + 1) from fun ⟨j, hj⟩ => by omega)]

private lemma coeff_first {R f : Series} {n : ℕ}
    (h : ∀ i < n, coeff i R = 0) (hf : f.constantCoeff = 1) :
    coeff n (R * f) = coeff n R := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
  have hs : ∑ i ∈ Finset.range n, coeff i R * coeff (n - i) f = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [h i (Finset.mem_range.mp hi), zero_mul]
  simp [hs, coeff_zero_eq_constantCoeff_apply, hf]

private theorem quadratic (B : Series) (h0 : B.constantCoeff = 1) (h1 : coeff 1 B = 1)
    (hEq : ∀ n : ℕ, 1 < n →
      ((n + 1 : ℕ) : ZMod 2) * coeff n (B ^ (n + 1)) =
        (n : ZMod 2) * coeff n (B ^ (n + 2))) :
    B = B ^ 2 + X := by
  have two_zero : (2 : ZMod 2) = 0 := by decide
  have even_zero (r : ℕ) (hr : 0 < r) : coeff (2 * r) (B ^ (2 * r + 1)) = 0 := by
    have h := hEq (2 * r) (by omega)
    push_cast at h
    simpa [two_zero] using h
  have odd_zero (r : ℕ) (hr : 0 < r) : coeff (2 * r + 1) (B ^ (2 * r + 1 + 2)) = 0 := by
    have h := hEq (2 * r + 1) (by omega)
    push_cast at h
    simpa [one_add_one_eq_two, two_zero] using h.symm
  have diagonal (n : ℕ) (hn : 0 < n) : coeff n (B ^ (n + 1)) = 0 := by
    by_cases h : n % 2 = 0
    · obtain ⟨r, rfl⟩ : ∃ r, n = 2 * r := ⟨n / 2, by omega⟩
      exact even_zero r (by omega)
    · obtain ⟨r, rfl⟩ : ∃ r, n = 2 * r + 1 := ⟨n / 2, by omega⟩
      rw [show 2 * r + 1 + 1 = (r + 1) * 2 by omega, pow_mul, sq_odd]
  let R := B - B ^ 2 - X
  -- Only the first nonzero residual coefficient can contribute in its degree.
  have factor (r : ℕ) : B ^ (2 * r + 1) = (B ^ (r + 1)) ^ 2 + X * (B ^ r) ^ 2 + R * (B ^ r) ^ 2 := by
    rw [show 2 * r + 1 = r * 2 + 1 by omega, pow_succ' B (r * 2), pow_mul, pow_succ' B r]
    dsimp only [R]
    ring
  have step (n : ℕ) (hn : 1 < n) (ih : ∀ i < n, coeff i R = 0) : coeff n R = 0 := by
    have hR (r : ℕ) : coeff n (R * (B ^ r) ^ 2) = coeff n R :=
      coeff_first ih (by simp [h0])
    by_cases h : n % 2 = 0
    · obtain ⟨r, rfl⟩ : ∃ r, n = 2 * r := ⟨n / 2, by omega⟩
      have hz := even_zero r (by omega)
      have hx : coeff (2 * r) (X * (B ^ r) ^ 2) = 0 := by
        rw [show 2 * r = (2 * (r - 1) + 1) + 1 by omega, coeff_succ_X_mul, sq_odd]
      rw [factor, map_add, map_add, sq_even, diagonal r (by omega), hx, hR, add_zero,
        zero_add] at hz
      exact hz
    · obtain ⟨r, rfl⟩ : ∃ r, n = 2 * r + 1 := ⟨n / 2, by omega⟩
      have hz := odd_zero r (by omega)
      rw [show 2 * r + 1 + 2 = 2 * (r + 1) + 1 by omega, factor, map_add, map_add, sq_odd,
        coeff_succ_X_mul, sq_even, diagonal r (by omega), hR, add_zero, zero_add] at hz
      exact hz
  have hR : R = 0 := by
    ext n
    rw [map_zero]
    induction n using Nat.strong_induction_on
    rename_i n ih
    rcases n with _ | _ | n
    · simp [R, coeff_zero_eq_constantCoeff_apply, h0]
    · simp [R, h1, coeff_X, coeff_sq_zmod2, show ¬Even (1 : ℕ) by decide]
    · exact step _ (by omega) ih
  simpa only [R, sub_sub, sub_eq_zero] using hR

private theorem coeff_power_two (B : Series) (h1 : coeff 1 B = 1) (hB : B = B ^ 2 + X) :
    ∀ n : ℕ, 0 < n → (coeff n B = 1 ↔ ∃ k : ℕ, n = 2 ^ k) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h : n = 1
    · subst n
      exact iff_of_true h1 ⟨0, rfl⟩
    have hc := congrArg (coeff n) hB
    rw [map_add, coeff_X, if_neg h, add_zero, coeff_sq_zmod2] at hc
    rw [hc, pow_two_iff h]
    by_cases he : Even n
    · rw [if_pos he, ih _ (by omega) (by omega)]
      simp [he]
    · simp [he]

end OMA.P_oeis_a396808

open PowerSeries OMA.P_oeis_a396808 in
theorem OMA.solution : type_of% @OMA.S_oeis_a396808.main := by
  intro A hA0 hA1 hEq
  let φ := PowerSeries.map (Int.castRingHom (ZMod 2))
  set B : PowerSeries (ZMod 2) := φ A
  have h0 : B.constantCoeff = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff, hA0, map_one]
  have h1 : coeff 1 B = 1 := by rw [coeff_map, hA1, map_one]
  have hmod (n : ℕ) (hn : 1 < n) :
      ((n + 1 : ℕ) : ZMod 2) * coeff n (B ^ (n + 1)) =
        (n : ZMod 2) * coeff n (B ^ (n + 2)) := by
    have h := congrArg (Int.castRingHom (ZMod 2)) (hEq n hn)
    simp only [map_mul, map_natCast, ← coeff_map, map_pow] at h
    exact h
  intro n hn
  rw [odd_iff_zmod2_eq_one]
  change coeff n B = 1 ↔ _
  exact coeff_power_two B h1 (quadratic B h0 h1 hmod) n hn
