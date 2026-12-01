import OMAReductions.R_arxiv_1801_04770_R2
import Mathlib

-- Reduction arxiv-1801.04770.R2.H3.R1 of step arxiv-1801.04770.R2.H3
-- Credit: @Mob1K7105

namespace OMA.R_arxiv_1801_04770_R2_H3_R1

private lemma oddSquareModEight {u : ℕ} (hu : Odd u) : u ^ 2 % 8 = 1 := by
  have hpar : (u % 8) % 2 = 1 := by have := Nat.odd_iff.mp hu; omega
  have hlt : u % 8 < 8 := Nat.mod_lt _ (by decide)
  rw [Nat.pow_mod]
  interval_cases hu8 : u % 8 <;> omega

private lemma oddPowerModEight {a p : ℕ} (ha : Odd a) (hp : Odd p) :
    a ^ p % 8 = a % 8 := by
  obtain ⟨j, rfl⟩ := hp
  have hsq : a ^ 2 ≡ 1 [MOD 8] := oddSquareModEight ha
  have h := (Nat.ModEq.refl a).mul (hsq.pow j)
  rw [pow_succ', pow_mul]
  change a * (a ^ 2) ^ j ≡ a [MOD 8]
  simpa only [one_pow, mul_one] using h

private lemma evenBase {d u a p : ℕ} (hp : 2 ≤ p) (ha : Even a)
    (h : d * u ^ 2 + 2 = a ^ p) : Even d ∧ Odd u := by
  have h4 : 4 ∣ d * u ^ 2 + 2 := by
    rw [h]
    exact (pow_dvd_pow 2 hp).trans (pow_dvd_pow_of_dvd (even_iff_two_dvd.mp ha) p)
  have hu : Odd u := by
    by_contra hn
    have hU : Even u := (Nat.even_or_odd u).resolve_right hn
    have hu4 : 4 ∣ u ^ 2 := pow_dvd_pow_of_dvd (even_iff_two_dvd.mp hU) 2
    have hdu4 : 4 ∣ d * u ^ 2 := dvd_mul_of_dvd_right hu4 d
    exact (by decide : ¬ 4 ∣ (2 : ℕ)) ((Nat.dvd_add_iff_right hdu4).mpr h4)
  have hprod : 2 ∣ d * u ^ 2 :=
    (Nat.dvd_add_iff_left (dvd_refl 2)).mpr ((by decide : 2 ∣ (4 : ℕ)).trans h4)
  rcases Nat.prime_two.dvd_mul.mp hprod with hd | hU
  · exact ⟨even_iff_two_dvd.mpr hd, hu⟩
  · have hm := Nat.dvd_iff_mod_eq_zero.mp hU
    rw [Nat.pow_mod, Nat.odd_iff.mp hu] at hm
    norm_num at hm

private lemma oddBase {d u a p : ℕ} (ha : Odd a) (h : d * u ^ 2 + 2 = a ^ p) :
    Odd d ∧ Odd u := by
  have hh := Nat.odd_iff.mp (ha.pow (n := p))
  rw [← h] at hh
  have hprod : (d * u ^ 2) % 2 = 1 := by omega
  rw [Nat.mul_mod, Nat.pow_mod u 2 2] at hprod
  constructor <;> rw [Nat.odd_iff] <;> by_contra! hn
  · have hz : d % 2 = 0 := by omega
    simp [hz] at hprod
  · have hz : u % 2 = 0 := by omega
    simp [hz] at hprod

private lemma baseGcdDvd {d u a p R c : ℕ} (hp : p ≠ 0)
    (h : d * u ^ 2 + c = R * a ^ p) : a.gcd (d * u) ∣ c := by
  have hl : a.gcd (d * u) ∣ d * u ^ 2 :=
    (Nat.gcd_dvd_right a (d * u)).trans ⟨u, by ring⟩
  have hr : a.gcd (d * u) ∣ R * a ^ p :=
    dvd_mul_of_dvd_right (dvd_pow (Nat.gcd_dvd_left a (d * u)) hp) R
  rw [← h] at hr
  exact (Nat.dvd_add_iff_right hl).mpr hr

private lemma oddTwistData {d u a p : ℕ} (hp : Nat.Prime p) (hl : 7 ≤ p)
    (ha : Odd a) (h : d * u ^ 2 + 2 = a ^ p) :
    Odd u ∧ a % 8 = (d + 2) % 8 ∧ a.Coprime (d * u) := by
  have hu := (oddBase ha h).2
  have hm := Nat.mul_mod d (u ^ 2) 8
  rw [oddSquareModEight hu, Nat.mul_one, Nat.mod_mod] at hm
  have hpow := oddPowerModEight ha (hp.odd_of_ne_two (by omega))
  have hsum := congrArg (fun n : ℕ => n % 8) h
  rw [Nat.add_mod, hm, hpow] at hsum
  refine ⟨hu, ?_, ?_⟩
  · rw [Nat.add_mod]
    exact hsum.symm
  · apply Nat.coprime_iff_gcd_eq_one.mpr
    have hg := baseGcdDvd (by omega : p ≠ 0) (by simpa using h : d * u ^ 2 + 2 = 1 * a ^ p)
    rcases (Nat.dvd_prime Nat.prime_two).mp hg with hg1 | hg2
    · exact hg1
    · have hg3 := Nat.gcd_dvd_left a (d * u)
      rw [hg2, Nat.dvd_iff_mod_eq_zero] at hg3
      have := Nat.odd_iff.mp ha
      omega

-- Dividing the equation for an even base by two yields the normalized twist.
private lemma evenTwistData {d u a p : ℕ} (hl : 7 ≤ p)
    (h : (2 * d) * u ^ 2 + 2 = (2 * a) ^ p) :
    d * u ^ 2 + 1 = 2 ^ (p - 1) * a ^ p ∧
      Odd u ∧ d % 8 = 7 ∧ a.Coprime (d * u) := by
  have hu := (evenBase (by omega) (even_iff_two_dvd.mpr (dvd_mul_right 2 a)) h).2
  have hp : 2 ^ p = 2 * 2 ^ (p - 1) := by
    conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
  rw [mul_pow, hp] at h
  have heq : d * u ^ 2 + 1 = 2 ^ (p - 1) * a ^ p := by
    calc
      d * u ^ 2 + 1 = ((2 * d) * u ^ 2 + 2) / 2 := by
        rw [show (2 * d) * u ^ 2 + 2 = (d * u ^ 2 + 1) * 2 by ring]
        simp
      _ = 2 ^ (p - 1) * a ^ p := by
        rw [h, show 2 * 2 ^ (p - 1) * a ^ p = (2 ^ (p - 1) * a ^ p) * 2 by ring]
        simp
  have h8 : 8 ∣ d * u ^ 2 + 1 := by
    rw [heq]
    exact (pow_dvd_pow 2 (by omega : 3 ≤ p - 1)).trans (dvd_mul_right _ _)
  have hm := Nat.mul_mod d (u ^ 2) 8
  rw [oddSquareModEight hu, Nat.mul_one, Nat.mod_mod] at hm
  have h8m := Nat.dvd_iff_mod_eq_zero.mp h8
  have hg := baseGcdDvd (by omega : p ≠ 0) heq
  refine ⟨heq, hu, ?_, Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp hg)⟩
  omega

private lemma baseParity {d u a p : ℕ} (hl : 7 ≤ p)
    (h : d * u ^ 2 + 2 = a ^ p) : a % 2 = d % 2 := by
  rcases Nat.even_or_odd a with ha | ha
  · exact (Nat.even_iff.mp ha).trans (Nat.even_iff.mp (evenBase (by omega) ha h).1).symm
  · exact (Nat.odd_iff.mp ha).trans (Nat.odd_iff.mp (oddBase ha h).1).symm

/-- Odd twists give two primitive representations with the same base residue modulo eight. -/
def H1 : Prop := ∀ d p a b u v : ℕ,
  Squarefree d → Odd d → Nat.Prime p → 7 ≤ p → 2 < a → 2 < b → Odd u → Odd v →
  a % 8 = (d + 2) % 8 → b % 8 = (d + 2) % 8 →
  a.Coprime (d * u) → b.Coprime (d * v) →
  d * u ^ 2 + 2 = a ^ p → d * v ^ 2 + 2 = b ^ p → a = b

/-- Even twists give primitive solutions after halving both the twist and the bases. -/
def H2 : Prop := ∀ d p a b u v : ℕ,
  Squarefree (2 * d) → d % 8 = 7 → Nat.Prime p → 7 ≤ p → 1 < a → 1 < b → Odd u → Odd v →
  a.Coprime (d * u) → b.Coprime (d * v) →
  d * u ^ 2 + 1 = 2 ^ (p - 1) * a ^ p → d * v ^ 2 + 1 = 2 ^ (p - 1) * b ^ p → a = b

theorem main : H1 → H2 → OMA.R_arxiv_1801_04770_R2.H3 := by
  intro h1 h2 d p a b u v hd hp hpl ha hb hA hB
  have hparA := baseParity hpl hA
  have hparB := baseParity hpl hB
  rcases Nat.even_or_odd d with hde | hdo
  · have hae : Even a := Nat.even_iff.mpr (hparA.trans (Nat.even_iff.mp hde))
    have hbe : Even b := Nat.even_iff.mpr (hparB.trans (Nat.even_iff.mp hde))
    obtain ⟨D, rfl⟩ := even_iff_two_dvd.mp hde
    obtain ⟨A, rfl⟩ := even_iff_two_dvd.mp hae
    obtain ⟨B, rfl⟩ := even_iff_two_dvd.mp hbe
    obtain ⟨heqA, hu, hD, hcopA⟩ := evenTwistData hpl hA
    obtain ⟨heqB, hv, _, hcopB⟩ := evenTwistData hpl hB
    have hab := h2 D p A B u v hd hD hp hpl (by omega) (by omega) hu hv hcopA hcopB heqA heqB
    simpa [hab]
  · have hao : Odd a := Nat.odd_iff.mpr (hparA.trans (Nat.odd_iff.mp hdo))
    have hbo : Odd b := Nat.odd_iff.mpr (hparB.trans (Nat.odd_iff.mp hdo))
    obtain ⟨hu, hmodA, hcopA⟩ := oddTwistData hp hpl hao hA
    obtain ⟨hv, hmodB, hcopB⟩ := oddTwistData hp hpl hbo hB
    exact h1 d p a b u v hd hdo hp hpl ha hb hu hv hmodA hmodB hcopA hcopB hA hB

end OMA.R_arxiv_1801_04770_R2_H3_R1
