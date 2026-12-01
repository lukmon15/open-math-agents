import OMAStatements.S_mo_181683
import Mathlib

/-! MathOverflow 181683 (https://mathoverflow.net/questions/181683): a search by defect.
The conjecture remains open. In the critical cone write d=r−s, h=3s−2r.
A second-order division of d⁴−1 by 4r²s yields the strict quadratic bound
2d<11h², so each positive defect needs only a finite interval of gaps, and
both coordinates are drawn from explicit divisor classes. This differs from
the prime-factor split R1. Reduction by @AndrewG179 (OpenAI assistant).
-/

namespace OMA.R_mo_181683_R2

/-- Remaining finite search for each defect: there is no nontrivial gap in the
quadratically bounded interval surviving both divisor filters and the quartic test. -/
def H1 : Prop := ∀ h d : ℤ, 1 ≤ h → h ≤ 2048 → 2 ≤ d → 2*d < 11*h^2 →
    3*d+h ∣ h^4-81 → 2*d+h ∣ h^4-16 →
    ¬ (4*(3*d+h)^2*(2*d+h) ∣ d^4-1)

/-- Unbounded defect tail remaining after the finite divisor sieve of H1. -/
def H2 : Prop := ∀ h d : ℤ, 2048 < h → 2 ≤ d → 2*d < 11*h^2 →
    3*d+h ∣ h^4-81 → 2*d+h ∣ h^4-16 →
    ¬ (4*(3*d+h)^2*(2*d+h) ∣ d^4-1)

/-- With the cone defect `3*s-2*r` fixed, both coordinates are divisors of
constants depending on that defect. No coprimality or sign hypothesis. -/
theorem defect_divisors (r s : ℤ) (h : 4*r^2*s ∣ (r-s)^4-1) :
    r ∣ (3*s-2*r)^4-81 ∧ s ∣ (3*s-2*r)^4-16 := by
  obtain ⟨k, hk⟩ := h
  constructor
  · refine ⟨324*r*s*k + r^3-12*r^2*(r-s)+54*r*(r-s)^2-108*(r-s)^3, ?_⟩
    linear_combination 81 * hk
  · refine ⟨64*r^2*k + s^3-8*s^2*(r-s)+24*s*(r-s)^2-32*(r-s)^3, ?_⟩
    linear_combination 16 * hk

/-- For a counterexample in the bad cone write `r=3*d+h`, `s=2*d+h`.
The integer `e=7*h-6*d+432*c` bounds d in terms of h, without a search. -/
theorem quadratic_bound (d h c : ℤ) (hd : 2 ≤ d) (hh : 1 ≤ h)
    (heq : d ^ 4 - 1 = 4 * (3*d+h)^2 * (2*d+h) * c) : 2*d < 11*h^2 := by
  let R : ℤ := 2 * (3*d+h)^2 * (2*d+h)
  let e : ℤ := 7*h-6*d+432*c
  have hd0 : 0 < d := by omega
  have hh0 : 0 < h := by omega
  have hR : 0 < R := by dsimp [R]; positivity
  have he : e*R = 198*h^2*d^2 + 100*h^3*d + 14*h^4 - 216 := by
    dsimp [e,R]
    linear_combination -216 * heq
  have hhd : 2 ≤ h*d := by nlinarith [mul_nonneg (sub_nonneg.mpr hh) (le_of_lt hd0)]
  have hpos : 0 < e * R := by
    rw [he]
    have hu : 4 ≤ (h*d)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hhd) (show 0 ≤ h*d+2 by positivity)]
    nlinarith [show 0 ≤ h^3*d by positivity, show 0 ≤ h^4 by positivity]
  have he1 : 1 ≤ e := by by_contra! h; exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (by omega : e ≤ 0) hR.le)) hpos
  have hp : 2*d*(e*R) < 11*h^2*R := by
    rw [he]; dsimp [R]
    nlinarith [show 0 < h^3*d^2 by positivity, show 0 < h^4*d by positivity, show 0 < h^5 by positivity]
  have hle := mul_le_mul_of_nonneg_right he1 hR.le
  have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2*d)
  by_contra! bad
  have hb := mul_le_mul_of_nonneg_right bad hR.le
  nlinarith only [hb, hp, hmul]


theorem main : H1 → H2 → type_of% @OMA.S_mo_181683.main := by
  intro H K r s hs hsr hc hd
  by_cases h₁ : r - s = 1
  · exact Or.inl h₁
  right
  by_contra! hn
  let D := r - s
  have hD : 2 ≤ D := by dsimp [D]; omega
  have hstrict : 2*r < 3*s := by
    by_contra! hbad
    have hR : r = D*3 := by dsimp [D]; omega
    have hS : s = D*2 := by dsimp [D]; omega
    have ha : D ∣ r := ⟨3,hR⟩
    have hb : D ∣ s := ⟨2,hS⟩
    have he := Nat.dvd_gcd ha hb
    rw [show r.gcd s = 1 from hc] at he
    have := Nat.le_of_dvd (by decide : 0 < 1) he
    omega
  let d : ℤ := (r : ℤ) - s
  let h : ℤ := 3*(s : ℤ)-2*r
  have dh : 2 ≤ d := by dsimp [d]; omega
  have hh : 1 ≤ h := by dsimp [h]; omega
  have er : 3*d+h = r := by dsimp [h,d]; ring
  have es : 2*d+h = s := by dsimp [h,d]; ring
  have hdiv : 4*(3*d+h)^2*(2*d+h) ∣ d^4-1 := by rw [er,es]; exact hd
  obtain ⟨c,heq⟩ := hdiv
  have bd := quadratic_bound d h c dh hh heq
  obtain ⟨fr,fs⟩ := defect_divisors (r : ℤ) s hd
  have fr' : 3*d+h ∣ h^4-81 := by rw [er]; exact fr
  have fs' : 2*d+h ∣ h^4-16 := by rw [es]; exact fs
  rcases le_or_gt h 2048 with hsmall | hlarge
  · exact H h d hh hsmall dh bd fr' fs' ⟨c,heq⟩
  · exact K h d hlarge dh bd fr' fs' ⟨c,heq⟩

end OMA.R_mo_181683_R2
