import OMAStatements.S_oeis_a394431

namespace OMA.S_oeis_a394431

private theorem split {b n : ℕ} (hb : 1 < b) (hn : 0 < n) :
    ds b n = n%b + ds b (n/b) := by
  unfold ds
  rw [Nat.digits_def' hb hn, List.sum_cons]

-- For bases exceeding half of n, the two digits are 1 and n-b.
private theorem upper_base {b n : ℕ} (hb : 1 < b) (hle : b ≤ n) (hn : n < 2*b) :
    ds b n = 1+(n-b) := by
  have hq : n/b = 1 := Nat.div_eq_of_lt_le (by simpa using hle) (by simpa using hn)
  have h1 : ds b 1 = 1 := by simp [ds, Nat.digits_of_lt b 1 one_ne_zero hb]
  have hr := Nat.mod_add_div n b
  rw [hq, mul_one] at hr
  rw [split hb (by omega), hq,h1]
  omega

-- For bases at most half of n, the digit sum is strictly less than n/2.
private theorem lower_base {b n : ℕ} (hb : 1 < b) (hn : 8 < n) (hl : 2*b ≤ n) :
    2*ds b n < n := by
  let q := n/b
  let r := n%b
  have hparts : r+b*q=n := Nat.mod_add_div _ _
  have hr : r < b := Nat.mod_lt _ (by omega)
  have hq : 2 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr hl
  have hds : ds b n = r+ds b q := split hb (by omega)
  rw [hds]
  have hsmall : ds b q ≤ q := Nat.digit_sum_le _ _
  by_cases hb2 : b = 2
  · subst b
    have hstrict : ds 2 q < q := by
      rw [split (by decide : 1 < 2) (by omega)]
      have hs : ds 2 (q/2) ≤ q/2 := Nat.digit_sum_le _ _
      omega
    omega
  by_cases hb3 : b = 3
  · subst b
    have hq3 : 3 ≤ q := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
    omega
  have hb4 : 4 ≤ b := by omega
  have hprod : 2*q+b ≤ b*q := by nlinarith
  omega

end OMA.S_oeis_a394431

-- Golfed main theorem: the base n/2+1 gives digit sum 1 + (n - (n/2+1)); smaller bases give less.
open OMA.S_oeis_a394431 in
theorem OMA.solution : type_of% @OMA.S_oeis_a394431.main := fun n hn => by
  have hb := upper_base (b := n / 2 + 1) (n := n) (by omega) (by omega) (by omega)
  have below {c : ℕ} (hc : 1 < c) (h : c < n / 2 + 1) : ds c n < ds (n / 2 + 1) n := by
    have := lower_base hc hn (by omega)
    rw [hb]
    omega
  refine ⟨⟨by omega, by omega, fun c hc hcn => ?_⟩, fun c hc => not_lt.1 fun h => (below hc.1 h).not_ge (hc.2.2 (n / 2 + 1) (by omega) (by omega))⟩
  by_cases h : c < n / 2 + 1
  · exact (below hc h).le
  · rw [upper_base hc hcn.le (by omega), hb]
    omega
