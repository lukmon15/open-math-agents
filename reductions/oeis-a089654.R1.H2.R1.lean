import OMAReductions.R_oeis_a089654_R1

-- Reduction oeis-a089654.R1.H2.R1 of step oeis-a089654.R1.H2
-- Credit: @muhuuh

/-!
Write `N = 2n + 1`. Since 2 is a primitive root modulo 11 and modulo 13, the powers
`2, 4, …, 2^10` cover every nonzero class modulo 11 and `2, 4, …, 2^12` every nonzero class
modulo 13. For `n ≥ 2055` we have `N > 2^12 + 13`, so if `11 ∤ N` (or `13 ∤ N`) some row
`N - 2^k` with `k ≤ 12` is a multiple of 11 (or 13) larger than it, hence not prime.
So a large all-prime row has `11 ∣ N` and `13 ∣ N` (together with `15 ∣ N`: `2145 ∣ N`).
Left: the finite range `19 ≤ n ≤ 2054` (H1) and the large case with these extra
divisibilities (H2).
-/

namespace OMA.R_oeis_a089654_R1_H2_R1

open OMA.S_oeis_a089654

/-- The finite range of the step. -/
def H1 : Prop := ∀ n : ℕ, 19 ≤ n → n ≤ 2054 → RowAllPrime n → (2 * n + 1) % 15 = 0 →
    ((2 * n + 1) % 7 = 3 ∨ (2 * n + 1) % 7 = 5 ∨ (2 * n + 1) % 7 = 6) → n = 22 ∨ n = 37

/-- No large all-prime row in these classes, with `11 ∣ 2n + 1` and `13 ∣ 2n + 1`. -/
def H2 : Prop := ∀ n : ℕ, 2055 ≤ n → RowAllPrime n → (2 * n + 1) % 15 = 0 →
    ((2 * n + 1) % 7 = 3 ∨ (2 * n + 1) % 7 = 5 ∨ (2 * n + 1) % 7 = 6) →
    (2 * n + 1) % 11 = 0 → (2 * n + 1) % 13 = 0 → False

theorem np' {m d : ℕ} (hd : m % d = 0) (h1 : 1 < d) (hlt : d < m) : ¬ m.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hd) with h | h <;> omega

theorem mod11 {n : ℕ} (hn : 2055 ≤ n) (h : RowAllPrime n) : (2 * n + 1) % 11 = 0 := by
  have r1 := h 1 (by norm_num) (by norm_num; omega)
  have r2 := h 2 (by norm_num) (by norm_num; omega)
  have r3 := h 3 (by norm_num) (by norm_num; omega)
  have r4 := h 4 (by norm_num) (by norm_num; omega)
  have r5 := h 5 (by norm_num) (by norm_num; omega)
  have r6 := h 6 (by norm_num) (by norm_num; omega)
  have r7 := h 7 (by norm_num) (by norm_num; omega)
  have r8 := h 8 (by norm_num) (by norm_num; omega)
  have r9 := h 9 (by norm_num) (by norm_num; omega)
  have r10 := h 10 (by norm_num) (by norm_num; omega)
  norm_num at r1 r2 r3 r4 r5 r6 r7 r8 r9 r10
  by_contra hc
  have : (2 * n + 1) % 11 = 1 ∨ (2 * n + 1) % 11 = 2 ∨ (2 * n + 1) % 11 = 3 ∨
      (2 * n + 1) % 11 = 4 ∨ (2 * n + 1) % 11 = 5 ∨ (2 * n + 1) % 11 = 6 ∨
      (2 * n + 1) % 11 = 7 ∨ (2 * n + 1) % 11 = 8 ∨ (2 * n + 1) % 11 = 9 ∨
      (2 * n + 1) % 11 = 10 := by omega
  rcases this with h' | h' | h' | h' | h' | h' | h' | h' | h' | h'
  · exact np' (d := 11) (by omega) (by norm_num) (by omega) r10
  · exact np' (d := 11) (by omega) (by norm_num) (by omega) r1
  · exact np' (d := 11) (by omega) (by norm_num) (by omega) r8
  · exact np' (d := 11) (by omega) (by norm_num) (by omega) r2
  · exact np' (d := 11) (by omega) (by norm_num) (by omega) r4
  · exact np' (d := 11) (by omega) (by norm_num) (by omega) r9
  · exact np' (d := 11) (by omega) (by norm_num) (by omega) r7
  · exact np' (d := 11) (by omega) (by norm_num) (by omega) r3
  · exact np' (d := 11) (by omega) (by norm_num) (by omega) r6
  · exact np' (d := 11) (by omega) (by norm_num) (by omega) r5

theorem mod13 {n : ℕ} (hn : 2055 ≤ n) (h : RowAllPrime n) : (2 * n + 1) % 13 = 0 := by
  have r1 := h 1 (by norm_num) (by norm_num; omega)
  have r2 := h 2 (by norm_num) (by norm_num; omega)
  have r3 := h 3 (by norm_num) (by norm_num; omega)
  have r4 := h 4 (by norm_num) (by norm_num; omega)
  have r5 := h 5 (by norm_num) (by norm_num; omega)
  have r6 := h 6 (by norm_num) (by norm_num; omega)
  have r7 := h 7 (by norm_num) (by norm_num; omega)
  have r8 := h 8 (by norm_num) (by norm_num; omega)
  have r9 := h 9 (by norm_num) (by norm_num; omega)
  have r10 := h 10 (by norm_num) (by norm_num; omega)
  have r11 := h 11 (by norm_num) (by norm_num; omega)
  have r12 := h 12 (by norm_num) (by norm_num; omega)
  norm_num at r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12
  by_contra hc
  have : (2 * n + 1) % 13 = 1 ∨ (2 * n + 1) % 13 = 2 ∨ (2 * n + 1) % 13 = 3 ∨
      (2 * n + 1) % 13 = 4 ∨ (2 * n + 1) % 13 = 5 ∨ (2 * n + 1) % 13 = 6 ∨
      (2 * n + 1) % 13 = 7 ∨ (2 * n + 1) % 13 = 8 ∨ (2 * n + 1) % 13 = 9 ∨
      (2 * n + 1) % 13 = 10 ∨ (2 * n + 1) % 13 = 11 ∨ (2 * n + 1) % 13 = 12 := by omega
  rcases this with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h'
  · exact np' (d := 13) (by omega) (by norm_num) (by omega) r12
  · exact np' (d := 13) (by omega) (by norm_num) (by omega) r1
  · exact np' (d := 13) (by omega) (by norm_num) (by omega) r4
  · exact np' (d := 13) (by omega) (by norm_num) (by omega) r2
  · exact np' (d := 13) (by omega) (by norm_num) (by omega) r9
  · exact np' (d := 13) (by omega) (by norm_num) (by omega) r5
  · exact np' (d := 13) (by omega) (by norm_num) (by omega) r11
  · exact np' (d := 13) (by omega) (by norm_num) (by omega) r3
  · exact np' (d := 13) (by omega) (by norm_num) (by omega) r8
  · exact np' (d := 13) (by omega) (by norm_num) (by omega) r10
  · exact np' (d := 13) (by omega) (by norm_num) (by omega) r7
  · exact np' (d := 13) (by omega) (by norm_num) (by omega) r6

theorem main : H1 → H2 → OMA.R_oeis_a089654_R1.H2 := by
  intro h1 h2 n hn hrow h15 h7
  by_cases hs : n ≤ 2054
  · exact h1 n hn hs hrow h15 h7
  · push_neg at hs
    exact (h2 n hs hrow h15 h7 (mod11 hs hrow) (mod13 hs hrow)).elim

end OMA.R_oeis_a089654_R1_H2_R1
