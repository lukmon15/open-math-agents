import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R15
import Mathlib

-- Step Erdos1052.erdos_1052.R3.H2.R15.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R3.H2.R15
-- Credit: @Timochouk
-- Part 1: prod (1 + x_i) * (1 - sum x_i) <= 1 for x_i >= 0.  Distinct primes q >= 5 have distinct
-- j = q / 3 - 1 and q >= 3 j + 4, so sum 1 / q^e <= sum_j 1 / (3 j + 4)^2 <= 1/16 + 1/12 = 7/48 by
-- telescoping 1 / (3 j + 7)^2 <= 1 / ((3 j + 4) (3 j + 7)).  Hence the product is at most
-- 48 / 41 < 520 / 441.
-- Part 2: if c = |S| then the largest element of S is at least 6 c + 7 (the others are smaller,
-- at least 7 and 1 mod 6), so by induction prod_{p in S} (1 + 1/p) <= prod_{i < c} (1 + 1/(6 i + 7)),
-- and for c <= 7 this is at most (8/7)(14/13)(20/19)(26/25)(32/31)(38/37)(44/43) < 1764/1105.

namespace OMA.Timo1052EulerBounds

open Finset

lemma prod_mul_one_sub_sum_le (s : Finset ℕ) (x : ℕ → ℚ) (hx : ∀ i ∈ s, 0 ≤ x i) :
    (∏ i ∈ s, (1 + x i)) * (1 - ∑ i ∈ s, x i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    have hxa : 0 ≤ x a := hx a (mem_insert_self a s)
    have hrest : ∀ i ∈ s, 0 ≤ x i := fun i hi => hx i (mem_insert_of_mem hi)
    have hP : 0 ≤ ∏ i ∈ s, (1 + x i) := prod_nonneg fun i hi => by linarith [hrest i hi]
    have hT : 0 ≤ ∑ i ∈ s, x i := sum_nonneg hrest
    have h1 := ih hrest
    have h2 : 0 ≤ (∏ i ∈ s, (1 + x i)) * x a * (x a + ∑ i ∈ s, x i) :=
      mul_nonneg (mul_nonneg hP hxa) (add_nonneg hxa hT)
    have : (1 + x a) * (∏ i ∈ s, (1 + x i)) * (1 - (x a + ∑ i ∈ s, x i)) =
        (∏ i ∈ s, (1 + x i)) * (1 - ∑ i ∈ s, x i) -
          (∏ i ∈ s, (1 + x i)) * x a * (x a + ∑ i ∈ s, x i) := by ring
    rw [this]
    linarith

lemma telescope (M : ℕ) :
    (∑ j ∈ range (M + 1), (1 : ℚ) / ((3 * j + 4 : ℕ) : ℚ) ^ 2) +
      1 / (3 * ((3 * M + 4 : ℕ) : ℚ)) ≤ 7 / 48 := by
  induction M with
  | zero => norm_num
  | succ M ih =>
    rw [sum_range_succ]
    have hA : (0 : ℚ) < ((3 * M + 4 : ℕ) : ℚ) := by positivity
    have key : (1 : ℚ) / ((3 * (M + 1) + 4 : ℕ) : ℚ) ^ 2 +
        1 / (3 * ((3 * (M + 1) + 4 : ℕ) : ℚ)) ≤ 1 / (3 * ((3 * M + 4 : ℕ) : ℚ)) := by
      push_cast
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith [sq_nonneg ((M : ℚ))]
    linarith

lemma sum_range_le (N : ℕ) :
    ∑ j ∈ range N, (1 : ℚ) / ((3 * j + 4 : ℕ) : ℚ) ^ 2 ≤ 7 / 48 := by
  rcases N with _ | M
  · norm_num
  · have := telescope M
    have : (0 : ℚ) ≤ 1 / (3 * ((3 * M + 4 : ℕ) : ℚ)) := by positivity
    linarith

lemma part1 (R : Finset ℕ) (e : ℕ → ℕ) (hR : ∀ q ∈ R, q.Prime ∧ 5 ≤ q ∧ 2 ≤ e q) :
    ∏ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) ≤ 520 / 441 := by
  set x : ℕ → ℚ := fun q => 1 / ((q ^ e q : ℕ) : ℚ) with hxdef
  have hx0 : ∀ q ∈ R, 0 ≤ x q := fun q _ => by positivity
  -- each term is at most 1 / (3 j + 4)^2 with j = q / 3 - 1
  have hterm : ∀ q ∈ R, x q ≤ 1 / ((3 * (q / 3 - 1) + 4 : ℕ) : ℚ) ^ 2 := by
    intro q hq
    obtain ⟨hqp, hq5, he⟩ := hR q hq
    have hq3 : q % 3 ≠ 0 := by
      intro h
      have h3 : 3 ∣ q := Nat.dvd_of_mod_eq_zero h
      rcases (Nat.dvd_prime hqp).mp h3 with h | h <;> omega
    have hle : (3 * (q / 3 - 1) + 4) ^ 2 ≤ q ^ e q := by
      calc (3 * (q / 3 - 1) + 4) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ q ^ e q := Nat.pow_le_pow_right (by omega) he
    simp only [hxdef]
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast hle
  have hinj : Set.InjOn (fun q => q / 3 - 1) (R : Set ℕ) := by
    intro q hq q' hq' h
    simp only at h
    obtain ⟨hp, h5, -⟩ := hR q hq
    obtain ⟨hp', h5', -⟩ := hR q' hq'
    have o1 : q % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have o2 : q' % 2 = 1 := Nat.odd_iff.mp (hp'.odd_of_ne_two (by omega))
    have t1 : q % 3 ≠ 0 := by
      intro h0
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    have t2 : q' % 3 ≠ 0 := by
      intro h0
      rcases (Nat.dvd_prime hp').mp (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    omega
  have hsum : ∑ q ∈ R, x q ≤ 7 / 48 := by
    calc ∑ q ∈ R, x q ≤ ∑ q ∈ R, 1 / ((3 * (q / 3 - 1) + 4 : ℕ) : ℚ) ^ 2 := sum_le_sum hterm
      _ = ∑ j ∈ R.image (fun q => q / 3 - 1), 1 / ((3 * j + 4 : ℕ) : ℚ) ^ 2 :=
          by rw [Finset.sum_image hinj]
      _ ≤ ∑ j ∈ range ((R.image (fun q => q / 3 - 1)).sup id + 1),
            1 / ((3 * j + 4 : ℕ) : ℚ) ^ 2 := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro j hj
            exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hj))
          · intro _ _ _; positivity
      _ ≤ 7 / 48 := sum_range_le _
  have hmain := prod_mul_one_sub_sum_le R x hx0
  have hP : 0 ≤ ∏ q ∈ R, (1 + x q) := prod_nonneg fun q hq => by linarith [hx0 q hq]
  have h41 : (∏ q ∈ R, (1 + x q)) * (41 / 48) ≤ 1 := by
    calc (∏ q ∈ R, (1 + x q)) * (41 / 48) ≤ (∏ q ∈ R, (1 + x q)) * (1 - ∑ q ∈ R, x q) :=
          mul_le_mul_of_nonneg_left (by linarith) hP
      _ ≤ 1 := hmain
  show ∏ q ∈ R, (1 + x q) ≤ 520 / 441
  linarith

/-- `F c = ∏_{i < c} (1 + 1/(6 i + 7))`. -/
def F (c : ℕ) : ℚ := ∏ i ∈ range c, (1 + 1 / ((6 * i + 7 : ℕ) : ℚ))

lemma prod_le_F (S : Finset ℕ) (hS : ∀ p ∈ S, 7 ≤ p ∧ p % 6 = 1) :
    ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤ F S.card := by
  induction S using Finset.induction_on_max with
  | empty => simp [F]
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hs : ∀ p ∈ s, 7 ≤ p ∧ p % 6 = 1 := fun p hp => hS p (mem_insert_of_mem hp)
    obtain ⟨ha7, ha6⟩ := hS a (mem_insert_self a s)
    have hcard : s.card ≤ (a - 7) / 6 := by
      have := card_le_card_of_injOn (fun p => (p - 7) / 6) (t := range ((a - 7) / 6))
        (fun p hp => by
          obtain ⟨h7, h6⟩ := hs p hp
          have := hlt p hp
          simp only [coe_range, Set.mem_Iio]
          omega)
        (fun p hp q hq h => by
          simp only at h
          obtain ⟨h7, h6⟩ := hs p hp
          obtain ⟨h7', h6'⟩ := hs q hq
          omega)
      simpa using this
    rw [prod_insert ha, card_insert_of_notMem ha, F, prod_range_succ, mul_comm]
    have hstep : (1 : ℚ) + 1 / (a : ℚ) ≤ 1 + 1 / ((6 * s.card + 7 : ℕ) : ℚ) := by
      have : ((6 * s.card + 7 : ℕ) : ℚ) ≤ (a : ℚ) := by exact_mod_cast (by omega)
      have : 1 / (a : ℚ) ≤ 1 / ((6 * s.card + 7 : ℕ) : ℚ) :=
        one_div_le_one_div_of_le (by positivity) this
      linarith
    have hP : 0 ≤ ∏ p ∈ s, (1 + 1 / (p : ℚ)) := prod_nonneg fun p _ => by positivity
    calc (∏ p ∈ s, (1 + 1 / (p : ℚ))) * (1 + 1 / (a : ℚ))
        ≤ F s.card * (1 + 1 / ((6 * s.card + 7 : ℕ) : ℚ)) :=
          mul_le_mul (ih hs) hstep (by positivity) (by unfold F; positivity)
      _ = (∏ i ∈ range s.card, (1 + 1 / ((6 * i + 7 : ℕ) : ℚ))) *
            (1 + 1 / ((6 * s.card + 7 : ℕ) : ℚ)) := rfl

lemma part2 (S : Finset ℕ) (hS : ∀ p ∈ S, 7 ≤ p ∧ p % 6 = 1)
    (h : (1764 / 1105 : ℚ) ≤ ∏ p ∈ S, (1 + 1 / (p : ℚ))) : 8 ≤ S.card := by
  by_contra hc
  have hle := (prod_le_F S hS).trans' h
  have : S.card ≤ 7 := by omega
  interval_cases hcS : S.card <;> norm_num [F, prod_range_succ] at hle

end OMA.Timo1052EulerBounds

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R15.H1 :=
  ⟨OMA.Timo1052EulerBounds.part1, OMA.Timo1052EulerBounds.part2⟩

-- Re-run after the reduction merged upstream.

-- Re-run after the reduction merged upstream.
