import OMAReductions.R_oeis_a272617_R1

/-!
Modulo 11, adding matching outer blocks with an odd digit width negates the old
value. With an even width it adds twice the new index. Summing over complete
decimal width blocks yields explicit residues and eliminates both families of
indices for which the residue is zero.
-/

namespace ConcatPalindromeModEleven

open OMA.S_oeis_a272617

private def width (n : ℕ) : ℕ := (Nat.digits 10 n).length

private def block (n : ℕ) : List ℕ :=
  (List.range n).reverse.map (· + 1) ++ (List.range n).map (· + 1)

lemma block_succ (n : ℕ) : block (n + 1) = (n + 1) :: (block n ++ [n + 1]) := by
  simp [block, List.range_succ, List.reverse_append]

lemma fold_add_start (l : List ℕ) (x y : ℕ) :
    l.foldl (fun acc m => acc * 10 ^ width m + m) (x + y) =
      x * 10 ^ (l.map width).sum + l.foldl (fun acc m => acc * 10 ^ width m + m) y := by
  induction l generalizing x y with
  | nil => simp
  | cons m l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, pow_add]
    rw [show (x + y) * 10 ^ width m + m = x * 10 ^ width m + (y * 10 ^ width m + m) by ring,
      ih, mul_assoc]

lemma sum_block (n : ℕ) : (block n |>.map width).sum = 2 *
    (((List.range n).map (· + 1)).map width).sum := by
  simp [block, List.map_reverse, two_mul]

lemma value_succ (n : ℕ) :
    a (n + 1) = (n + 1) * 10 ^ ((block n |>.map width).sum + width (n + 1)) +
      a n * 10 ^ width (n + 1) + (n + 1) := by
  change ((block (n + 1)).foldl (fun acc m => acc * 10 ^ width m + m) 0) = _
  rw [block_succ, List.foldl_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [zero_mul, zero_add]
  rw [show n + 1 = (n + 1) + 0 by omega, fold_add_start, pow_add]
  change ((n + 1 + 0) * 10 ^ (List.map width (block n)).sum + a n) *
    10 ^ width (n + 1 + 0) + (n + 1 + 0) = _
  simp only [Nat.add_zero]
  ring

lemma zmod_succ (n : ℕ) : (a (n + 1) : ZMod 11) =
    (-1 : ZMod 11) ^ width (n + 1) * ((a n : ZMod 11) + (n + 1 : ℕ)) +
      (n + 1 : ℕ) := by
  rw [value_succ, sum_block]
  push_cast
  have hten : (10 : ZMod 11) = -1 := by decide
  rw [hten, pow_add, pow_mul]
  have hs : (-1 : ZMod 11) ^ (2 : ℕ) = 1 := by norm_num
  simp only [hs, one_pow, one_mul]
  ring

lemma zmod_succ_even (n : ℕ) (even : Even (width (n + 1))) :
    (a (n + 1) : ZMod 11) = (a n : ZMod 11) + 2 * (n + 1 : ℕ) := by
  rw [zmod_succ, even.neg_one_pow]
  ring

lemma zmod_succ_odd (n : ℕ) (odd : Odd (width (n + 1))) :
    (a (n + 1) : ZMod 11) = -(a n : ZMod 11) := by
  rw [zmod_succ, odd.neg_one_pow]
  ring

private def endOf (k : ℕ) : ℕ := 10 ^ k - 1

lemma width_eq {n d : ℕ} (hd : 0 < d) (lo : endOf (d - 1) < n) (hi : n ≤ endOf d) :
    width n = d := by
  simp only [endOf] at lo hi
  have hp (k : ℕ) : 0 < 10 ^ k := by positivity
  have hlo : 10 ^ (d - 1) ≤ n := by have := hp (d - 1); omega
  have hhi : n < 10 ^ d := by have := hp d; omega
  have hl := (Nat.lt_digits_length_iff (by decide : 1 < 10) n).2 hlo
  have hu := (Nat.digits_length_le_iff (by decide : 1 < 10) n).2 hhi
  dsimp only [width]
  omega

lemma even_block (m k d : ℕ) (even : Even d)
    (same : ∀ j, m < j → j ≤ m + k → width j = d) :
    (a (m + k) : ZMod 11) = (a m : ZMod 11) +
      (m + k : ℕ) * ((m + k : ℕ) + (1 : ZMod 11)) - (m : ZMod 11) * (m + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, zmod_succ_even (m + k), ih]
    · push_cast; ring
    · intro j lo hi
      exact same j lo (by omega)
    · rw [same (m + k + 1) (by omega) (by omega)]
      exact even

lemma odd_block (m k d : ℕ) (odd : Odd d)
    (same : ∀ j, m < j → j ≤ m + k → width j = d) :
    (a (m + k) : ZMod 11) = (-1 : ZMod 11) ^ k * (a m : ZMod 11) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, zmod_succ_odd (m + k), ih]
    · rw [pow_succ]; ring
    · intro j lo hi
      exact same j lo (by omega)
    · rw [same (m + k + 1) (by omega) (by omega)]
      exact odd

lemma endOf_cast (k : ℕ) : (endOf k : ZMod 11) = (-1 : ZMod 11) ^ k - 1 := by
  have hten : (10 : ZMod 11) = -1 := by decide
  rw [endOf, Nat.cast_sub (Nat.one_le_pow _ _ (by decide)), Nat.cast_one, Nat.cast_pow]
  change (10 : ZMod 11) ^ k - 1 = _
  rw [hten]

lemma endOf_step (k : ℕ) : endOf k + 9 * 10 ^ k = endOf (k + 1) := by
  unfold endOf
  rw [pow_succ]
  have : 0 < 10 ^ k := by positivity
  omega

lemma endpoint (k : ℕ) : (a (endOf k) : ZMod 11) = -((2 * (k / 2) : ℕ) : ZMod 11) := by
  induction k with
  | zero => simp [endOf, a, concatDigits]
  | succ k ih =>
    have same : ∀ j, endOf k < j → j ≤ endOf k + 9 * 10 ^ k → width j = k + 1 := by
      intro j lo hi
      exact width_eq (d := k + 1) (by omega) (by simpa using lo) (endOf_step k ▸ hi)
    rcases Nat.even_or_odd k with even | odd
    · have odd' : Odd (k + 1) := even.add_one
      have h := odd_block (endOf k) (9 * 10 ^ k) (k + 1) odd' same
      rw [endOf_step, ih] at h
      have div : (k + 1) / 2 = k / 2 := by obtain ⟨x, hx⟩ := even; omega
      rw [div, h]
      cases k with
      | zero => simp
      | succ k =>
        have e : Even (9 * 10 ^ (k + 1)) := by
          use 45 * 10 ^ k
          rw [pow_succ]
          ring
        rw [e.neg_one_pow, one_mul]
    · have even' : Even (k + 1) := odd.add_one
      have h := even_block (endOf k) (9 * 10 ^ k) (k + 1) even' same
      rw [endOf_step, ih, endOf_cast, endOf_cast, even'.neg_one_pow, odd.neg_one_pow] at h
      have div : (k + 1) / 2 = k / 2 + 1 := by obtain ⟨x, hx⟩ := odd; omega
      rw [div, h]
      push_cast
      ring

lemma in_even_width {n d : ℕ} (hd : 0 < d) (lo : endOf (d - 1) < n) (hi : n ≤ endOf d)
    (even : Even d) :
    (a n : ZMod 11) = (n : ZMod 11) * (n + 1) - (d : ZMod 11) := by
  let m := endOf (d - 1)
  have e : m + (n - m) = n := by dsimp [m]; omega
  have same : ∀ j, m < j → j ≤ m + (n - m) → width j = d := by
    intro j hj hle
    rw [e] at hle
    exact width_eq hd hj (hle.trans hi)
  have h := even_block m (n - m) d even same
  rw [e] at h
  have odd : Odd (d - 1) := by obtain ⟨x, hx⟩ := even; exact ⟨x - 1, by omega⟩
  have hsub : 1 ≤ d := hd
  have hdouble : 2 * ((d - 1) / 2) = d - 2 := by obtain ⟨x, hx⟩ := even; omega
  have hsub2 : 2 ≤ d := by obtain ⟨x, hx⟩ := even; omega
  rw [h]
  dsimp [m]
  rw [endpoint, endOf_cast, odd.neg_one_pow, hdouble, Nat.cast_sub hsub2]
  push_cast
  ring

lemma in_odd_width {n d : ℕ} (hd : 0 < d) (lo : endOf (d - 1) < n) (hi : n ≤ endOf d)
    (odd : Odd d) :
    (a n : ZMod 11) = (-1 : ZMod 11) ^ (n - endOf (d - 1)) * -((d - 1 : ℕ) : ZMod 11) := by
  let m := endOf (d - 1)
  have e : m + (n - m) = n := by dsimp [m]; omega
  have same : ∀ j, m < j → j ≤ m + (n - m) → width j = d := by
    intro j hj hle
    rw [e] at hle
    exact width_eq hd hj (hle.trans hi)
  have h := odd_block m (n - m) d odd same
  rw [e] at h
  rw [h]
  dsimp [m]
  have hdouble : 2 * ((d - 1) / 2) = d - 1 := by obtain ⟨x, hx⟩ := odd; omega
  rw [endpoint, hdouble]

lemma width_bounds {n : ℕ} (hn : 0 < n) :
    0 < width n ∧ endOf (width n - 1) < n ∧ n ≤ endOf (width n) := by
  have wpos : 0 < width n := by
    change 0 < (Nat.digits 10 n).length
    exact List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))
  have hlo := (Nat.lt_digits_length_iff (by decide : 1 < 10) n).mp
    (show width n - 1 < width n by omega)
  have hhi := Nat.lt_base_pow_length_digits (m := n) (by decide : 1 < 10)
  have ht : 0 < 10 ^ (width n - 1) := by positivity
  change n < 10 ^ width n at hhi
  exact ⟨wpos, by unfold endOf; omega, by unfold endOf; omega⟩

lemma prime_excludes_eleven {n : ℕ} (hn : 1000 ≤ n) (prime : (a n).Prime) :
    (a n : ZMod 11) ≠ 0 := by
  intro hz
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨x, d, _, _, eq⟩ := OMA.R_oeis_a272617_R1.a_succ k
  have hlarge : 11 < a (k + 1) := by omega
  have dvd := (ZMod.natCast_eq_zero_iff (a (k + 1)) 11).mp hz
  rcases prime.eq_one_or_self_of_dvd 11 dvd with h | h <;> omega

lemma prime_even_width {n : ℕ} (hn : 1000 ≤ n) (even : Even (width n)) (prime : (a n).Prime) :
    (n : ZMod 11) * (n + 1) ≠ (width n : ZMod 11) := by
  obtain ⟨hp, hl, hh⟩ := width_bounds (show 0 < n by omega)
  rw [← sub_ne_zero, ← in_even_width hp hl hh even]
  exact prime_excludes_eleven hn prime

lemma prime_odd_width {n : ℕ} (hn : 1000 ≤ n) (odd : Odd (width n)) (prime : (a n).Prime) :
    ¬ 11 ∣ (width n - 1) := by
  obtain ⟨hp, hl, hh⟩ := width_bounds (show 0 < n by omega)
  intro dvd
  have castZero := (ZMod.natCast_eq_zero_iff (width n - 1) 11).mpr dvd
  apply prime_excludes_eleven hn prime
  rw [in_odd_width hp hl hh odd, castZero, neg_zero, mul_zero]

end ConcatPalindromeModEleven

namespace OMA.R_oeis_a272617_R1_H2_R1

open OMA.S_oeis_a272617
open ConcatPalindromeModEleven

/-- Even digit widths, restricted to the indices that survive divisibility by 11. -/
def H1 : Prop := ∀ n : ℕ, 1000 ≤ n → n % 6 = 1 → n % 5 ≠ 0 →
  Even (Nat.digits 10 n).length →
  (n : ZMod 11) * (n + 1) ≠ ((Nat.digits 10 n).length : ZMod 11) → ¬ (a n).Prime

/-- Odd digit widths congruent to 1 modulo 11 cannot give a prime. -/
def H2 : Prop := ∀ n : ℕ, 1000 ≤ n → n % 6 = 1 → n % 5 ≠ 0 →
  Odd (Nat.digits 10 n).length → ¬ 11 ∣ ((Nat.digits 10 n).length - 1) → ¬ (a n).Prime

theorem main : H1 → H2 → OMA.R_oeis_a272617_R1.H2 := by
  intro h1 h2 n hn h6 h5 prime
  rcases Nat.even_or_odd (Nat.digits 10 n).length with even | odd
  · exact h1 n hn h6 h5 even (prime_even_width hn even prime) prime
  · exact h2 n hn h6 h5 odd (prime_odd_width hn odd prime) prime

end OMA.R_oeis_a272617_R1_H2_R1
