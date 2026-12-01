import OMAStatements.S_oeis_a130633

/-!
A counterexample after the finite initial check would give a Fibonacci number whose digits
expand into at most nine powers of ten. Its companion Lucas number supplies one of two Pell
equations. Modulo nine the sign restricts the number of powers. A multiple of ten in the
Fibonacci sequence is divisible by 61, ruling out a single occupied decimal position.
-/

namespace OMA.R_oeis_a130633_R1

open OMA.S_oeis_a130633

/-- Expand a digit d in position k as d copies of 10^k. -/
private lemma expand_digits (ds : List ℕ) (k : ℕ) :
    ∃ e : List ℕ, e.length = ds.sum ∧
      (e.map (fun i => (10 : ℕ) ^ i)).sum = 10 ^ k * Nat.ofDigits 10 ds := by
  induction ds generalizing k with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons d ds ih =>
    obtain ⟨e, hlen, hsum⟩ := ih (k + 1)
    refine ⟨List.replicate d k ++ e, by simp [hlen], ?_⟩
    simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id, hsum, Nat.ofDigits_cons, pow_succ]
    ring

private lemma reaches_digit (m : ℕ) : ∃ k : ℕ, digitSum^[k] m < 10 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m < 10
    · exact ⟨0, hm⟩
    have hlt : digitSum m < m := by
      rw [digitSum, Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < m), List.sum_cons]
      have := Nat.digit_sum_le 10 (m / 10)
      omega
    obtain ⟨k, hk⟩ := ih (digitSum m) hlt
    exact ⟨k + 1, by simpa only [Function.iterate_succ_apply] using hk⟩

private lemma persistence_gt_one {m : ℕ} (hm : 10 ≤ m) (hd : 10 ≤ digitSum m) :
    1 < persistence m := by
  have hit : digitSum^[persistence m] m < 10 :=
    Nat.sInf_mem (s := {k : ℕ | digitSum^[k] m < 10}) (reaches_digit m)
  by_contra! h
  interval_cases hval : persistence m <;> simp at hit <;> omega

/-- Advancing a Fibonacci pair changes the sign of its quadratic invariant. -/
private lemma fib_pell (n : ℕ) :
    (2 * (Nat.fib (n + 1) : ℤ) - Nat.fib n) ^ 2 - 5 * (Nat.fib n : ℤ) ^ 2 = 4 ∨
    (2 * (Nat.fib (n + 1) : ℤ) - Nat.fib n) ^ 2 - 5 * (Nat.fib n : ℤ) ^ 2 = -4 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n.succ + 1 = n + 2 by omega, Nat.fib_add_two]
    push_cast
    rcases ih with h | h
    · right; linarith only [h]
    · left; linarith only [h]

/-- Since F_15 = 610, a Fibonacci number ending in zero is divisible by 61. -/
private lemma sixty_one_dvd {n : ℕ} (h : 10 ∣ Nat.fib n) : 61 ∣ Nat.fib n := by
  have hd : 10 ∣ Nat.fib (Nat.gcd 15 n) := by
    rw [Nat.fib_gcd]
    exact Nat.dvd_gcd (by decide) h
  have hlarge : 15 ≤ Nat.gcd 15 n := by
    by_contra! hlt
    have table : ∀ d : Fin 15, d.val ∣ 15 → ¬ 10 ∣ Nat.fib d.val := by decide
    exact table ⟨_, hlt⟩ (Nat.gcd_dvd_left 15 n) hd
  have heq : Nat.gcd 15 n = 15 := le_antisymm (Nat.gcd_le_left n (by decide)) hlarge
  have index := Nat.gcd_dvd_right 15 n
  rw [heq] at index
  exact dvd_trans (by decide : 61 ∣ Nat.fib 15) (Nat.fib_dvd 15 n index)

private lemma zero_free_sum (e : List ℕ) (he : 0 ∉ e) :
    10 ∣ (e.map (fun k => (10 : ℕ) ^ k)).sum := by
  induction e with
  | nil => simp
  | cons k ks ih =>
    simp only [List.mem_cons, not_or] at he
    apply dvd_add _ (ih he.2)
    cases k with
    | zero => exact False.elim (he.1 rfl)
    | succ k => simp [pow_succ]

/-- If all exponents coincide, the sum is a single decimal digit times a power of ten. -/
private lemma different_positions (e : List ℕ) (hsize : 10 ≤ (e.map (fun k => (10 : ℕ)^k)).sum)
    (he : e.length ≤ 9) (h61 : 0 ∉ e → 61 ∣ (e.map (fun k => (10 : ℕ)^k)).sum) :
    ∃ i ∈ e, ∃ j ∈ e, i ≠ j := by
  by_contra! hall
  obtain ⟨k, hk⟩ : ∃ k, k ∈ e := by cases e <;> simp_all
  have same : e = List.replicate e.length k :=
    List.eq_replicate_iff.mpr ⟨rfl, fun j hj => hall j hj k hk⟩
  have value : (e.map (fun j => (10 : ℕ)^j)).sum = e.length * 10^k := by
    conv_lhs => rw [same]
    simp
  have hkpos : k ≠ 0 := by rintro rfl; simp [value] at hsize; omega
  have hd := h61 (fun hz => hkpos (hall k hk 0 hz))
  rw [value] at hd
  have hp : Nat.Prime 61 := by decide
  rcases hp.dvd_mul.mp hd with h | h
  · have hlen : 0 < e.length := List.length_pos_iff.mpr (by rintro rfl; simp at hk)
    have := Nat.le_of_dvd hlen h
    omega
  · exact (by decide : ¬ 61 ∣ 10) (hp.dvd_of_dvd_pow h)

private lemma powers_mod_nine (e : List ℕ) :
    (((e.map (fun i => (10 : ℕ) ^ i)).sum : ℕ) : ZMod 9) = e.length := by
  induction e with
  | nil => simp
  | cons k ks ih => simp [ih, show (10 : ZMod 9) = 1 by decide, add_comm]

private lemma plus_lengths : ∀ r : Fin 10, 2 ≤ r.val → ∀ y : ZMod 9,
    y ^ 2 - 5 * (r.val : ZMod 9) ^ 2 = 4 → r.val ∈ ([3, 6, 8, 9] : List ℕ) := by decide

private lemma minus_lengths : ∀ r : Fin 10, 2 ≤ r.val → ∀ y : ZMod 9,
    y ^ 2 - 5 * (r.val : ZMod 9) ^ 2 = -4 → r.val ∈ ([2, 4, 5, 7, 8] : List ℕ) := by decide

private lemma initial_digits (n : Fin 100) : 15 < n.val → 10 ≤ digitSum (Nat.fib n.val) := by
  rw [Nat.fib_eq_fastFib]
  revert n
  decide +kernel

/-- The positive-sign Pell equation for a sum of at most nine powers of ten. -/
def H1 : Prop :=
  ∀ e : List ℕ, e.length ∈ ([3, 6, 8, 9] : List ℕ) →
    let x := (e.map (fun k => (10 : ℕ) ^ k)).sum
    10 ^ 20 ≤ x → (0 ∉ e → 61 ∣ x) → (∃ i ∈ e, ∃ j ∈ e, i ≠ j) → ∀ y : ℤ, y ^ 2 ≠ 5 * (x : ℤ) ^ 2 + 4

/-- The negative-sign Pell equation for the same sparse decimal inputs. -/
def H2 : Prop :=
  ∀ e : List ℕ, e.length ∈ ([2, 4, 5, 7, 8] : List ℕ) →
    let x := (e.map (fun k => (10 : ℕ) ^ k)).sum
    10 ^ 20 ≤ x → (0 ∉ e → 61 ∣ x) → (∃ i ∈ e, ∃ j ∈ e, i ≠ j) → ∀ y : ℤ, y ^ 2 ≠ 5 * (x : ℤ) ^ 2 - 4

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a130633.main := by
  intro hpos hneg n hn
  have hsize : 10 ≤ Nat.fib n := by
    exact le_trans (by decide : 10 ≤ Nat.fib 16) (Nat.fib_mono (by omega))
  apply persistence_gt_one hsize
  by_cases hsmall : n < 100
  · exact initial_digits ⟨n, hsmall⟩ hn
  have hlarge : 10 ^ 20 ≤ Nat.fib n := by
    exact le_trans (by decide +kernel : 10 ^ 20 ≤ Nat.fib 100) (Nat.fib_mono (by omega))
  by_contra! hd
  obtain ⟨e, hlen, hsum⟩ := expand_digits (Nat.digits 10 (Nat.fib n)) 0
  simp only [pow_zero, one_mul, Nat.ofDigits_digits] at hsum
  have he : e.length ≤ 9 := by change (Nat.digits 10 (Nat.fib n)).sum < 10 at hd; omega
  have hmod : (Nat.fib n : ZMod 9) = e.length := by rw [← hsum]; exact powers_mod_nine e
  have h61 (hz : 0 ∉ e) : 61 ∣ Nat.fib n :=
    sixty_one_dvd (hsum ▸ zero_free_sum e hz)
  have hdiff := different_positions e (hsum.symm ▸ hsize) he (hsum.symm ▸ h61)
  have htwo : 2 ≤ e.length := by
    obtain ⟨i, hi, j, hj, hij⟩ := hdiff
    cases e with
    | nil => simp at hi
    | cons k ks =>
      cases ks with
      | nil => simp_all
      | cons _ _ => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
  let y : ℤ := 2 * (Nat.fib (n + 1) : ℤ) - Nat.fib n
  have reduce_mod (a : ℤ) (ha : y ^ 2 - 5 * (Nat.fib n : ℤ) ^ 2 = a) :
      (y : ZMod 9) ^ 2 - 5 * (e.length : ZMod 9) ^ 2 = a := by
    have hh := congrArg (fun z : ℤ => (z : ZMod 9)) ha
    push_cast at hh
    simpa [hmod] using hh
  rcases fib_pell n with h | h
  · have good := plus_lengths ⟨e.length, by omega⟩ htwo
      (y : ZMod 9) (by simpa using reduce_mod 4 h)
    have plus := hpos e good
    dsimp only at plus
    rw [hsum] at plus
    exact plus hlarge h61 hdiff y (by change y ^ 2 - 5 * (Nat.fib n : ℤ) ^ 2 = 4 at h; linarith only [h])
  · have good := minus_lengths ⟨e.length, by omega⟩ htwo
      (y : ZMod 9) (by simpa using reduce_mod (-4) h)
    have minus := hneg e good
    dsimp only at minus
    rw [hsum] at minus
    exact minus hlarge h61 hdiff y (by change y ^ 2 - 5 * (Nat.fib n : ℤ) ^ 2 = -4 at h; linarith only [h])

end OMA.R_oeis_a130633_R1
