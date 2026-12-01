import OMAStatements.S_oeis_a230299

/-!
Every positive digital river has a first term at least 10^k. The preceding
term has at most k digits, so the first crossing lies in a window of width
9k. This is the power-of-ten constriction from the MathOverflow discussion
"Convergence of rivers of numbers" (question 385747). Split those windows
by the invariant divisibility classes of the doubling map modulo nine.
The three classes may use entirely different cofinal sequences of windows.
-/

namespace OMA.R_oeis_a230299_R1
open OMA.S_oeis_a230299

def H1 : Prop := ∀ K : ℕ, ∃ k ≥ K, ∃ y : ℕ,
  ∀ x ∈ Finset.Ico (10^k) (10^k + 9*k), (¬ 3 ∣ x) → ∃ j : ℕ, digitAdd^[j] x = y

def H2 : Prop := ∀ K : ℕ, ∃ k ≥ K, ∃ y : ℕ,
  ∀ x ∈ Finset.Ico (10^k) (10^k + 9*k), (3 ∣ x ∧ ¬ 9 ∣ x) → ∃ j : ℕ, digitAdd^[j] x = y

def H3 : Prop := ∀ K : ℕ, ∃ k ≥ K, ∃ y : ℕ,
  ∀ x ∈ Finset.Ico (10^k) (10^k + 9*k), (9 ∣ x) → ∃ j : ℕ, digitAdd^[j] x = y

lemma digit_sum_bound (l : List ℕ) (h : ∀ d ∈ l, d < 10) : l.sum ≤ 9*l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun d hd => h d (by simp [hd]))
    simp only [List.length_cons, List.sum_cons]
    omega

lemma forward {n : ℕ} (hn : 0 < n) : n < digitAdd n := by
  have hd := Nat.getLast_digit_ne_zero 10 hn.ne'
  have hm := List.le_sum_of_mem (List.getLast_mem (l := Nat.digits 10 n)
    (Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne'))
  unfold digitAdd
  omega

lemma cross_window (k n : ℕ) (hn : 0 < n) (hlt : n < 10^k) :
    ∃ i : ℕ, digitAdd^[i] n ∈ Finset.Ico (10^k) (10^k + 9*k) := by
  revert n
  apply Nat.strong_decreasing_induction
  · exact ⟨10^k, fun m hm _ h => by omega⟩
  · intro n ih hn hlt
    have hs := forward hn
    by_cases hb : digitAdd n < 10^k
    · obtain ⟨i, hi⟩ := ih (digitAdd n) hs (by omega) hb
      exact ⟨i+1, by simpa [Function.iterate_succ_apply] using hi⟩
    · refine ⟨1, Finset.mem_Ico.mpr ⟨by simpa using Nat.le_of_not_gt hb, ?_⟩⟩
      have hl := (Nat.digits_length_le_iff (by decide : 1 < 10) n).mpr hlt
      have hd := digit_sum_bound (Nat.digits 10 n) (fun _ h => Nat.digits_lt_base (by decide) h)
      simp [digitAdd]
      omega

lemma invariant (n i : ℕ) :
    (3 ∣ digitAdd^[i] n ↔ 3 ∣ n) ∧ (9 ∣ digitAdd^[i] n ↔ 9 ∣ n) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    generalize digitAdd^[i] n = x at *
    have h := Nat.modEq_nine_digits_sum x
    unfold Nat.ModEq at h
    unfold digitAdd
    omega

lemma join_at_window (P : ℕ → Prop)
    (hw : ∀ K : ℕ, ∃ k ≥ K, ∃ y : ℕ,
      ∀ x ∈ Finset.Ico (10^k) (10^k + 9*k), P x → ∃ j : ℕ, digitAdd^[j] x = y)
    (hp : ∀ n i, P n → P (digitAdd^[i] n)) {n s : ℕ}
    (hn : 0 < n) (hs : 0 < s) (pn : P n) (ps : P s) :
    ∃ i j : ℕ, digitAdd^[i] n = digitAdd^[j] s := by
  obtain ⟨k, hk, y, hy⟩ := hw (max n s + 1)
  have hb : k < 10^k := Nat.lt_pow_self (by decide)
  obtain ⟨a, ha⟩ := cross_window k n hn (by omega)
  obtain ⟨b, hb'⟩ := cross_window k s hs (by omega)
  obtain ⟨i, hi⟩ := hy _ ha (hp n a pn)
  obtain ⟨j, hj⟩ := hy _ hb' (hp s b ps)
  exact ⟨i+a, j+b, by simpa only [Function.iterate_add_apply] using hi.trans hj.symm⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a230299.main := by
  intro h₁ h₂ h₃ n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, by simp, 0, 0, rfl⟩
  by_cases h9 : 9 ∣ n
  · exact ⟨9, by simp, join_at_window (fun x => 9 ∣ x) h₃
      (fun n i => (invariant n i).2.mpr) hn (by decide) h9 (by decide)⟩
  by_cases h3 : 3 ∣ n
  · exact ⟨3, by simp, join_at_window (fun x => 3 ∣ x ∧ ¬ 9 ∣ x) h₂
      (fun n i h => ⟨(invariant n i).1.mpr h.1, fun h' => h.2 ((invariant n i).2.mp h')⟩)
      hn (by decide) ⟨h3,h9⟩ (by decide)⟩
  · exact ⟨1, by simp, join_at_window (fun x => ¬ 3 ∣ x) h₁
      (fun n i h h' => h ((invariant n i).1.mp h')) hn (by decide) h3 (by decide)⟩

end OMA.R_oeis_a230299_R1
