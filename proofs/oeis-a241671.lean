import OMAStatements.S_oeis_a241671

-- Credit: @marbin2050
-- Shorter version of the original proof in PR #78866.
open OMA.S_oeis_a241671

-- Before step i, the board preserves [-1,i], fixes larger positions, and its frontier
-- value is at least i-1. Extend the interval once before checking the swap.
private theorem board_bounds (i : ℕ) :
    (∀ x : ℤ, (i : ℤ) < x → board i x = x) ∧
    (∀ x : ℤ, -1 ≤ x → x ≤ i → -1 ≤ board i x ∧ board i x ≤ i) ∧
    (i : ℤ) - 1 ≤ board i i := by
  induction i with
  | zero =>
    simp [board]
    exact fun _ lo hi => ⟨lo, hi⟩
  | succ i ih =>
    obtain ⟨hfixed, hrange, hfront⟩ := ih
    have hi := hrange i (by omega) (by omega)
    have hp := hrange ((i : ℤ) - 1) (by omega) (by omega)
    let j := jump (board i) i
    have hj : j = board i i - board i ((i : ℤ) - 1) := rfl
    have hnext := hfixed ((i : ℤ) + 1) (by omega)
    have hbound (x : ℤ) (hx : -1 ≤ x) (hx' : x ≤ (i : ℤ) + 1) :
        -1 ≤ board i x ∧ board i x ≤ (i : ℤ) + 1 := by
      by_cases h : x ≤ (i : ℤ)
      · have := hrange x hx h
        omega
      · rw [hfixed x (by omega)]
        omega
    have hbj := hbound j (by omega) (by omega)
    simp only [board, Nat.cast_succ]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp [show x ≠ (i : ℤ) by omega,
        show x ≠ jump (board i) i by change x ≠ j; omega, hfixed x (by omega)]
    · intro x hx hx'
      have hbx := hbound x hx hx'
      split_ifs <;> omega
    · split_ifs <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a241671.main := by
  rintro (_ | (_ | i)) hk hz
  · omega
  · exact False.elim ((by decide : a065806 1 ≠ 0) hz)
  · change jump (board (i + 1)) ((i : ℤ) + 1) + 1 = 0 at hz
    change jump (board i) (i : ℤ) + 1 = (↑(i + 2) : ℤ)
    push_cast
    by_contra h
    have hne : (i : ℤ) + 1 ≠ jump (board i) i := by omega
    have hfixed := (board_bounds i).1 ((i : ℤ) + 1) (by omega)
    have hbound := (board_bounds (i + 1)).2.1 i (by omega) (by omega)
    unfold jump at hz
    rw [show (i : ℤ) + 1 - 1 = i by omega] at hz
    have hv : board (i + 1) ((i : ℤ) + 1) = (i : ℤ) + 1 := by
      simpa only [board, if_neg (show (i : ℤ) + 1 ≠ i by omega), if_neg hne] using hfixed
    rw [hv] at hz
    omega
