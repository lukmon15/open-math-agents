import OMAStatements.S_oeis_a162311

-- Original Lean proof: @agchua (PR #30660).
-- The alternating state is constant between equality hits.
open OMA.S_oeis_a162311

theorem OMA.solution : type_of% @OMA.S_oeis_a162311.main := by
  intro k hk n m h hn hm H
  let t := A010060
  have B j : t j < 2 := Nat.mod_lt _ two_pos
  have P j (h : j % 2 = 0) : t (j+1) + t j = 1 := by
    unfold t A010060
    rcases j with _ | j
    · rfl
    simp only [Nat.digits_add_two_add_one, List.sum_cons, Nat.zero_add]
    rw [show (j+1+1)/2=(j+1)/2 by omega]
    omega
  let s j := if j % 2 = 0 then t (j+k) else t j
  have S j : s (j+1) = s j ↔ t j ≠ t (j+k) := by
    simp only [s, Nat.add_right_comm j 1 k]
    grind
  have E : ∀ j, n < j → j ≤ m → s j = s (n+1) := by
    apply Nat.le_induction
    · exact fun _ => rfl
    · intro j a ih b
      exact ((S _).2 (H _ a b)).trans (ih (by omega))
  have := E m h le_rfl
  dsimp only [s] at *
  grind
