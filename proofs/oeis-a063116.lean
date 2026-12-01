import OMAStatements.S_oeis_a063116
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a063116.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp [OMA.S_oeis_a063116.a, OMA.S_oeis_a063116.A, OMA.S_oeis_a063116.B, Nat.factorial_succ, Finset.sum_range_succ, pow_succ]
  grind
