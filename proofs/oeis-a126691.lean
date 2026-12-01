import OMAStatements.S_oeis_a126691
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a126691.main := by
  intro p
  by_cases hp : p < 100
  · interval_cases p <;> norm_num [OMA.S_oeis_a126691.IsTerm]
  · have h0 : 100 - p = 0 := by omega
    constructor
    · rintro ⟨-, h⟩
      rw [h0] at h
      exact absurd h Nat.not_prime_zero
    · intro h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      omega
