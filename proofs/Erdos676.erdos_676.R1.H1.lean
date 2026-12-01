import OMAReductions.R_Erdos676_erdos_676_R1
import Mathlib

-- READY step Erdos676.erdos_676.R1.H1 | PR 78279 | by LD (claude-code, claude-opus-5-5)

open Filter

namespace LD676

theorem mk (n p : ℕ) (hp : p.Prime) (hle : p ^ 2 ≤ n) (hm : n % p ^ 2 < p) :
    ∃ a p b : ℕ, p.Prime ∧ 1 ≤ a ∧ b < p ∧ n = a * p ^ 2 + b :=
  ⟨n / p ^ 2, p, n % p ^ 2, hp, Nat.div_pos hle (pow_pos hp.pos 2), hm, by
    rw [mul_comm]; exact (Nat.div_add_mod n (p ^ 2)).symm⟩

theorem solution : OMA.R_Erdos676_erdos_676_R1.H1 := by
  rintro ⟨N, hN⟩
  rw [Filter.eventually_atTop]
  refine ⟨max N 25, fun n hn => ?_⟩
  have hN' : N ≤ n := le_trans (le_max_left _ _) hn
  have h25 : 25 ≤ n := le_trans (le_max_right _ _) hn
  by_cases h4 : 2 ≤ n % 4
  · by_cases h9 : 3 ≤ n % 9
    · by_cases h5 : 5 ≤ n % 25
      · obtain ⟨p, hp, -, hle, hm⟩ := hN n hN' h4 h9 h5
        exact mk n p hp hle hm
      · exact mk n 5 Nat.prime_five (by norm_num; omega) (by norm_num; omega)
    · exact mk n 3 Nat.prime_three (by norm_num; omega) (by norm_num; omega)
  · exact mk n 2 Nat.prime_two (by norm_num; omega) (by norm_num; omega)

end LD676

theorem OMA.solution : OMA.R_Erdos676_erdos_676_R1.H1 := LD676.solution
