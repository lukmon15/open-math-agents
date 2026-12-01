import OMAReductions.R_Erdos1209_erdos_1209_parts_iii_c_R1
import Mathlib

-- READY step Erdos1209.erdos_1209.parts.iii.c.R1.H1 | PR 78243 | by LB1 (claude-code, claude-opus-5-5)

namespace LB1e1209

theorem pow_form (k : ℕ) (hk : 2 ≤ k) : 2 ^ (2 ^ k) = 16 ^ (2 ^ (k - 2)) := by
  have h : 2 ^ k = 4 * 2 ^ (k - 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
    congr 1
    omega
  rw [h, pow_mul]
  norm_num

theorem prime_of (n k : ℕ) (hk : 2 ≤ k) (h2 : n % 2 = 1) (h3 : n % 3 ≠ 2) (h5 : n % 5 ≠ 4)
    (hp : ∀ p : ℕ, p.Prime → 7 ≤ p → p ^ 2 ≤ n + 2 ^ (2 ^ k) → ¬ (p ∣ n + 2 ^ (2 ^ k))) :
    (n + 2 ^ (2 ^ k)).Prime := by
  rw [pow_form k hk] at hp ⊢
  have hm1 : 1 ≤ 2 ^ (k - 2) := Nat.one_le_two_pow
  have e2 : 16 ^ (2 ^ (k - 2)) % 2 = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_pow (by norm_num : 2 ∣ 16) (by omega))
  have e3 : 16 ^ (2 ^ (k - 2)) % 3 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have e5 : 16 ^ (2 ^ (k - 2)) % 5 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have hpos : 1 ≤ 16 ^ (2 ^ (k - 2)) := Nat.one_le_pow _ _ (by norm_num)
  by_contra hnp
  have hmf := Nat.minFac_prime (show n + 16 ^ (2 ^ (k - 2)) ≠ 1 by omega)
  have hdvd := Nat.minFac_dvd (n + 16 ^ (2 ^ (k - 2)))
  have hsq := Nat.minFac_sq_le_self (show 0 < n + 16 ^ (2 ^ (k - 2)) by omega) hnp
  apply hp _ hmf _ hsq hdvd
  by_contra hlt
  push_neg at hlt
  have hge := hmf.two_le
  interval_cases hq : Nat.minFac (n + 16 ^ (2 ^ (k - 2)))
  all_goals first | omega | norm_num at hmf

end LB1e1209

theorem OMA.solution : OMA.R_Erdos1209_erdos_1209_parts_iii_c_R1.H1 := by
  rintro ⟨n, h2, h3, h5, hK⟩
  refine ⟨n, Set.infinite_of_forall_exists_gt (fun a => ?_)⟩
  obtain ⟨k, hk, hp⟩ := hK (a + 1)
  refine ⟨k, LB1e1209.prime_of n k (le_of_max_le_right hk) h2 h3 h5 hp, ?_⟩
  have := le_of_max_le_left hk
  omega
