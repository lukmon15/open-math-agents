import OMAStatements.S_oeis_a213382

theorem OMA.solution : type_of% @OMA.S_oeis_a213382.main := by
  rintro k (rfl | hk)
  · norm_num
  obtain rfl | rfl | h := (by have := hk.two_le; omega : k = 2 ∨ k = 3 ∨ 4 ≤ k)
  · norm_num
  · norm_num
  have a := ((Nat.ModEq.pow_totient (hk.coprime_iff_not_dvd.2 fun d => by
    have := Nat.le_of_dvd two_pos ((Nat.dvd_add_right d).1 (by rw [show 3 * k - 2 + 2 = k * 3 by omega]; exact dvd_mul_right k 3))
    omega).symm).pow 3).mul_right (3 * k - 2)
  rw [Nat.totient_prime hk, ← pow_mul, ← pow_succ, one_pow, one_mul, show (k - 1) * 3 + 1 = 3 * k - 2 by omega] at a
  have b : (3 * k - 2) ^ (3 * k - 2) ≡ 3 * k - 2 [MOD 3] := by
    simp [Nat.ModEq, Nat.pow_mod, show (3 * k - 2) % 3 = 1 by omega]
  rw [(Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_primes Nat.prime_three hk).2 (by omega))).1 ⟨b, a⟩]
  exact Nat.mod_eq_of_lt (by omega)
