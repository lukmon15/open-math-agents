import OMAStatements.S_oeis_a246778

-- Proof idea: with P = prime(n) < Q = prime(n+1) and n >= 1, raising to the power n+1 gives
-- Q^(1/(n+1)) < P^(1/n) iff Q < P^(1+1/n). Equality Q = P^(1+1/n) is impossible (it would give
-- Q^n = P^(n+1), so P | Q), hence Q < P^(1+1/n) iff Q <= floor(P^(1+1/n)), and
-- a(n) - A001223(n) = floor(P^(1+1/n)) - Q. Strict decrease on n >= 1 follows from the steps.

open OMA.S_oeis_a246778 in
theorem OMA.solution : type_of% @OMA.S_oeis_a246778.main := by
  have hpr : ∀ n : ℕ, (prime n).Prime := fun n => Nat.prime_nth_prime (n - 1)
  have hlt : ∀ n : ℕ, 1 ≤ n → prime n < prime (n + 1) := fun n hn =>
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  have key : ∀ P Q n : ℕ, P.Prime → Q.Prime → P < Q → 1 ≤ n →
      ((Q : ℝ) ^ (1 / ((n : ℝ) + 1)) < (P : ℝ) ^ (1 / (n : ℝ)) ↔
        (Q : ℤ) ≤ ⌊(P : ℝ) ^ (1 + 1 / (n : ℝ))⌋) := by
    intro P Q n hPp hQp hPQ hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hz : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have hP0 : (0 : ℝ) < P := Nat.cast_pos.mpr hPp.pos
    have hQ0 : (0 : ℝ) < Q := Nat.cast_pos.mpr hQp.pos
    have e1 : ((Q : ℝ) ^ (1 / ((n : ℝ) + 1))) ^ ((n : ℝ) + 1) = Q := by
      rw [← Real.rpow_mul hQ0.le, one_div_mul_cancel hz.ne', Real.rpow_one]
    have e2 : ((P : ℝ) ^ (1 / (n : ℝ))) ^ ((n : ℝ) + 1) = (P : ℝ) ^ (1 + 1 / (n : ℝ)) := by
      rw [← Real.rpow_mul hP0.le, mul_add, one_div_mul_cancel hn0.ne', mul_one]
    have hne : (Q : ℝ) ≠ (P : ℝ) ^ (1 + 1 / (n : ℝ)) := by
      intro h
      have h2 : (Q : ℝ) ^ n = (P : ℝ) ^ (n + 1) := by
        rw [h, ← Real.rpow_natCast ((P : ℝ) ^ (1 + 1 / (n : ℝ))) n, ← Real.rpow_mul hP0.le,
          add_mul, one_mul, one_div_mul_cancel hn0.ne', ← Nat.cast_add_one, Real.rpow_natCast]
      have h3 : Q ^ n = P ^ (n + 1) := by exact_mod_cast h2
      exact hPQ.ne ((Nat.prime_dvd_prime_iff_eq hPp hQp).1 (hPp.dvd_of_dvd_pow (h3 ▸ dvd_pow_self P n.succ_ne_zero)))
    rw [Int.le_floor, ← Real.rpow_lt_rpow_iff (Real.rpow_nonneg hQ0.le _)
      (Real.rpow_nonneg hP0.le _) hz, e1, e2]
    push_cast
    exact ⟨le_of_lt, fun h => h.lt_of_ne hne⟩
  have hstep : ∀ n : ℕ, 1 ≤ n →
      ((prime (n + 1) : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ)) < (prime n : ℝ) ^ (1 / (n : ℝ)) ↔
        0 ≤ a n - gap n) := by
    intro n hn
    have h := key (prime n) (prime (n + 1)) n (hpr n) (hpr (n + 1)) (hlt n hn) hn
    have e : a n - gap n = ⌊(prime n : ℝ) ^ (1 + 1 / (n : ℝ))⌋ - (prime (n + 1) : ℤ) := by
      unfold a gap
      ring
    rw [e, sub_nonneg, Nat.cast_add_one]
    exact h
  exact ⟨fun hF n hn => (hstep n hn).1 (hF hn (Nat.le_succ_of_le hn) n.lt_succ_self),
    fun hA => strictAntiOn_Ici_of_lt_pred fun m hm => by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact (hstep k (by omega)).2 (hA k (by omega))⟩
