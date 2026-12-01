import OMAStatements.S_oeis_a248136
-- Reduction oeis-a248136.R1 of A248136: Least positive integer m such that m + n divides D(m) + D(n), where D(.) is given by A001850.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction R1 of A248136 (`m + n ∣ D(m) + D(n)` for some `m > 0`)

`D(n) = P_n(3)` (central Delannoy numbers) satisfies the Legendre-type symmetry
`D(p - n) ≡ D(n - 1) (mod p)` for primes `p > n ≥ 1` (`H1`: in `D(p-1-j)` the terms with `k > j`
vanish mod `p` by Lucas, and for `k ≤ j` both binomials pick up `(-1)^k`). Hence `m = p - n`
works as soon as a prime `p > n` divides `D(n-1) + D(n)` (`H2`, the open core: `D(n-1) + D(n)`
is never `n`-smooth). The two exceptions `n = 2` (`D 1 + D 2 = 16`) and `n = 4`
(`D 3 + D 4 = 384`) are settled here by the witnesses `m = 20` and `m = 6`.
-/

namespace OMA.R_oeis_a248136_R1

open OMA.S_oeis_a248136

/-- Legendre-type symmetry of the central Delannoy numbers modulo a prime. -/
def H1 : Prop :=
  ∀ p n : ℕ, p.Prime → 0 < n → n < p →
    OMA.S_oeis_a248136.D (p - n) % p = OMA.S_oeis_a248136.D (n - 1) % p

/-- `D(n-1) + D(n)` has a prime factor larger than `n` (except for `n = 2, 4`). -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n ≠ 2 → n ≠ 4 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ∣ OMA.S_oeis_a248136.D (n - 1) + OMA.S_oeis_a248136.D n

lemma D_twenty : D 20 = 260543813797441 := by
  simp only [D, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.choose_eq_descFactorial_div_factorial]
  decide

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248136.main := by
  intro h1 h2 n hn
  by_cases h2n : n = 2
  · subst h2n
    refine ⟨20, by norm_num, ?_⟩
    rw [D_twenty, show D 2 = 13 by decide]
    norm_num
  by_cases h4n : n = 4
  · subst h4n
    exact ⟨6, by norm_num, by decide⟩
  obtain ⟨p, hp, hnp, hdvd⟩ := h2 n hn h2n h4n
  refine ⟨p - n, by omega, ?_⟩
  rw [show p - n + n = p by omega]
  have hc := h1 p n hp hn hnp
  rw [Nat.dvd_iff_mod_eq_zero] at hdvd ⊢
  rw [Nat.add_mod, hc, ← Nat.add_mod]
  exact hdvd

end OMA.R_oeis_a248136_R1
