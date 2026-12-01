import OMAStatements.S_oeis_a184423

-- Credit: @IvanWest33
namespace OMA.R_oeis_a184423_R1

open OMA.S_oeis_a184423

private theorem scale {p e n : ℕ} [Fact p.Prime] (hn : 0 < n) {x y : ℚ}
    (h : RatCong p e x y) : RatCong p e (n * x) (n * y) := by
  rcases h with h | h
  · exact Or.inl (congrArg ((n : ℚ) * ·) h)
  · by_cases eq : x = y
    · exact Or.inl (congrArg ((n : ℚ) * ·) eq)
    · right
      rw [← mul_sub, padicValRat.mul (by exact_mod_cast hn.ne') (sub_ne_zero.mpr eq)]
      exact le_trans h (le_add_of_nonneg_left (zero_le_padicValRat_of_nat n))

/-- Lagrange inversion for the iterated coefficient transform. -/
def H1 : Prop :=
  let U := PowerSeries.subst (PowerSeries.mk fun k => if k = 0 then 0 else a k / k)
    (PowerSeries.exp ℚ)
  ∀ i k : ℕ, 0 < i → 0 < k →
    A i k = PowerSeries.coeff k (U ^ (i * k)) / i

/-- A coefficient congruence for powers of the single factorial-ratio series.
The degree parameter and the exponent parameter can vary independently. -/
def H2 : Prop :=
  let U := PowerSeries.subst (PowerSeries.mk fun k => if k = 0 then 0 else a k / k)
    (PowerSeries.exp ℚ)
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ t k s : ℕ, 0 < t →
    RatCong p (3 * (s + 1))
      (PowerSeries.coeff (k * p ^ (s + 1)) (U ^ (t * p ^ (s + 1))) / t)
      (PowerSeries.coeff (k * p ^ s) (U ^ (t * p ^ s)) / t)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a184423.main := by
  intro invert coeff i hi p hp hp5 n r hn hr
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  letI : Fact p.Prime := ⟨hp⟩
  simp only [Nat.add_one_sub_one]
  let U := PowerSeries.subst (PowerSeries.mk fun k => if k = 0 then 0 else a k / k)
    (PowerSeries.exp ℚ)
  have bridge (j : ℕ) :
      A i (n * p ^ j) =
        n * (PowerSeries.coeff (n * p ^ j) (U ^ ((i * n) * p ^ j)) / (i * n : ℕ)) := by
    rw [invert i (n * p ^ j) hi (Nat.mul_pos hn (pow_pos hp.pos _))]
    change PowerSeries.coeff _ (U ^ (i * (n * p ^ j))) / i = _
    rw [← Nat.mul_assoc, Nat.cast_mul]
    field_simp
  rw [bridge, bridge]
  exact scale hn (coeff p hp hp5 (i * n) n s (Nat.mul_pos hi hn))

end OMA.R_oeis_a184423_R1
