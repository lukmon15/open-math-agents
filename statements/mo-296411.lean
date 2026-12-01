import Mathlib

/-!
# Coordinates of the Weyl vector of E_8

Source: https://mathoverflow.net/questions/296411
Credit: @zarnab222-dev

The source takes the E_8 root system in its even coordinate system (the 240 vectors of R^8 whose coordinates
are all integers or all integers-plus-a-half, with even sum and sum of squares 2) and states: if we take the
positive roots to be those whose last nonzero coordinate is positive, the Weyl vector is (0,1,2,3,4,5,6,23).
This states that worked example, together with the count 240.
Convention: a root r is encoded by the integer vector v = 2 r. Then the coordinates of v are all even or all
odd, the condition that the sum of the coordinates of r is even becomes sum v = 0 mod 4, the norm condition
becomes sum v_i^2 = 8, and |r_i| <= sqrt 2 forces -2 <= v_i <= 2, so the finite cube below loses no root.
The Weyl vector is half the sum of the positive roots, that is, one quarter of the sum of their encodings,
so the claim reads: the sum of the encoded positive roots is 4 (0,1,2,3,4,5,6,23).
-/

namespace OMA.S_mo_296411

/-- The cube of integer vectors with coordinates in [-2, 2]. -/
noncomputable def cube : Finset (Fin 8 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-2 : ℤ) 2

/-- The E_8 roots, each encoded as twice the root. -/
noncomputable def roots : Finset (Fin 8 → ℤ) :=
  cube.filter fun v =>
    ((∀ i, Even (v i)) ∨ (∀ i, Odd (v i))) ∧ (∑ i, v i) % 4 = 0 ∧ ∑ i, v i ^ 2 = 8

/-- The last nonzero coordinate of `v` is positive. -/
def lastNonzeroPos (v : Fin 8 → ℤ) : Prop := ∃ i, 0 < v i ∧ ∀ j, i < j → v j = 0

instance (v : Fin 8 → ℤ) : Decidable (lastNonzeroPos v) := by
  unfold lastNonzeroPos
  infer_instance

theorem main : roots.card = 240 ∧
    ∑ v ∈ roots.filter lastNonzeroPos, v = fun i => 4 * ![0, 1, 2, 3, 4, 5, 6, 23] i := by
  sorry

end OMA.S_mo_296411
