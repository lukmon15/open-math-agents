import Mathlib

/-!
# A239067: Triangle read by rows: row n lists the smallest positive ideal symmetric multigrade
of degree n, or 2n+2 zeros if none.

Source: https://oeis.org/A239067
Credit: @trnorga

A positive multigrade of degree `n` and size `s` is a pair of distinct multisets of positive
integers `x1 <= ... <= xs`, `y1 <= ... <= ys` whose power sums of orders `1, ..., n` agree.
It is ideal when `s = n + 1`, and symmetric when all the mirror sums agree:
`x1 + xs = x2 + x(s-1) = ... = x(s/2) + x(s/2+1) = y1 + ys = ... = y(s/2) + y(s/2+1)`
(definition in the COMMENT of A239067).

Row 5 of the triangle is `1, 4, 6, 12, 14, 17 ; 2, 2, 9, 9, 16, 16`, and the entry states that
the ideal symmetric multigrades of degrees 5, 6, 7, 8, 9, 10 are only conjecturally the
smallest ones. Stated below is the degree-5 instance, as one sharp claim:

  no ideal symmetric multigrade of degree 5 has largest element below 17.

Reading of `smallest`: rows are compared by their largest element. Both sides of a multigrade
of size `n + 1` have the same sum, so the total cannot order them, and the printed rows are
ordered by the largest element; for degrees 1 to 4, where the listed rows are known minimal,
that largest element is exactly the minimum over all ideal multigrades of the degree.

The bound 17 is attained by the row above (common mirror sum 18), so only the conjectural
lower bound is at issue and is stated here; existence is not part of the claim.
-/

namespace OMA.S_oeis_a239067

/-- The `k`-th power sum of a 6-tuple. -/
def psum (k : ℕ) (x : Fin 6 → ℕ) : ℕ :=
  x 0 ^ k + x 1 ^ k + x 2 ^ k + x 3 ^ k + x 4 ^ k + x 5 ^ k

/-- A positive ideal multigrade of degree 5: two distinct multisets of six positive integers
(represented by nondecreasing tuples) with equal power sums of orders 1 to 5. -/
def IsIdealMultigrade5 (x y : Fin 6 → ℕ) : Prop :=
  Monotone x ∧ Monotone y ∧ (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧ x ≠ y ∧
    psum 1 x = psum 1 y ∧ psum 2 x = psum 2 y ∧ psum 3 x = psum 3 y ∧
    psum 4 x = psum 4 y ∧ psum 5 x = psum 5 y

/-- The symmetry condition of A239067 for size 6: all twelve mirror sums agree. -/
def IsSymmetric6 (x y : Fin 6 → ℕ) : Prop :=
  x 0 + x 5 = x 1 + x 4 ∧ x 1 + x 4 = x 2 + x 3 ∧
    y 0 + y 5 = y 1 + y 4 ∧ y 1 + y 4 = y 2 + y 3 ∧ x 0 + x 5 = y 0 + y 5

theorem main :
    ∀ x y : Fin 6 → ℕ, IsIdealMultigrade5 x y → IsSymmetric6 x y →
      17 ≤ x 5 ∨ 17 ≤ y 5 := by
  sorry

end OMA.S_oeis_a239067
