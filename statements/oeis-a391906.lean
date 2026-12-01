import Mathlib

/-!
# OEIS A391906. Growth of convergent numerators for ratios of primes

Source: https://oeis.org/A391906
Credit: @retiredrats

For the coefficient stream A390946 we follow its examples and programs, which include
every pair of primes `p < q` in order of increasing `q`, then increasing `p`. The first
fractions are 2/3, 2/5, 3/5 and 2/7. These include the immediately preceding prime
as numerator, which the strict index range in the A390946 title would omit.
-/

namespace OMA.S_oeis_a391906

/-- The Euclidean quotients of `q / p`, the coefficients following zero in the expansion of `p / q`. -/
def quotients (q p : ℕ) : List ℕ :=
  if _h : p = 0 then []
  else q / p :: quotients p (q % p)
termination_by p
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero _h)

/-- Concatenate the coefficient blocks whose prime denominator is at most `bound`. -/
def coefficientsThrough (bound : ℕ) : List ℕ :=
  ((List.range (bound + 1)).filter Nat.Prime).flatMap fun q =>
    ((List.range q).filter Nat.Prime).flatMap (quotients q)

/-- Start at the convergent `[0]` and append the given positive partial quotients. -/
def convergentNumerator (coefficients : List ℕ) : ℕ :=
  (coefficients.foldl (fun s c => (s.2, c * s.2 + s.1)) ((1, 0) : ℕ × ℕ)).2

/-- The first `n` coefficients are included by the (n+1)-st prime, since each row after 2 is nonempty. -/
noncomputable def a (n : ℕ) : ℕ :=
  convergentNumerator ((coefficientsThrough (Nat.nth Nat.Prime n)).take n)

/-- The n-th root of the convergent numerator tends to Lévy's constant. -/
theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) ^ (1 / (n : ℝ))) Filter.atTop
      (nhds (Real.exp (Real.pi ^ 2 / (12 * Real.log 2)))) := by
  sorry

end OMA.S_oeis_a391906
