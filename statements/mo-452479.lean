import Mathlib

/-!
# Three von Mangoldt weights with a cubic product cutoff

Source: Stanley Yao Xiao, https://mathoverflow.net/questions/452479 (CC BY-SA 4.0).
Credit: @saphitv

We use the convention of Green and Tao, *Linear equations in primes*, §1:
the von Mangoldt function is supported on positive prime powers. Thus only the
sector x > 2|y| contributes. The question gives a coefficient for the unweighted
count over all sectors and asks for the weighted asymptotic.

For the positive sector set t = (x-2y)/(2x). Then 0 < t < 1, the product is
4t(1-t)x³, and the area element is x dx dt. Integrating in x gives the area
B(1/3,1/3) / 2^(7/3) at cutoff 1. For an odd prime p the three excluded lines
modulo p are distinct, leaving (p-1)(p-2) pairs. At 2 the three forms agree,
leaving two pairs. Normalizing these densities gives the singular series 4 C₂.
-/

namespace OMA.S_mo_452479

open Filter
open scoped Topology

/-- Extension by zero to nonpositive integers. -/
noncomputable def weight (z : ℤ) : ℝ := ArithmeticFunction.vonMangoldt z.toNat

/-- Weighted count of ordered integer pairs, including both signs of y.
Every contributing pair has |x|, |y| ≤ X since each of its three positive
integer factors is at most X. -/
noncomputable def weightedSum (X : ℕ) : ℝ :=
  let box := Finset.Icc (-(X : ℤ)) (X : ℤ)
  ∑ x ∈ box, ∑ y ∈ box,
    if |x * (x ^ 2 - 4 * y ^ 2)| ≤ (X : ℤ) then
      weight (x - 2 * y) * weight x * weight (x + 2 * y)
    else 0

/-- Product of the odd-prime local factors. -/
noncomputable def twinPrimeConstant : ℝ :=
  ∏' p : {p : ℕ // p.Prime ∧ 2 < p}, (1 - 1 / ((p.val : ℝ) - 1) ^ 2)

theorem main :
    Tendsto (fun X : ℕ => weightedSum X / (X : ℝ) ^ (2 / 3 : ℝ)) atTop
      (𝓝 (4 * twinPrimeConstant * Real.Gamma (1 / 3) ^ 2 /
        (2 ^ (7 / 3 : ℝ) * Real.Gamma (2 / 3)))) := by
  sorry

end OMA.S_mo_452479
