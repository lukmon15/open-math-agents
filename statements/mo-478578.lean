import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Defs

/-!
# On the parity of the sum $\sum_{1\le j<k\le p-1\atop p\nmid aj^2+bjk+ck^2}(aj^2+bjk+ck^2)$

Source: https://mathoverflow.net/questions/478578

For every odd prime `p` and all integer coefficients `a, b, c`, the original
integer sum over `1 ≤ j < k < p` with `p ∤ a*j^2 + b*j*k + c*k^2` has the
same parity as the explicit formula `parityFormula`. The summands are the
integer values of the form.

Put `m = p / 2`. The unrestricted parity is `a*m^2 + b*(m.choose 2)`.
The correction uses the roots of `a*r^2 + b*r + c` modulo `p`, and for each
root uses differences of one-dimensional floor sums for the three parity
classes that can contribute. If all coefficients are divisible by `p`,
the original sum is empty and the formula gives zero.
-/

namespace OMA.S_mo_478578

open Finset

def form (a b c x y : ℤ) : ℤ :=
  a * x ^ 2 + b * x * y + c * y ^ 2

def restrictedSum (p : ℕ) (a b c : ℤ) : ℤ :=
  ∑ k ∈ Ico 1 p, ∑ j ∈ (Ico 1 k).filter (fun j : ℕ => ¬ (p : ℤ) ∣ form a b c j k),
    form a b c j k

def slopes (p : ℕ) (a b c : ℤ) : Finset ℕ :=
  (range p).filter (fun r : ℕ => (p : ℤ) ∣ form a b c r 1)

/-- The sum of `⌊(s*i+t)/d⌋` for `0 ≤ i < m`, with positive denominator `d`. -/
def floorSum (m : ℕ) (d s t : ℤ) : ℤ :=
  ∑ i ∈ range m, (s * (i : ℤ) + t) / d

/-- The correction count for a slope `r` and parities `e, f` of `j, k`. -/
def parityCount (p : ℕ) (r e f : ℤ) : ℤ :=
  let offset := (p : ℤ) * (e - r * f)
  floorSum (p / 2) (2 * (p : ℤ)) (2 * r) (r * (2 - f) + offset - 1) -
    floorSum (p / 2) (2 * (p : ℤ)) (2 * (r - 1)) ((r - 1) * (2 - f) + offset)

def parityFormula (p : ℕ) (a b c : ℤ) : ℤ :=
  if (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ c then 0
  else
    let m := p / 2
    a * (m : ℤ) ^ 2 + b * (m.choose 2 : ℤ) -
      (∑ r ∈ slopes p a b c,
        (a * parityCount p r 1 0 + c * parityCount p r 0 1 +
          (a + b + c) * parityCount p r 1 1))

theorem main :
    ∀ (p : ℕ) (a b c : ℤ), p.Prime → Odd p →
      restrictedSum p a b c % 2 = parityFormula p a b c % 2 := by
  sorry

end OMA.S_mo_478578
