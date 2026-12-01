import Mathlib

/-!
# OEIS A108764: the first five encoded Calkin–Wilf levels

Source: https://oeis.org/A108764
Credit: @JensFred

The linked discussion by Peter Luschny reports exactly 13 supersingular
semiprime values among the positive shifted-prime encodings in the first
five levels of the Calkin–Wilf tree. Positive encodings select a ≥ b,
following the supplied code. The encoding uses the least prime p for
which (p+1)/(q+1) = a/b with q prime, and records the product p*q.
https://oeis.org/wiki/User:Peter_Luschny/SchinzelSierpinskiConjectureAndCalkinWilfTree
-/

namespace OMA.S_oeis_a108764

def supersingularPrimes : Finset ℕ :=
  {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71}

def semiprimes : Finset ℕ :=
  (supersingularPrimes ×ˢ supersingularPrimes).image (fun p => p.1 * p.2)

def cwLevel : ℕ → List (ℕ × ℕ)
  | 0 => [(1, 1)]
  | k + 1 => (cwLevel k).flatMap fun p =>
      [(p.1, p.1 + p.2), (p.1 + p.2, p.2)]

def positivePairs : List (ℕ × ℕ) :=
  ((List.range 5).flatMap cwLevel).filter fun r => decide (r.2 ≤ r.1)

def partner (r : ℕ × ℕ) (p : ℕ) : ℕ := r.2 * (p + 1) / r.1 - 1

abbrev validNumerator (r : ℕ × ℕ) (p : ℕ) : Prop :=
  p.Prime ∧ (partner r p).Prime ∧ (p + 1) * r.2 = (partner r p + 1) * r.1

noncomputable def encode (r : ℕ × ℕ) : ℕ :=
  let p := sInf {p : ℕ | validNumerator r p}
  if p = 0 then 1 else p * partner r p

theorem main :
    (positivePairs.filter fun r => decide (encode r ∈ semiprimes)).length = 13 := by
  sorry

end OMA.S_oeis_a108764
