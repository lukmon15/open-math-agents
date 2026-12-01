import Mathlib

/-!
# Natural jewels and twin primes

Source: https://oeis.org/A172294
Illustration: https://oeis.org/A172294/a172294.png

A natural jewel is a label whose four orthogonal neighbors in Apricena's square
spiral are prime. The entry asks for the following implication.

If the sequence is infinite, then there are infinitely many primes p such that
p + 2 is also prime (twin prime conjecture).

Formalization notes:
* The illustration starts at 0 with 1 immediately to its right. Coordinates
  increase to the right and down. The shell of radius `r > 0` begins at
  `(r, 1 - r)` at label `(2*r - 1)^2`. It then runs down, left, up, and right,
  finishing at `(r, -r)`. The four cases give the coordinates on these sides.
* Integer coordinates that agree in one component and differ by one in the
  other are orthogonal neighbors. A jewel has a prime at every such neighbor.
* Enumerating the displayed coordinate model reproduces all 35 terms in
  the entry through 98640. It puts 11, 13, 29, and 31 above, to the left,
  to the right, and below 12, respectively, as in the worked example.
-/

namespace OMA.S_oeis_a172294

/-- Radius of the square shell containing label `n`. -/
def radius (n : ℕ) : ℕ := (Nat.sqrt n + 1) / 2

/-- First label in a shell of positive radius. -/
def shellStart (r : ℕ) : ℕ := (2 * r - 1) ^ 2

/-- Coordinates in the shell of radius `r` at offset `t` from its start. -/
def shellPosition (r t : ℕ) : ℤ × ℤ :=
  if t < 2 * r then (r, 1 - (r : ℤ) + t)
  else if t < 4 * r then (3 * (r : ℤ) - 1 - t, r)
  else if t < 6 * r then (-(r : ℤ), 5 * (r : ℤ) - 1 - t)
  else ((t : ℤ) - 7 * r + 1, -(r : ℤ))

/-- Coordinates of a label in Apricena's spiral. -/
def spiralPosition (n : ℕ) : ℤ × ℤ :=
  if n = 0 then (0, 0)
  else shellPosition (radius n) (n - shellStart (radius n))

/-- Orthogonal adjacency in the square grid. -/
def adjacent (a b : ℤ × ℤ) : Prop :=
  (a.1 = b.1 ∧ (a.2 + 1 = b.2 ∨ b.2 + 1 = a.2)) ∨
  (a.2 = b.2 ∧ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1))

/-- The labels in A172294. -/
def jewels : Set ℕ :=
  {n | ∀ m : ℕ, adjacent (spiralPosition n) (spiralPosition m) → m.Prime}

/-- Infinitely many jewels would imply infinitely many twin primes. -/
theorem main : jewels.Infinite → {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a172294
