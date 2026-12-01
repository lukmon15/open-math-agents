import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.ZMod.Basic

/-!
# Number of matrices with given Smith normal form

Source: https://mathoverflow.net/questions/204340

For every rectangular shape, every natural entry bound `K`, and every normalized Smith
matrix `B` in the box `[-K, K]`, the theorem gives the exact number of matrices in the
box with Smith normal form `B`. The determinantal-divisor characterization identifies
this Smith class by the gcd of the absolute values of the minors of each positive size.
The gcd of an all-zero family is zero, so the characterization includes every rank.
See Wang and Stanley, *The Smith Normal Form Distribution of a Random Integer Matrix*,
https://arxiv.org/abs/1506.00160, Section 1.

The answer is a signed sum of residue-class counts with Möbius weights. At minor size
`k`, the test modulus is `(k! * K^k + 1)!`. Every positive determinantal divisor in the
box divides this modulus. Taking the gcd with it therefore preserves every positive
divisor and encodes zero by the modulus itself, which exceeds the minor bound.
Each residue count uses only simultaneous minor congruences and the number of lifts
of each residue into the entry box.
-/

namespace OMA.S_mo_204340

open scoped BigOperators

/-- Membership in the integer coefficient box. -/
def InBox {m n : ℕ} (K : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  ∀ i j, (A i j).natAbs ≤ K

/-- The diagonal entries of a rectangular matrix. -/
def diagonalEntry {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℤ) (i : Fin (min m n)) : ℤ :=
  B (Fin.castLE (min_le_left m n) i) (Fin.castLE (min_le_right m n) i)

/-- A normalized Smith matrix has a nonnegative diagonal ordered by divisibility. -/
def IsSmithNormalForm {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  (∀ i j, i.val ≠ j.val → B i j = 0) ∧
    (∀ i, 0 ≤ diagonalEntry B i) ∧
    ∀ i j, i ≤ j → diagonalEntry B i ∣ diagonalEntry B j

/-- Row and column selections for a minor of size `k`. Repeated indices contribute zero. -/
abbrev MinorIndex (m n k : ℕ) := (Fin k → Fin m) × (Fin k → Fin n)

/-- The determinant of the submatrix indexed by the chosen rows and columns. -/
def minor {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (ij : MinorIndex m n k) : ℤ :=
  (A.submatrix ij.1 ij.2).det

/-- The nonnegative greatest common divisor of all minors of size `k`. -/
def determinantalDivisor {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (k : ℕ) : ℕ :=
  Finset.univ.gcd (fun ij : MinorIndex m n k => (minor A ij).natAbs)

/-- The Smith class of a normalized matrix, specified by its determinantal divisors. -/
def HasSmithNormalForm {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  IsSmithNormalForm B ∧ ∀ k : Fin (min m n),
    determinantalDivisor A (k.val + 1) = determinantalDivisor B (k.val + 1)

/-- Modulus used to distinguish all determinantal divisors of size `k` in the box. -/
def testModulus (K k : ℕ) : ℕ := (k.factorial * K ^ k + 1).factorial

/-- Matrix with entries obtained by shifting the natural box coordinates by `-K`. -/
def shiftEntries {m n L : ℕ} (K : ℕ) (R : Matrix (Fin m) (Fin n) (Fin L)) :
    Matrix (Fin m) (Fin n) ℤ := fun i j => ((R i j).val : ℤ) - K

/-- Number of integers in `[0, L)` with residue `r` modulo `q`. -/
def liftWeight (L q r : ℕ) : ℕ := L / q + if r < L % q then 1 else 0

/-- Weighted residue-class count for simultaneous divisibility of all minors of each size. -/
def congruenceCount (m n K : ℕ) (t : Fin (min m n) → ℕ) : ℤ :=
  let q := Finset.univ.lcm t
  ∑ R : Matrix (Fin m) (Fin n) (Fin q),
    if ∀ (k : Fin (min m n)) (ij : MinorIndex m n (k.val + 1)),
      (t k : ℤ) ∣ minor (shiftEntries K R) ij then
        ∏ i : Fin m, ∏ j : Fin n, (liftWeight (2 * K + 1) q (R i j).val : ℤ)
    else 0

/-- Exact finite-box count by componentwise Möbius inversion. -/
def smithCount {m n : ℕ} (K : ℕ) (B : Matrix (Fin m) (Fin n) ℤ) : ℤ :=
  let N (k : Fin (min m n)) := testModulus K (k.val + 1)
  let c (k : Fin (min m n)) := (determinantalDivisor B (k.val + 1)).gcd (N k)
  ∑ d ∈ Fintype.piFinset (fun k => ((N k) / (c k)).divisors),
    (∏ k, ArithmeticFunction.moebius (d k)) * congruenceCount m n K (fun k => c k * d k)

theorem main : ∀ (m n K : ℕ) (B : Matrix (Fin m) (Fin n) ℤ),
    InBox K B → IsSmithNormalForm B →
      (Nat.card {A : Matrix (Fin m) (Fin n) ℤ // InBox K A ∧ HasSmithNormalForm A B} : ℤ) =
        smithCount K B := by sorry

end OMA.S_mo_204340
