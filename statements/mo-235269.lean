import Mathlib

/-!
# A Sturmian slope with no bad words of length 2ⁿ, n ≥ 2

Source: https://mathoverflow.net/questions/235269
Credit: @MBMMurad

Let 𝓛ₙ be the set of factors of length n of a biinfinite Sturmian sequence coding the rotation by
an irrational angle θ. A word w ∈ 𝓛_{2ⁿ}, written as w = w₁w₂ with halves of length 2ⁿ⁻¹, is bad if
w₁ ≠ w₂ and w₂w₁ ∈ 𝓛_{2ⁿ}. There is always a bad word for n = 1 (ab, with ba). The question: is
there a value of θ for which there is no bad word for n ≥ 2? We state the positive answer. The
asker says they have no reason to expect it; an answer sketches why it should hold for suitable θ.
The asker's later "better question" (whether the first bad level tends to infinity as θ → 1/2) is
not formalized here.

Conventions: the rotation coding is the lower mechanical word with letters 0, 1:
letter j is ⌊x + (j + 1)θ⌋ - ⌊x + jθ⌋ for a starting phase x. For irrational θ every phase gives
the same set of factors, so 𝓛ₙ(θ) is the set of these words of length n over all phases x ∈ ℝ.
We take θ ∈ (0, 1). The definitions are stated over any floor ring so that small cases can be
checked with rational slopes.
-/

namespace OMA.S_mo_235269

/-- The lower mechanical word of slope `θ` and phase `x`, of length `len`. -/
def rotationWord {R : Type*} [Ring R] [LinearOrder R] [FloorRing R]
    (θ x : R) (len : ℕ) : List ℤ :=
  (List.range len).map fun j =>
    Int.floor (x + ((j + 1 : ℕ) : R) * θ) - Int.floor (x + (j : R) * θ)

/-- The word of length `2 ^ n` at phase `x` has unequal halves, and exchanging its halves
gives the word of length `2 ^ n` at phase `y`. -/
def BadAtPhases {R : Type*} [Ring R] [LinearOrder R] [FloorRing R]
    (θ : R) (n : ℕ) (x y : R) : Prop :=
  let w := rotationWord θ x (2 ^ n)
  let h := 2 ^ (n - 1)
  w.take h ≠ w.drop h ∧ rotationWord θ y (2 ^ n) = w.drop h ++ w.take h

/-- `𝓛_{2ⁿ}(θ)` contains a bad word. -/
def HasBadWord (θ : ℝ) (n : ℕ) : Prop :=
  ∃ x y : ℝ, BadAtPhases θ n x y

/-- Some irrational θ ∈ (0, 1) has no bad word of length 2ⁿ for any n ≥ 2. -/
theorem main : ∃ θ : ℝ, Irrational θ ∧ 0 < θ ∧ θ < 1 ∧
    ∀ n : ℕ, 2 ≤ n → ¬ HasBadWord θ n := by
  sorry

end OMA.S_mo_235269
