import Mathlib

/-!
# Path connectedness of the complement of a null set

Source: https://mathoverflow.net/questions/80910
Credit: @jaredwilder

READING CHOICES:
- The source asks whether EVERY open connected domain D in Euclidean
  n-space, after removal of a set with null coordinate projections,
  admits rectifiable curves between any two remaining points with
  length at most the straight Euclidean distance plus every epsilon.
- We formalize the two-dimensional instance n=2, using the isometric
  identification of the Euclidean plane with the complex numbers.
  A counterexample in dimension 2 refutes the source's universal claim.
- A domain is a nonempty open connected subset of the complex plane.
- Projected Lebesgue nullity is measured by zero Lebesgue measure of
  the sets of real and imaginary coordinates of A.
- Curve length is the extended metric variation on [0,1]; its
  inequality with a finite bound guarantees rectifiability. This is
  the standard partition-supremum definition of path length.
- No convexity of D is assumed in the question. This matters:
  in a slit domain any connecting path must detour, even if A is empty.
-/

namespace OMA.S_mo_80910

open Set MeasureTheory

def Domain (D : Set ℂ) : Prop :=
  IsOpen D ∧ IsConnected D ∧ D.Nonempty

def NullProjections (A : Set ℂ) : Prop :=
  volume {r : ℝ | ∃ z ∈ A, z.re = r} = 0 ∧
  volume {r : ℝ | ∃ z ∈ A, z.im = r} = 0

def ShortPath (D A : Set ℂ) (x y : ℂ) (ε : ℝ) : Prop :=
  ∃ p : ℝ → ℂ,
    ContinuousOn p (Set.Icc (0 : ℝ) 1) ∧
    p 0 = x ∧ p 1 = y ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, p t ∈ D \ A) ∧
    eVariationOn p (Set.Icc (0 : ℝ) 1) ≤
      ENNReal.ofReal (dist x y + ε)

theorem main :
    ∀ (D A : Set ℂ),
      Domain D →
      A ⊆ D →
      NullProjections A →
      ∀ (x y : ℂ), x ∈ D \ A → y ∈ D \ A →
      ∀ ε : ℝ, 0 < ε → ShortPath D A x y ε := by
  sorry

end OMA.S_mo_80910
