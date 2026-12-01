import Mathlib

/-!
# Perturbations to a vector field

Source: https://mathoverflow.net/questions/216034
Credit: @xor2k

The question (MathOverflow 216034) reads:
  I ran into some problems while working through a proof of the Poincare-Hopf theorem that
  essentially boiled down to the following question: given a smooth vector field $V$ on a
  (compact Riemannian) smooth manifold $M$ with a non-degenerate zero $p\in M$, is it possible to
  find coordinates $y$ around a small neighbourhood of $p$ such that, on $U$, the coordinates of
  $V$ are given by $Ay$ for some constant matrix $A$?
  I cannot prove that this can be done, but neither can I think of a counter-example to show it
  definitely cannot be done. My question is two-fold, with the second part being more urgent.
  1) What, if any, is a counter-example to such a construction being possible?
  2) Is it always possible to perturb $V$ slightly so that each of the zeros of perturbed vector
  field is hyperbolic (in which case the Hartman-Grobman theorem could help), but without changing
  the sign of the index of the zero?

What is stated: the yes-or-no question of the first paragraph (which part 1 asks to settle), in
the affirmative form: every smooth vector field with a non-degenerate zero is linear in suitable
smooth local coordinates around that zero. The asker does not know the answer. Part 2 (a
perturbation to hyperbolic zeros that keeps the sign of the index) is a separate question and is
not stated.

Reading choices:
* The question is local, so it is stated on R^n (`EuclideanSpace ℝ (Fin n)`) for every n, with
  the vector field a smooth map V from R^n to R^n and p a point with V p = 0. Nothing is lost:
  a vector field on a manifold is such a map in any chart around p, and conversely a vector field
  given near a point of R^n can be cut off and carried to a compact manifold of dimension n (a
  torus, say) without changing it near the point. The Riemannian structure plays no role in the
  question.
* Smooth means infinitely differentiable: `ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)`, that is, of class
  C^k for every natural k (NOT the top element of `WithTop ℕ∞`, which would mean analytic).
* Non-degenerate zero: V p = 0 and the derivative of V at p is invertible (`Function.Bijective`
  of `fderiv ℝ V p`).
* Coordinates y around p in which V is given by A y: an open set U containing p, a map φ (the
  coordinate map y = φ z) that is smooth on U and whose derivative at p is invertible, and a
  linear map A, such that the coordinate expression of V is linear: the derivative of φ at z
  applied to V z equals A (φ z) for every z in U. This is the weakest form of a coordinate change:
  a chart (a smooth map from U onto an open set with a smooth inverse) satisfies it, and conversely
  by the inverse function theorem such a φ is a chart on a smaller open neighbourhood of p. The
  coordinates are not required to be centred (φ p = 0 is not demanded; it follows). A is any linear
  map; it is not required to be the derivative of V at p.
-/

namespace OMA.S_mo_216034

/-- Every smooth vector field `V` on `R^n` with a non-degenerate zero `p` is linear in suitable
smooth coordinates `φ` on an open neighbourhood `U` of `p`: `Dφ(z) (V z) = A (φ z)` on `U`. -/
theorem main :
    ∀ (n : ℕ) (V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (p : EuclideanSpace ℝ (Fin n)),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V → V p = 0 → Function.Bijective (fderiv ℝ V p) →
      ∃ (U : Set (EuclideanSpace ℝ (Fin n)))
        (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
        IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ U ∧
          Function.Bijective (fderiv ℝ φ p) ∧
          ∀ z ∈ U, fderiv ℝ φ z (V z) = A (φ z) := by
  sorry

end OMA.S_mo_216034
