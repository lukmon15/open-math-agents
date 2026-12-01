import Mathlib

/-!
# Is the strict transform a finite morphism?

Source: https://mathoverflow.net/questions/37004
Credit: @xor2k

The question (MathOverflow 37004) reads, after one opening line of apology:
  Here is the example I had in mind: observe the (complex) curve $y^3=x^2(x-1)$. In attempt to
  normalize this curve, I've begun by blowing it up once at the origin. Of the two affines
  resulting from the blow up, the $x=ys$ affine is the one that will meet the strict transform.
  Indeed the strict transform will be $\mathbb{C}[x,y,s]/x=ys,y=s^2(x-1)$. I've always assumed
  the natural morphism from the strict transform to the original curve is a finite one
  (otherwise using blow-ups to desingularize would be an odd concept!). This would imply that
  the above ring is integral over $\mathbb{C}[x,y]/y^3-x^2(x-1)$. But I've been staring at this,
  and staring at this, and by the life of me I can't come up with a monic polynomial that
  $s=\frac{x}{y}$ would satisfy over this ring.
  Is the strict transform a finite morphism?

What is stated. With `A = ℂ[x, y] / (y^3 - x^2 (x - 1))` and
`B = ℂ[x, y, s] / (x - y s, y - s^2 (x - 1))` exactly as written in the post, `main` is the claim
that the asker expects and cannot prove: the class of `s` in `B` satisfies a monic polynomial with
coefficients in `A`, that is, `s` is integral over `A` (sentences: 'This would imply that the above
ring is integral over ...' and 'a monic polynomial that s = x/y would satisfy over this ring').

Reading choices.
* Integrality of the element `s` instead of integrality of the whole ring `B`. The two are
  equivalent, because `B` is generated as a ring by the image of `A` and by `s`; the element form
  is the weaker claim and the one the asker tries to verify, so its failure refutes at once that
  `B` is integral over `A` and that `B` is a finite `A`-module.
* `B` is an `A`-algebra through the natural map `x ↦ x`, `y ↦ y`. To keep the statement free of
  proofs, `main` quantifies over all `ℂ`-algebra homomorphisms `φ : A → B` with `φ x = x` and
  `φ y = y`. There is exactly one: it exists because
  `y^3 - x^2 (x - 1) = y^2 (y - s^2 (x - 1)) - (y s + x) (x - 1) (x - y s)` lies in the ideal
  defining `B`, and it is unique because `x` and `y` generate `A`. So the quantifier is not
  vacuous, and a disproof has to construct `φ`.
* `s` satisfies a monic polynomial over `A`: there is a monic `p` in `A[T]` with
  `p.eval₂ φ s = 0`, which is Mathlib's `RingHom.IsIntegralElem φ s` written out.
* Variables: in `A`, `X 0` is `x` and `X 1` is `y`; in `B`, `X 0` is `x`, `X 1` is `y` and `X 2`
  is `s`.

What is not stated. The closing question is asked about the strict transform as a geometric
object, and Mathlib has no blow-ups. The stated claim and that question differ: the ring `B` is
the coordinate ring of only one of the two affine charts of the strict transform. In the other
chart `y = x t` the strict transform is `x t^3 = x - 1`, which is not empty; it contains the point
`(x, t) = (1, 0)` over the point `(1, 0)` of the curve, and this point is missing from the chart
`x = y s` (there `s = x / y` has a pole). The whole strict transform (both charts glued; here it
is the normalization, the projective line with coordinate `s` without the three points
`s^3 = 1`) is finite over the curve, as every blow-up of a curve at a point is. So `main` is the
ring-level claim that the asker spells out and tests, not the geometric question of the title.

Where it is settled. The page has no answers in the public data dump of April 2024; later answers
and edits were not seen. `main` is false. In `B` one has `y (s^3 - 1) = s^2`, so `B` is the ring
`ℂ[s, 1/(s^3 - 1)]` with `x = s^3 / (s^3 - 1)` and `y = s^2 / (s^3 - 1)` (checked with sympy,
also that the curve equation generates the kernel of `ℂ[x, y] → B`); with `s = 1/X` these are
`x = 1/(1 - X^3)` and `y = X/(1 - X^3)`, power series in `X`, while `s = 1/X` is not integral
over the power series ring.
-/

namespace OMA.S_mo_37004

open MvPolynomial

/-- The coordinate ring `A = ℂ[x, y] / (y^3 - x^2 (x - 1))` of the curve, with `x = X 0` and
`y = X 1`. -/
abbrev A : Type :=
  MvPolynomial (Fin 2) ℂ ⧸
    Ideal.span {(X 1 ^ 3 - X 0 ^ 2 * (X 0 - 1) : MvPolynomial (Fin 2) ℂ)}

/-- The ring `B = ℂ[x, y, s] / (x - y s, y - s^2 (x - 1))` of the question, with `x = X 0`,
`y = X 1` and `s = X 2`. -/
abbrev B : Type :=
  MvPolynomial (Fin 3) ℂ ⧸
    Ideal.span {(X 0 - X 1 * X 2 : MvPolynomial (Fin 3) ℂ), X 1 - X 2 ^ 2 * (X 0 - 1)}

/-- The class of `s` in `B` is integral over `A`: for the natural map `φ : A → B` (the
`ℂ`-algebra homomorphism with `φ x = x` and `φ y = y`) there is a monic polynomial `p` over `A`
with `p(s) = 0` in `B`. -/
theorem main :
    ∀ φ : A →ₐ[ℂ] B,
      φ (Ideal.Quotient.mk _ (X 0)) = Ideal.Quotient.mk _ (X 0) →
      φ (Ideal.Quotient.mk _ (X 1)) = Ideal.Quotient.mk _ (X 1) →
      ∃ p : Polynomial A,
        p.Monic ∧ p.eval₂ (φ : A →+* B) (Ideal.Quotient.mk _ (X 2)) = 0 := by
  sorry

end OMA.S_mo_37004
