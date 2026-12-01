import Mathlib

/-!
# The (q,t)-deformed Cartan matrix of type C2 = B2: determinant and inverse

Source: https://arxiv.org/abs/2109.07985, Example 1.3 (Ryo Fujita and Kota Murakami,
"Deformed Cartan matrices and generalized preprojective algebras I: Finite type")

For a Cartan matrix (c_ij) with minimal left symmetrizer (d_i), Section 1.2 of the paper defines
the deformed Cartan matrix C(q,t) by C_ii = q^(d_i) t^(-1) + q^(-d_i) t and C_ij = [c_ij]_q for
i ≠ j, where [k]_q = (q^k - q^(-k)) / (q - q^(-1)). Example 1.3 treats type C2 (= B2), with
Cartan matrix rows (2, -2), (-1, 2) and (d_1, d_2) = (1, 2). It records that C(q,t) has rows
(q t^(-1) + q^(-1) t, -(q + q^(-1))) and (-1, q^2 t^(-1) + q^(-2) t), that
det C(q,t) = q^3 t^(-2) + q^(-3) t^2 = q^(-3) t^2 (1 + q^6 t^(-4)), and that the inverse of C(q,t)
is q^3 t^(-2) / (1 + q^6 t^(-4)) times the matrix with rows (q^2 t^(-1) + q^(-2) t, q + q^(-1))
and (1, q t^(-1) + q^(-1) t). All four assertions are stated here.

Modelling notes. We work in the field Q(q,t) of rational functions in two variables, realised as
the fraction field of the polynomial ring Q[X_0, X_1], with q and t the images of X_0 and X_1.
The deformed Cartan matrix is defined for an arbitrary integer matrix c and integer vector d,
exactly as in the paper, and then specialised to type C2. The paper regards the inverse as a
matrix of formal Laurent series; here the inverse is taken over Q(q,t), which is how the closed
formula of the example is written. This is the worked example of the paper, not its conjecture on
the poles of normalized R-matrices between Kirillov-Reshetikhin modules, and not its general
theorems on generalized preprojective algebras.
-/

namespace OMA.S_arxiv_2109_07985

/-- The field Q(q,t) of rational functions in two variables over the rationals. -/
abbrev K : Type := FractionRing (MvPolynomial (Fin 2) ℚ)

/-- The indeterminate q. -/
noncomputable def q : K := algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0)

/-- The indeterminate t. -/
noncomputable def t : K := algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1)

/-- The q-integer [k]_q = (q^k - q^(-k)) / (q - q^(-1)), for an integer k. -/
noncomputable def qInt (k : ℤ) : K := (q ^ k - q ^ (-k)) / (q - q⁻¹)

/-- The deformed Cartan matrix C(q,t) attached to an integer matrix c and a symmetrizer d:
the diagonal entries are q^(d_i) t^(-1) + q^(-d_i) t and the off-diagonal entries are [c_ij]_q. -/
noncomputable def deformedCartan {n : ℕ} (c : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if i = j then q ^ d i * t⁻¹ + q ^ (-d i) * t else qInt (c i j)

/-- The deformed Cartan matrix of type C2 = B2, with (d_1, d_2) = (1, 2). -/
noncomputable def cartanC2 : Matrix (Fin 2) (Fin 2) K :=
  deformedCartan !![2, -2; -1, 2] ![1, 2]

theorem main :
    cartanC2 = !![q * t⁻¹ + q⁻¹ * t, -(q + q⁻¹); -1, q ^ 2 * t⁻¹ + q ^ (-2 : ℤ) * t] ∧
    cartanC2.det = q ^ 3 * t ^ (-2 : ℤ) + q ^ (-3 : ℤ) * t ^ 2 ∧
    cartanC2.det = q ^ (-3 : ℤ) * t ^ 2 * (1 + q ^ 6 * t ^ (-4 : ℤ)) ∧
    cartanC2⁻¹ = (q ^ 3 * t ^ (-2 : ℤ) / (1 + q ^ 6 * t ^ (-4 : ℤ))) •
      !![q ^ 2 * t⁻¹ + q ^ (-2 : ℤ) * t, q + q⁻¹; 1, q * t⁻¹ + q⁻¹ * t] := by
  sorry

end OMA.S_arxiv_2109_07985
