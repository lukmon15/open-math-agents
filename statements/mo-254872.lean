import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Algebra.Subalgebra.Operations
import Mathlib.Data.Finsupp.MonomialOrder.DegLex
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Polynomial.HilbertPoly

/-!
# Hilbert-Samuel multiplicity

Source: https://mathoverflow.net/questions/254872

Let a group of order $p$, for a prime $p$, act on the polynomial ring over
$\mathbb F_p$ in $r$ variables. The group fixes the scalars and maps each variable
to a homogeneous linear form. The homogeneous maximal ideal of the invariant ring
is the kernel of its constant-term map.

The formula uses a polynomial presentation of the invariant ring whose variables
map to generators of that maximal ideal. Let $B$ generate the monomial ideal
of least terms of the relations, using degree lexicographic order. For each subset
$T$ of $B$, put $w_T = \deg(\operatorname{lcm}(T))$, including $w_\varnothing = 0$.
If the presentation has $s$ variables, the Hilbert–Samuel polynomial for
$\dim_{\mathbb F_p}(A^G/\mathfrak m^{n+1})$ is the finite sum
$H(t) = \sum_{T \subseteq B} (-1)^{|T|} \binom{t-w_T+s}{s}$,
where the binomial is a polynomial over $\mathbb Q$.
The requested multiplicity is $(\deg H)!\operatorname{lc}(H)$.
-/

namespace OMA.S_mo_254872

open MvPolynomial

noncomputable section

/-- The ring of polynomials fixed by the action. -/
abbrev Invariants (p r : ℕ) (G : Type*) [Group G]
    [MulSemiringAction G (MvPolynomial (Fin r) (ZMod p))]
    [SMulCommClass G (ZMod p) (MvPolynomial (Fin r) (ZMod p))] :=
  FixedPoints.subalgebra (ZMod p) (MvPolynomial (Fin r) (ZMod p)) G

/-- The restriction of evaluation at the origin to the invariant ring. -/
def augmentation (p r : ℕ) (G : Type*) [Group G]
    [MulSemiringAction G (MvPolynomial (Fin r) (ZMod p))]
    [SMulCommClass G (ZMod p) (MvPolynomial (Fin r) (ZMod p))] :
    Invariants p r G →ₐ[ZMod p] ZMod p :=
  { toRingHom := (constantCoeff (σ := Fin r)).comp (Invariants p r G).val.toRingHom
    commutes' := fun c => constantCoeff_C _ c }

/-- The homogeneous maximal ideal, consisting of invariants with zero constant term. -/
abbrev homogeneousMaximal (p r : ℕ) (G : Type*) [Group G]
    [MulSemiringAction G (MvPolynomial (Fin r) (ZMod p))]
    [SMulCommClass G (ZMod p) (MvPolynomial (Fin r) (ZMod p))] :
    Ideal (Invariants p r G) :=
  RingHom.ker (augmentation p r G).toRingHom

/-- The exponent of a nonzero relation's least monomial in degree lexicographic order. -/
def IsInitial {K : Type*} [Field K] {s : ℕ} (J : Ideal (MvPolynomial (Fin s) K))
    (a : Fin s →₀ ℕ) : Prop :=
  ∃ f ∈ J, a ∈ f.support ∧ ∀ b ∈ f.support, toDegLex a ≤ toDegLex b

/-- Inclusion–exclusion over the monomials generating the initial ideal. -/
def samuelFormula {s : ℕ} (B : Finset (Fin s →₀ ℕ)) : Polynomial ℚ :=
  ∑ T ∈ B.powerset, (-1 : ℚ) ^ T.card •
    Polynomial.preHilbertPoly ℚ s (T.sup id).degree

/-- The dimension of each quotient is finite and eventually agrees with the displayed
polynomial. For an augmented algebra with residue field K these dimensions are the
lengths used in the Hilbert–Samuel function. -/
def IsHilbertSamuelPolynomial {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (I : Ideal R) (H : Polynomial ℚ) : Prop :=
  (∀ n : ℕ, Module.Finite K (R ⧸ I ^ (n + 1))) ∧
    ∃ N : ℕ, ∀ n ≥ N, H.eval (n : ℚ) = (Module.finrank K (R ⧸ I ^ (n + 1)) : ℚ)

/-- The Hilbert–Samuel multiplicity is the leading coefficient normalized by the
factorial of the degree of its Hilbert–Samuel polynomial. -/
def IsHilbertSamuelMultiplicity {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (I : Ideal R) (e : ℚ) : Prop :=
  ∃ H : Polynomial ℚ, IsHilbertSamuelPolynomial (K := K) I H ∧
    e = (H.natDegree.factorial : ℚ) * H.leadingCoeff

/-- Every linear action in the question admits the finite multiplicity formula. -/
theorem main :
    ∀ (p r : ℕ) [Fact p.Prime] (G : Type*) [Group G] [Fintype G]
    [MulSemiringAction G (MvPolynomial (Fin r) (ZMod p))]
    [SMulCommClass G (ZMod p) (MvPolynomial (Fin r) (ZMod p))],
    Fintype.card G = p →
    (∀ (g : G) (i : Fin r), (g • X (R := ZMod p) i).IsHomogeneous 1) →
    ∃ (s : ℕ) (φ : MvPolynomial (Fin s) (ZMod p) →ₐ[ZMod p] Invariants p r G)
      (B : Finset (Fin s →₀ ℕ)),
      Function.Surjective φ ∧
      Ideal.map φ.toRingHom (idealOfVars (Fin s) (ZMod p)) = homogeneousMaximal p r G ∧
      (∀ a, IsInitial (RingHom.ker φ.toRingHom) a ↔ ∃ b ∈ B, b ≤ a) ∧
      IsHilbertSamuelMultiplicity (K := ZMod p) (homogeneousMaximal p r G)
        ((samuelFormula B).natDegree.factorial * (samuelFormula B).leadingCoeff) := by sorry

end

end OMA.S_mo_254872
