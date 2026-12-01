import Mathlib.Algebra.SkewPolynomial.Basic
import Mathlib.Algebra.Group.Nat.Hom
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Span

/-!
# Is it possible for skew polynomials over one ring to agree with skew power series over another ring?

Source: https://mathoverflow.net/questions/117563

The coefficient rings are arbitrary nonzero unital rings. Each twist is a unital ring
endomorphism, acting on coefficients in degree `n` by its `n`th iterate. Mathlib's
`SkewPolynomial` uses coefficients on the left, so the twist satisfies `X * C r = C (σ r) * X` for the constant embedding `C`.

Skew power series are the inverse limit of the skew polynomial rings truncated modulo
`X ^ n`. Each quotient records the coefficients of degrees below `n`, and its multiplication
is the corresponding truncation of skew convolution. A compatible family therefore specifies
one coefficient in every degree. The question asks whether an abstract unital ring
isomorphism can exist between a skew polynomial ring and a skew power series ring.
-/

noncomputable section

namespace OMA.S_mo_117563

universe u v

/-- The degree action associated to a twist. -/
abbrev skewAction {R : Type*} [Ring R] (σ : R →+* R) :
    MulSemiringAction (Multiplicative ℕ) R :=
  MulSemiringAction.compHom R (powersHom (R →+* R) σ)

section Truncations

variable (R : Type*) [Ring R] [MulSemiringAction (Multiplicative ℕ) R]

/-- The left ideal of multiples of `X ^ n`, with the power on the right. -/
def truncationIdeal (n : ℕ) : Ideal (SkewPolynomial R) :=
  Ideal.span {(SkewPolynomial.X : SkewPolynomial R) ^ n}

instance truncationIdeal_isTwoSided (n : ℕ) : (truncationIdeal R n).IsTwoSided where
  mul_mem_of_left {a} b ha := by
    change a ∈ Ideal.span {(SkewPolynomial.X : SkewPolynomial R) ^ n} at ha
    rcases Ideal.mem_span_singleton'.mp ha with ⟨c, rfl⟩
    apply Ideal.mem_span_singleton'.mpr
    rw [mul_assoc, SkewPolynomial.X_pow_mul (p := b), ← mul_assoc]
    exact ⟨_, rfl⟩

/-- Polynomials modulo the terms of degree at least `n`. -/
abbrev Truncation (n : ℕ) :=
  SkewPolynomial R ⧸ truncationIdeal R n

/-- The map that discards the coefficients in degrees from `m` up to `n - 1`. -/
def truncate {m n : ℕ} (h : m ≤ n) : Truncation R n →+* Truncation R m :=
  Ideal.Quotient.factor (by
    apply Ideal.span_le.mpr
    intro p hp
    obtain rfl := Set.mem_singleton_iff.mp hp
    apply Ideal.mem_span_singleton'.mpr
    exact ⟨SkewPolynomial.X ^ (n - m), by rw [← pow_add, Nat.sub_add_cancel h]⟩)

/-- Compatible families of polynomial truncations, with coordinatewise ring operations. -/
def skewPowerSeriesSubring : Subring (∀ n : ℕ, Truncation R n) where
  carrier := { f | ∀ m n (h : m ≤ n), truncate R h (f n) = f m }
  zero_mem' := by
    intro m n h
    exact map_zero _
  one_mem' := by
    intro m n h
    exact map_one _
  add_mem' := by
    intro f g hf hg m n h
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) (hf m n h) (hg m n h))
  mul_mem' := by
    intro f g hf hg m n h
    exact (map_mul _ _ _).trans (congrArg₂ (· * ·) (hf m n h) (hg m n h))
  neg_mem' := by
    intro f hf m n h
    exact (map_neg _ _).trans (congrArg Neg.neg (hf m n h))

/-- The skew formal power series ring for the given coefficient action. -/
abbrev SkewPowerSeries := ↥(skewPowerSeriesSubring R)

end Truncations

theorem main :
    ∃ (R : Type u) (S : Type v) (r : Ring R) (s : Ring S),
      letI : Ring R := r
      letI : Ring S := s
      Nontrivial R ∧ Nontrivial S ∧
        ∃ (σ : R →+* R) (τ : S →+* S),
          letI := skewAction σ
          letI := skewAction τ
          Nonempty (SkewPolynomial R ≃+* SkewPowerSeries S) := by sorry

end OMA.S_mo_117563
