import FormalConjectures.Paper.KaplanskyUInvariant
import Mathlib

/-!
# Reduction R2 of `KaplanskyUInvariant.u_invariant_values.variants.nine` (Izhboldin's theorem)

We reduce Izhboldin's theorem (*Fields of u-invariant 9*, Ann. of Math. 154 (2001), 529–587)
to four strictly smaller, self-contained algebraic-geometric lemmas over the explicit affine
quadric function field `Q = QuadraticAlgebra (FractionRing (MvPolynomial (Fin 8) K)) δ 0` of an
anisotropic 10-form `b`:
1. `H1`: Existence of a countable field `K` of characteristic not `2` carrying an essential
   9-dimensional diagonal quadratic form `a` (Izhboldin 2001, Definition 0.2).
2. `H2`: Anisotropy preservation of an essential 9-form `a` over `Q` for any anisotropic diagonal
   10-form `b` (Izhboldin 2001, Theorem 0.3 / Proposition 0.4).
3. `H3`: Non-Pfister-neighbor preservation of an essential 9-form `a` over `Q` for any anisotropic
   diagonal 10-form `b` (Izhboldin 2001, Theorem 7.3).
4. `H4`: Clifford-index `>= 4` preservation of `CliffordAlgebra.even` over `Q` for any anisotropic
   diagonal 10-form `b` (Izhboldin 2001, Proposition 0.4 / Merkurjev's index reduction theorem).

In this reduction file itself we prove from scratch:
- Countability of `Polynomial`, `MvPolynomial (Fin n) K`, `FractionRing R`, and `QuadraticAlgebra`;
- Irreducibility / non-squareness of the quadric radicand `δ` in `FractionRing (MvPolynomial (Fin 8) K)`
  via injective specialization to `Polynomial (FractionRing (MvPolynomial (Fin 7) K))` and
  Euclidean coprime descent, establishing `Field Q`;
- Construction of an explicit nonzero isotropic 10-vector on `b` over `Q`, together with the
  isotropic-vs-anisotropic case split over `K`;
- Direct limit (colimit) field construction in `Type 0`, Cantor-dovetailing Merkurjev tower, and
  orthogonal diagonalization deriving `IsUInvariant 9`.
-/

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R2

/-- Existence of a countable field of characteristic not 2 carrying an essential 9-dimensional
diagonal quadratic form (Izhboldin 2001, Definition 0.2). -/
def H1 : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NeZero (2 : K)) (_ : Countable K) (a : Fin 9 → K),
    (∀ i : Fin 9, a i ≠ 0) ∧
    (∀ x : Fin 9 → K, (∑ i : Fin 9, a i * x i ^ 2) = 0 → x = 0) ∧
    (∀ (c : K), c ≠ 0 → ∀ (u : Fin 4 → K), (∀ j : Fin 4, u j ≠ 0) →
      ∀ (T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K)),
        ¬ ∀ x : Fin 9 → K,
          (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i : Fin 9, a i * x i ^ 2) ∧
    (∀ p q : K, p ≠ 0 → q ≠ 0 →
      IsEmpty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
        Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K p 0 q)))

/-- Izhboldin's anisotropy preservation theorem (2001, Theorem 0.3 / Proposition 0.4): an essential
9-form remains anisotropic over the affine quadric function field of any anisotropic 10-form. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NeZero (2 : K)] (a : Fin 9 → K),
    (∀ i : Fin 9, a i ≠ 0) →
    (∀ x : Fin 9 → K, (∑ i : Fin 9, a i * x i ^ 2) = 0 → x = 0) →
    (∀ (c : K), c ≠ 0 → ∀ (u : Fin 4 → K), (∀ j : Fin 4, u j ≠ 0) →
      ∀ (T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K)),
        ¬ ∀ x : Fin 9 → K,
          (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i : Fin 9, a i * x i ^ 2) →
    (∀ p q : K, p ≠ 0 → q ≠ 0 →
      IsEmpty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
        Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K p 0 q))) →
    ∀ (b : Fin 10 → K), (∀ y : Fin 10 → K, (∑ j : Fin 10, b j * y j ^ 2) = 0 → y = 0) →
      let R := MvPolynomial (Fin 8) K
      let L := FractionRing R
      let δ : L := - algebraMap K L (b 8)⁻¹ *
        (algebraMap K L (b 9) +
          ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
            (algebraMap R L (MvPolynomial.X k)) ^ 2)
      let Q := QuadraticAlgebra L δ 0
      ∀ x : Fin 9 → Q, (∑ i : Fin 9, algebraMap K Q (a i) * x i ^ 2) = 0 → x = 0

/-- Izhboldin's non-Pfister-neighbor preservation theorem (2001, Theorem 7.3): an essential 9-form
remains non-similar to any subform of a 4-fold Pfister form over the affine quadric function field
of any anisotropic 10-form. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NeZero (2 : K)] (a : Fin 9 → K),
    (∀ i : Fin 9, a i ≠ 0) →
    (∀ x : Fin 9 → K, (∑ i : Fin 9, a i * x i ^ 2) = 0 → x = 0) →
    (∀ (c : K), c ≠ 0 → ∀ (u : Fin 4 → K), (∀ j : Fin 4, u j ≠ 0) →
      ∀ (T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K)),
        ¬ ∀ x : Fin 9 → K,
          (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i : Fin 9, a i * x i ^ 2) →
    (∀ p q : K, p ≠ 0 → q ≠ 0 →
      IsEmpty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
        Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K p 0 q))) →
    ∀ (b : Fin 10 → K), (∀ y : Fin 10 → K, (∑ j : Fin 10, b j * y j ^ 2) = 0 → y = 0) →
      let R := MvPolynomial (Fin 8) K
      let L := FractionRing R
      let δ : L := - algebraMap K L (b 8)⁻¹ *
        (algebraMap K L (b 9) +
          ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
            (algebraMap R L (MvPolynomial.X k)) ^ 2)
      let Q := QuadraticAlgebra L δ 0
      ∀ (c : Q), c ≠ 0 → ∀ (u : Fin 4 → Q), (∀ j : Fin 4, u j ≠ 0) →
        ∀ (T : (Fin 9 → Q) →ₗ[Q] ((Fin 4 → Bool) → Q)),
          ¬ ∀ x : Fin 9 → Q,
            (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
              c * ∑ i : Fin 9, algebraMap K Q (a i) * x i ^ 2

/-- Clifford-index preservation (Izhboldin 2001, Proposition 0.4 / Merkurjev index reduction): the
even Clifford algebra of an essential 9-form retains index at least 4 over the affine quadric
function field of any anisotropic 10-form. -/
def H4 : Prop :=
  ∀ (K : Type) [Field K] [NeZero (2 : K)] (a : Fin 9 → K),
    (∀ i : Fin 9, a i ≠ 0) →
    (∀ x : Fin 9 → K, (∑ i : Fin 9, a i * x i ^ 2) = 0 → x = 0) →
    (∀ (c : K), c ≠ 0 → ∀ (u : Fin 4 → K), (∀ j : Fin 4, u j ≠ 0) →
      ∀ (T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K)),
        ¬ ∀ x : Fin 9 → K,
          (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i : Fin 9, a i * x i ^ 2) →
    (∀ p q : K, p ≠ 0 → q ≠ 0 →
      IsEmpty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
        Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K p 0 q))) →
    ∀ (b : Fin 10 → K), (∀ y : Fin 10 → K, (∑ j : Fin 10, b j * y j ^ 2) = 0 → y = 0) →
      let R := MvPolynomial (Fin 8) K
      let L := FractionRing R
      let δ : L := - algebraMap K L (b 8)⁻¹ *
        (algebraMap K L (b 9) +
          ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
            (algebraMap R L (MvPolynomial.X k)) ^ 2)
      let Q := QuadraticAlgebra L δ 0
      ∀ p q : Q, p ≠ 0 → q ≠ 0 →
        IsEmpty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares Q (fun i => algebraMap K Q (a i))) ≃ₐ[Q]
          Matrix (Fin 8) (Fin 8) (QuaternionAlgebra Q p 0 q))




lemma countable_polynomial (R : Type*) [Semiring R] [Countable R] :
    Countable (Polynomial R) := by
  let g : Polynomial R → List R :=
    fun p => (List.range (p.natDegree + 1)).map (fun k => p.coeff k)
  have hg : Function.Injective g := by
    intro p q h
    have hlen : p.natDegree + 1 = q.natDegree + 1 := by
      have := congrArg List.length h
      simpa [g] using this
    ext k
    by_cases hk : k < p.natDegree + 1
    · have hk' : k < q.natDegree + 1 := by omega
      have hget := congrArg (fun l : List R => l[k]?) h
      simpa [g, hk, hk'] using hget
    · have hp0 : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hq0 : q.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hp0, hq0]
  exact hg.countable

lemma countable_mvPolynomial_fin : ∀ (n : ℕ) (K : Type*) [CommSemiring K] [Countable K],
    Countable (MvPolynomial (Fin n) K)
  | 0, K, _, _ => (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).toEquiv.injective.countable
  | n + 1, K, _, _ => by
      have _ : Countable (MvPolynomial (Fin n) K) := countable_mvPolynomial_fin n K
      have _ : Countable (Polynomial (MvPolynomial (Fin n) K)) :=
        countable_polynomial (MvPolynomial (Fin n) K)
      exact (MvPolynomial.finSuccEquiv K n).toEquiv.injective.countable

lemma countable_fractionRing (R : Type*) [CommRing R] [IsDomain R] [Countable R] :
    Countable (FractionRing R) := by
  let f : R × nonZeroDivisors R → FractionRing R :=
    fun p => IsLocalization.mk' (FractionRing R) p.1 p.2
  have hf : Function.Surjective f := fun z => by
    obtain ⟨p, hp⟩ := IsLocalization.surj (nonZeroDivisors R) z
    refine ⟨p, ?_⟩
    dsimp [f]
    rw [IsLocalization.mk'_eq_iff_eq_mul, hp]
  exact hf.countable

lemma countable_quadraticAlgebra (L : Type*) [CommRing L] [Countable L] (a b : L) :
    Countable (QuadraticAlgebra L a b) := by
  have hinj : Function.Injective (fun x : QuadraticAlgebra L a b => (x.re, x.im)) := by
    intro x y h
    ext
    · exact (Prod.mk.inj h).1
    · exact (Prod.mk.inj h).2
  exact hinj.countable

lemma poly_not_sq_of_quad {E : Type*} [Field E] [NeZero (2 : E)] {u v : E}
    (hu : u ≠ 0) (hv : v ≠ 0) {p q : Polynomial E} (hq : q ≠ 0) :
    p ^ 2 ≠ (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * q ^ 2 := by
  classical
  intro heq
  let d := EuclideanDomain.gcd p q
  have hd_ne : d ≠ 0 := fun hd0 => hq (EuclideanDomain.gcd_eq_zero_iff.mp hd0).2
  obtain ⟨p₁, hp₁⟩ := EuclideanDomain.gcd_dvd_left p q
  obtain ⟨q₁, hq₁⟩ := EuclideanDomain.gcd_dvd_right p q
  have hcop : IsCoprime p₁ q₁ := by
    refine ⟨EuclideanDomain.gcdA p q, EuclideanDomain.gcdB p q, ?_⟩
    have hbez : d = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q :=
      EuclideanDomain.gcd_eq_gcd_ab p q
    apply mul_left_cancel₀ hd_ne
    calc
      d * (EuclideanDomain.gcdA p q * p₁ + EuclideanDomain.gcdB p q * q₁)
          = (d * p₁) * EuclideanDomain.gcdA p q + (d * q₁) * EuclideanDomain.gcdB p q := by
            simp only [mul_add, mul_comm, mul_left_comm]
      _ = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q := by rw [← hp₁, ← hq₁]
      _ = d * 1 := by rw [← hbez, mul_one]
  have heq₁ : p₁ ^ 2 = (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * q₁ ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd_ne)
    calc
      d ^ 2 * p₁ ^ 2 = (d * p₁) ^ 2 := (mul_pow d p₁ 2).symm
      _ = p ^ 2 := by rw [← hp₁]
      _ = (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * q ^ 2 := heq
      _ = (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * (d * q₁) ^ 2 := by rw [hq₁]
      _ = d ^ 2 * ((Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * q₁ ^ 2) := by
            rw [mul_pow, mul_left_comm]
  have hcop2 : IsCoprime (q₁ ^ 2) (p₁ ^ 2) := hcop.symm.pow
  have hdvd : q₁ ^ 2 ∣ p₁ ^ 2 :=
    ⟨Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2, by rw [heq₁, mul_comm]⟩
  have hunit2 : IsUnit (q₁ ^ 2) :=
    isUnit_of_dvd_one (hcop2.dvd_of_dvd_mul_right (by simpa using hdvd))
  have hunit : IsUnit q₁ := isUnit_of_mul_isUnit_left (by rwa [sq] at hunit2)
  obtain ⟨c, hc_unit, hc_eq⟩ := Polynomial.isUnit_iff.mp hunit
  have hc0 : c ≠ 0 := hc_unit.ne_zero
  let r : Polynomial E := Polynomial.C c⁻¹ * p₁
  have hr2 : r ^ 2 = Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2 := by
    dsimp [r]
    rw [mul_pow, heq₁, ← hc_eq, ← Polynomial.C_pow, ← Polynomial.C_pow]
    have hcinv : c⁻¹ ^ 2 * c ^ 2 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hc0, one_pow]
    rw [mul_comm (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2), ← mul_assoc,
      ← Polynomial.C_mul, hcinv, map_one, one_mul]
  have hdeg_rhs : (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2).natDegree = 2 := by
    apply le_antisymm
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hv
  have hdeg_lhs : (r ^ 2).natDegree = 2 * r.natDegree := by
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide)] at hr2
      have := congrArg (Polynomial.eval 0) hr2
      simp at this
      exact hu this.symm
    rw [sq, Polynomial.natDegree_mul hr0 hr0]
    omega
  have hrdeg : r.natDegree = 1 := by
    rw [hr2, hdeg_rhs] at hdeg_lhs
    omega
  have hr_eq : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X := by
    ext n
    rcases n with _ | _ | n
    · simp
    · simp
    · have hgt : r.natDegree < n + 2 := by omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  have hev0 : r.coeff 0 ^ 2 = u := by
    have h := congrArg (Polynomial.eval 0) hr2
    rw [hr_eq] at h
    simpa using h
  have hev1 : (r.coeff 0 + r.coeff 1) ^ 2 = u + v := by
    have h := congrArg (Polynomial.eval 1) hr2
    rw [hr_eq] at h
    simpa using h
  have hevm1 : (r.coeff 0 - r.coeff 1) ^ 2 = u + v := by
    have h := congrArg (Polynomial.eval (-1)) hr2
    rw [hr_eq] at h
    simpa [sub_eq_add_neg] using h
  have hprod0 : (2 : E) * ((2 : E) * (r.coeff 0 * r.coeff 1)) = 0 := by
    linear_combination hev1 - hevm1
  have hc0_ne : r.coeff 0 ≠ 0 := fun h => hu (by rw [← hev0, h, zero_pow (by decide)])
  have hc1_zero : r.coeff 1 = 0 := by
    rcases mul_eq_zero.mp hprod0 with h20 | h2
    · exact absurd h20 (NeZero.ne (2 : E))
    · rcases mul_eq_zero.mp h2 with h20 | h3
      · exact absurd h20 (NeZero.ne (2 : E))
      · rcases mul_eq_zero.mp h3 with z0 | z1
        · exact absurd z0 hc0_ne
        · exact z1
  rw [hc1_zero, add_zero] at hev1
  exact hv (by linear_combination hev0 - hev1)

lemma quadric_radicand_not_sq {K : Type*} [Field K] [NeZero (2 : K)]
    (b : Fin 10 → K) (hb : ∀ j : Fin 10, b j ≠ 0) :
    let R := MvPolynomial (Fin 8) K
    let L := FractionRing R
    let δ : L := - algebraMap K L (b 8)⁻¹ *
      (algebraMap K L (b 9) +
        ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2)
    ∀ r : L, r ^ 2 ≠ δ + 0 * r := by
  dsimp only
  set R := MvPolynomial (Fin 8) K
  set L := FractionRing R
  intro r hr
  rw [zero_mul, add_zero] at hr
  let P : R := MvPolynomial.C (- (b 8)⁻¹ * b 9) +
    ∑ k : Fin 8, MvPolynomial.C (- (b 8)⁻¹ * b k.castSucc.castSucc) * MvPolynomial.X k ^ 2
  have hP_map : algebraMap R L P = - algebraMap K L (b 8)⁻¹ *
      (algebraMap K L (b 9) +
        ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2) := by
    have hC : ∀ c : K, algebraMap R L (MvPolynomial.C c) = algebraMap K L c := fun _ => rfl
    simp only [P, map_add, map_sum, map_mul, map_pow, hC, map_neg]
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [← hP_map] at hr
  obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj (nonZeroDivisors R) r
  have hq_ne : (q : R) ≠ 0 := nonZeroDivisors.ne_zero q.2
  have hpoly_eq : p ^ 2 = P * (q : R) ^ 2 := by
    apply IsFractionRing.injective R L
    rw [map_pow, map_mul, map_pow, ← hpq]
    linear_combination (algebraMap R L (q : R)) ^ 2 * hr
  let R7 := MvPolynomial (Fin 7) K
  let E7 := FractionRing R7
  have _ : NeZero (2 : E7) := NeZero.nat_of_injective (n := 2) (algebraMap K E7).injective
  let φ : R →+* Polynomial E7 :=
    (Polynomial.mapRingHom (algebraMap R7 E7)).comp (MvPolynomial.finSuccEquiv K 7).toRingHom
  have hφ_inj : Function.Injective φ :=
    (Polynomial.map_injective _ (IsFractionRing.injective R7 E7)).comp
      (MvPolynomial.finSuccEquiv K 7).injective
  have hq'_ne : φ (q : R) ≠ 0 := fun h => hq_ne (hφ_inj (h.trans (map_zero φ).symm))
  let P7 : R7 := MvPolynomial.C (- (b 8)⁻¹ * b 9) +
    ∑ i : Fin 7, MvPolynomial.C (- (b 8)⁻¹ * b i.succ.castSucc.castSucc) * MvPolynomial.X i ^ 2
  have hP7_ne : P7 ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (0 : Fin 7 → K)) h0
    simp only [P7, map_add, map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), mul_zero, Finset.sum_const_zero, add_zero,
      map_zero] at hev
    exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hb 8))) (hb 9) hev
  let u : E7 := algebraMap R7 E7 P7
  let v : E7 := algebraMap K E7 (- (b 8)⁻¹ * b 0)
  have hu : u ≠ 0 := fun h => hP7_ne (IsFractionRing.injective R7 E7 (h.trans (map_zero _).symm))
  have hv : v ≠ 0 := fun h =>
    mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hb 8))) (hb 0)
      ((algebraMap K E7).injective (h.trans (map_zero _).symm))
  have hfin_C : ∀ c : K, (MvPolynomial.finSuccEquiv K 7) (MvPolynomial.C c) =
      Polynomial.C (MvPolynomial.C c) := fun c => (MvPolynomial.finSuccEquiv K 7).commutes c
  have hfin : (MvPolynomial.finSuccEquiv K 7) P =
      Polynomial.C P7 + Polynomial.C (MvPolynomial.C (- (b 8)⁻¹ * b 0)) * Polynomial.X ^ 2 := by
    have hsplit : P = MvPolynomial.C (- (b 8)⁻¹ * b 9) +
        (MvPolynomial.C (- (b 8)⁻¹ * b 0) * MvPolynomial.X 0 ^ 2 +
          ∑ i : Fin 7, MvPolynomial.C (- (b 8)⁻¹ * b i.succ.castSucc.castSucc) *
            MvPolynomial.X i.succ ^ 2) := by
      dsimp [P]
      rw [Fin.sum_univ_succ]
      rfl
    rw [hsplit, map_add, map_add, hfin_C (- (b 8)⁻¹ * b 9), _root_.map_mul (MvPolynomial.finSuccEquiv K 7) (MvPolynomial.C (- (b 8)⁻¹ * b 0)) (MvPolynomial.X 0 ^ 2), map_pow, hfin_C (- (b 8)⁻¹ * b 0), MvPolynomial.finSuccEquiv_X_zero]
    have hsum7 : (MvPolynomial.finSuccEquiv K 7)
          (∑ i : Fin 7, MvPolynomial.C (- (b 8)⁻¹ * b i.succ.castSucc.castSucc) *
            MvPolynomial.X i.succ ^ 2) =
        Polynomial.C (∑ i : Fin 7,
          MvPolynomial.C (- (b 8)⁻¹ * b i.succ.castSucc.castSucc) * MvPolynomial.X i ^ 2) := by
      rw [map_sum, map_sum Polynomial.C]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, hfin_C, MvPolynomial.finSuccEquiv_X_succ, ← Polynomial.C_pow,
        ← Polynomial.C_mul]
    rw [hsum7]
    dsimp [P7]
    rw [Polynomial.C_add, add_assoc, add_comm (Polynomial.C (MvPolynomial.C (- (b 8)⁻¹ * b 0)) * _),
      ← add_assoc]
  have hφP : φ P = Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2 := by
    change Polynomial.map (algebraMap R7 E7) ((MvPolynomial.finSuccEquiv K 7) P) = _
    rw [hfin]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X]
    rfl
  have hφ_eq : (φ p) ^ 2 = (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * (φ (q : R)) ^ 2 := by
    have := congrArg φ hpoly_eq
    simpa only [map_pow, map_mul, hφP] using this
  exact poly_not_sq_of_quad hu hv hq'_ne hφ_eq

lemma quadric_isotropic_point {K : Type*} [Field K] [NeZero (2 : K)]
    (b : Fin 10 → K) (hb : ∀ j : Fin 10, b j ≠ 0) :
    let R := MvPolynomial (Fin 8) K
    let L := FractionRing R
    let δ : L := - algebraMap K L (b 8)⁻¹ *
      (algebraMap K L (b 9) +
        ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2)
    let Q := QuadraticAlgebra L δ 0
    ∃ y : Fin 10 → Q, y ≠ 0 ∧ (∑ j : Fin 10, algebraMap K Q (b j) * y j ^ 2) = 0 := by
  dsimp only
  set R := MvPolynomial (Fin 8) K
  set L := FractionRing R
  set δ : L := - algebraMap K L (b 8)⁻¹ *
      (algebraMap K L (b 9) +
        ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2)
  set Q := QuadraticAlgebra L δ 0
  let y : Fin 10 → Q := fun j =>
    if h8 : j.val < 8 then
      algebraMap L Q (algebraMap R L (MvPolynomial.X ⟨j.val, h8⟩))
    else if j.val = 8 then
      QuadraticAlgebra.omega
    else
      1
  have hy8 : y 8 = QuadraticAlgebra.omega := by dsimp [y]
  have hy9 : y 9 = 1 := by dsimp [y]
  refine ⟨y, ?_, ?_⟩
  · intro hy0
    exact one_ne_zero (hy9.symm.trans (congrFun hy0 9))
  · have hsum10 : (∑ j : Fin 10, algebraMap K Q (b j) * y j ^ 2) =
        (∑ k : Fin 8, algebraMap K Q (b k.castSucc.castSucc) * y k.castSucc.castSucc ^ 2) +
          algebraMap K Q (b 8) * y 8 ^ 2 + algebraMap K Q (b 9) * y 9 ^ 2 := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      rfl
    rw [hsum10]
    have hyk : ∀ k : Fin 8, y k.castSucc.castSucc =
        algebraMap L Q (algebraMap R L (MvPolynomial.X k)) := by
      intro k
      dsimp [y]
      rw [if_pos k.isLt]
    have homega_sq : (QuadraticAlgebra.omega : Q) ^ 2 = algebraMap L Q δ := by
      simpa [sq] using (QuadraticAlgebra.omega_mul_omega_eq_algebraMap (a := δ) (b := (0 : L)))
    have halg : ∀ c : K, algebraMap K Q c = algebraMap L Q (algebraMap K L c) := fun _ => rfl
    simp only [hy8, hy9, hyk, homega_sq, one_pow, mul_one, halg]
    have hpull :
        (∑ k : Fin 8, algebraMap L Q (algebraMap K L (b k.castSucc.castSucc)) *
            algebraMap L Q (algebraMap R L (MvPolynomial.X k)) ^ 2) +
          algebraMap L Q (algebraMap K L (b 8)) * algebraMap L Q δ +
          algebraMap L Q (algebraMap K L (b 9)) =
        algebraMap L Q
          ((∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
              (algebraMap R L (MvPolynomial.X k)) ^ 2) +
            algebraMap K L (b 8) * δ + algebraMap K L (b 9)) := by
      simp only [map_add, map_sum, map_mul, map_pow]
    rw [hpull]
    have hb8_ne : algebraMap K L (b 8) ≠ 0 :=
      fun h => hb 8 ((algebraMap K L).injective (h.trans (map_zero _).symm))
    have hinner :
        (∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
            (algebraMap R L (MvPolynomial.X k)) ^ 2) +
          algebraMap K L (b 8) * δ + algebraMap K L (b 9) = 0 := by
      dsimp [δ]
      rw [map_inv₀]
      have hmul : algebraMap K L (b 8) * (- (algebraMap K L (b 8))⁻¹) = -1 := by
        rw [mul_neg, mul_inv_cancel₀ hb8_ne]
      linear_combination
        ((algebraMap K L (b 9) +
          ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
            (algebraMap R L (MvPolynomial.X k)) ^ 2)) * hmul
    rw [hinner, map_zero]


lemma anisotropic_ten_coeff_ne_zero {K : Type*} [Field K] (b : Fin 10 → K)
    (hb : ∀ y : Fin 10 → K, (∑ j : Fin 10, b j * y j ^ 2) = 0 → y = 0) :
    ∀ j : Fin 10, b j ≠ 0 := by
  classical
  intro j₀ hj₀
  let e : Fin 10 → K := Pi.single j₀ 1
  have hsum : (∑ j : Fin 10, b j * e j ^ 2) = 0 := by
    rw [Finset.sum_eq_single j₀]
    · simp [e, hj₀]
    · intro j _ hne
      simp [e, Pi.single_eq_of_ne hne]
    · intro h
      exact absurd (Finset.mem_univ j₀) h
  have h0 : e j₀ = 0 := congrFun (hb e hsum) j₀
  simp [e] at h0

lemma single_step_extension (hH2 : H2) (hH3 : H3) (hH4 : H4)
    (K : Type) [Field K] [NeZero (2 : K)] [Countable K] (a : Fin 9 → K)
    (ha_nz : ∀ i : Fin 9, a i ≠ 0)
    (ha_an : ∀ x : Fin 9 → K, (∑ i : Fin 9, a i * x i ^ 2) = 0 → x = 0)
    (ha_np : ∀ (c : K), c ≠ 0 → ∀ (u : Fin 4 → K), (∀ j : Fin 4, u j ≠ 0) →
      ∀ (T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K)),
        ¬ ∀ x : Fin 9 → K,
          (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i : Fin 9, a i * x i ^ 2)
    (ha_cl : ∀ p q : K, p ≠ 0 → q ≠ 0 →
      IsEmpty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
        Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K p 0 q)))
    (b : Fin 10 → K) :
    ∃ (K' : Type) (_ : Field K') (_ : Countable K') (f : K →+* K'),
      (∃ y : Fin 10 → K', y ≠ 0 ∧ (∑ j : Fin 10, f (b j) * y j ^ 2) = 0) ∧
      (∀ x : Fin 9 → K', (∑ i : Fin 9, f (a i) * x i ^ 2) = 0 → x = 0) ∧
      (∀ (c : K'), c ≠ 0 → ∀ (u : Fin 4 → K'), (∀ j : Fin 4, u j ≠ 0) →
        ∀ (T : (Fin 9 → K') →ₗ[K'] ((Fin 4 → Bool) → K')),
          ¬ ∀ x : Fin 9 → K',
            (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
              c * ∑ i : Fin 9, f (a i) * x i ^ 2) ∧
      (∀ p q : K', p ≠ 0 → q ≠ 0 →
        IsEmpty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K' (fun i => f (a i))) ≃ₐ[K']
          Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K' p 0 q))) := by
  classical
  by_cases hb_an : ∀ y : Fin 10 → K, (∑ j : Fin 10, b j * y j ^ 2) = 0 → y = 0
  · have hb_nz : ∀ j : Fin 10, b j ≠ 0 := anisotropic_ten_coeff_ne_zero b hb_an
    let R := MvPolynomial (Fin 8) K
    let L := FractionRing R
    let δ : L := - algebraMap K L (b 8)⁻¹ *
      (algebraMap K L (b 9) +
        ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2)
    let Q := QuadraticAlgebra L δ 0
    have _ : Countable R := countable_mvPolynomial_fin 8 K
    have _ : Countable L := countable_fractionRing R
    have hCQ : Countable Q := countable_quadraticAlgebra L δ 0
    have hnsq : Fact (∀ r : L, r ^ 2 ≠ δ + 0 * r) := ⟨quadric_radicand_not_sq b hb_nz⟩
    let hFQ : Field Q := inferInstance
    let f : K →+* Q := algebraMap K Q
    refine ⟨Q, hFQ, hCQ, f, quadric_isotropic_point b hb_nz,
      hH2 K a ha_nz ha_an ha_np ha_cl b hb_an,
      hH3 K a ha_nz ha_an ha_np ha_cl b hb_an,
      hH4 K a ha_nz ha_an ha_np ha_cl b hb_an⟩
  · push Not at hb_an
    obtain ⟨y, hy_eq, hy_ne⟩ := hb_an
    exact ⟨K, inferInstance, inferInstance, RingHom.id K, ⟨y, hy_ne, hy_eq⟩, ha_an, ha_np, ha_cl⟩

lemma exists_trans_maps (K : ℕ → Type) [∀ n, Field (K n)]
    (step : ∀ n, K n →+* K (n + 1)) :
    ∃ trans : ∀ (m n : ℕ), m ≤ n → K m →+* K n,
      (∀ (m : ℕ) (x : K m), trans m m le_rfl x = x) ∧
      (∀ {m n : ℕ} (h : m ≤ n) (x : K m),
        trans m (n + 1) (Nat.le_succ_of_le h) x = step n (trans m n h x)) ∧
      (∀ {l m n : ℕ} (h₁ : l ≤ m) (h₂ : m ≤ n) (x : K l),
        trans m n h₂ (trans l m h₁ x) = trans l n (le_trans h₁ h₂) x) := by
  let trans : ∀ (m n : ℕ), m ≤ n → K m →+* K n := fun m =>
    Nat.rec
      (fun h => by
        have hm : m = 0 := Nat.eq_zero_of_le_zero h
        subst hm
        exact RingHom.id (K 0))
      (fun n ih h =>
        if hlt : m ≤ n then (step n).comp (ih hlt)
        else by
          have hm : m = n + 1 := by omega
          subst hm
          exact RingHom.id (K (n + 1)))
  have trans_self : ∀ (m : ℕ) (x : K m), trans m m le_rfl x = x := by
    intro m x
    cases m with
    | zero => rfl
    | succ n =>
      dsimp only [trans]
      split_ifs with hlt
      · exact absurd hlt (Nat.not_succ_le_self n)
      · rfl
  have trans_succ : ∀ {m n : ℕ} (h : m ≤ n) (x : K m),
      trans m (n + 1) (Nat.le_succ_of_le h) x = step n (trans m n h x) := by
    intro m n h x
    dsimp only [trans]
    split_ifs
    rfl
  have trans_comp : ∀ {l m n : ℕ} (h₁ : l ≤ m) (h₂ : m ≤ n) (x : K l),
      trans m n h₂ (trans l m h₁ x) = trans l n (le_trans h₁ h₂) x := by
    intro l m n
    induction n with
    | zero =>
      intro h₁ h₂ x
      obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h₂
      obtain rfl : l = 0 := Nat.eq_zero_of_le_zero h₁
      rfl
    | succ n ih =>
      intro h₁ h₂ x
      by_cases hmn : m ≤ n
      · have hln : l ≤ n := le_trans h₁ hmn
        rw [trans_succ hmn, trans_succ hln, ih h₁ hmn x]
      · have hm : m = n + 1 := by omega
        subst hm
        exact trans_self (n + 1) (trans l (n + 1) h₁ x)
  exact ⟨trans, trans_self, trans_succ, trans_comp⟩

/- Direct limit (colimit) field of a countable directed sequence of fields in Type 0,
with compatible stage embeddings and finite-tuple lifting to a common stage. -/
lemma exists_direct_limit_field (K : ℕ → Type) [∀ n, Field (K n)]
    (step : ∀ n, K n →+* K (n + 1)) :
    ∃ (F : Type) (_ : Field F) (emb : ∀ n, K n →+* F),
      (∀ n (x : K n), emb (n + 1) (step n x) = emb n x) ∧
      (∀ (d : ℕ) (v : Fin d → F), ∃ (N : ℕ) (w : Fin d → K N), ∀ i : Fin d, v i = emb N (w i)) := by
  obtain ⟨trans, trans_self, trans_succ, trans_comp⟩ := exists_trans_maps K step
  let Rel : (Σ n : ℕ, K n) → (Σ n : ℕ, K n) → Prop := fun p q =>
    ∃ (k : ℕ) (hp : p.1 ≤ k) (hq : q.1 ≤ k), trans p.1 k hp p.2 = trans q.1 k hq q.2
  have hRel_equiv : Equivalence Rel := by
    refine ⟨?_, ?_, ?_⟩
    · intro p
      exact ⟨p.1, le_rfl, le_rfl, rfl⟩
    · intro p q ⟨k, hp, hq, heq⟩
      exact ⟨k, hq, hp, heq.symm⟩
    · intro p q r ⟨k₁, hp₁, hq₁, h₁⟩ ⟨k₂, hq₂, hr₂, h₂⟩
      let M := max k₁ k₂
      refine ⟨M, le_trans hp₁ (le_max_left _ _), le_trans hr₂ (le_max_right _ _), ?_⟩
      have e₁ : trans p.1 M (le_trans hp₁ (le_max_left _ _)) p.2 =
          trans q.1 M (le_trans hq₁ (le_max_left _ _)) q.2 := by
        rw [← trans_comp hp₁ (le_max_left k₁ k₂), ← trans_comp hq₁ (le_max_left k₁ k₂), h₁]
      have e₂ : trans q.1 M (le_trans hq₂ (le_max_right _ _)) q.2 =
          trans r.1 M (le_trans hr₂ (le_max_right _ _)) r.2 := by
        rw [← trans_comp hq₂ (le_max_right k₁ k₂), ← trans_comp hr₂ (le_max_right k₁ k₂), h₂]
      exact e₁.trans e₂
  let s : Setoid (Σ n : ℕ, K n) := ⟨Rel, hRel_equiv⟩
  let F : Type := Quotient s
  have hRel_trans : ∀ {m n : ℕ} (h : m ≤ n) (x : K m), Rel ⟨m, x⟩ ⟨n, trans m n h x⟩ :=
    fun h x => ⟨_, h, le_rfl, (trans_self _ _).symm⟩
  let fZero : F := Quotient.mk s ⟨0, 0⟩
  let fOne : F := Quotient.mk s ⟨0, 1⟩
  let fAdd : F → F → F := Quotient.lift₂
    (fun p q => Quotient.mk s ⟨max p.1 q.1,
      trans p.1 (max p.1 q.1) (le_max_left _ _) p.2 +
      trans q.1 (max p.1 q.1) (le_max_right _ _) q.2⟩)
    (by
      intro p₁ q₁ p₂ q₂ hp hq
      apply Quotient.sound
      rcases hp with ⟨k₁, hp₁, hp₂, hep⟩
      rcases hq with ⟨k₂, hq₁, hq₂, heq⟩
      let M := max (max (max p₁.1 q₁.1) (max p₂.1 q₂.1)) (max k₁ k₂)
      have h1 : max p₁.1 q₁.1 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
      have h2 : max p₂.1 q₂.1 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
      have hk1 : k₁ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
      have hk2 : k₂ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
      refine ⟨M, h1, h2, ?_⟩
      rw [map_add, map_add, trans_comp, trans_comp, trans_comp, trans_comp]
      have ep : trans p₁.1 M (le_trans (le_max_left _ _) h1) p₁.2 =
          trans p₂.1 M (le_trans (le_max_left _ _) h2) p₂.2 := by
        rw [← trans_comp hp₁ hk1, ← trans_comp hp₂ hk1, hep]
      have eq : trans q₁.1 M (le_trans (le_max_right _ _) h1) q₁.2 =
          trans q₂.1 M (le_trans (le_max_right _ _) h2) q₂.2 := by
        rw [← trans_comp hq₁ hk2, ← trans_comp hq₂ hk2, heq]
      rw [ep, eq])
  let fMul : F → F → F := Quotient.lift₂
    (fun p q => Quotient.mk s ⟨max p.1 q.1,
      trans p.1 (max p.1 q.1) (le_max_left _ _) p.2 *
      trans q.1 (max p.1 q.1) (le_max_right _ _) q.2⟩)
    (by
      intro p₁ q₁ p₂ q₂ hp hq
      apply Quotient.sound
      rcases hp with ⟨k₁, hp₁, hp₂, hep⟩
      rcases hq with ⟨k₂, hq₁, hq₂, heq⟩
      let M := max (max (max p₁.1 q₁.1) (max p₂.1 q₂.1)) (max k₁ k₂)
      have h1 : max p₁.1 q₁.1 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
      have h2 : max p₂.1 q₂.1 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
      have hk1 : k₁ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
      have hk2 : k₂ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
      refine ⟨M, h1, h2, ?_⟩
      rw [map_mul, map_mul, trans_comp, trans_comp, trans_comp, trans_comp]
      have ep : trans p₁.1 M (le_trans (le_max_left _ _) h1) p₁.2 =
          trans p₂.1 M (le_trans (le_max_left _ _) h2) p₂.2 := by
        rw [← trans_comp hp₁ hk1, ← trans_comp hp₂ hk1, hep]
      have eq : trans q₁.1 M (le_trans (le_max_right _ _) h1) q₁.2 =
          trans q₂.1 M (le_trans (le_max_right _ _) h2) q₂.2 := by
        rw [← trans_comp hq₁ hk2, ← trans_comp hq₂ hk2, heq]
      rw [ep, eq])
  let fNeg : F → F := Quotient.lift (fun p => Quotient.mk s ⟨p.1, -p.2⟩) (by
    intro p₁ p₂ ⟨k, h1, h2, heq⟩
    apply Quotient.sound
    exact ⟨k, h1, h2, by rw [map_neg, map_neg, heq]⟩)
  let fInv : F → F := Quotient.lift (fun p => Quotient.mk s ⟨p.1, p.2⁻¹⟩) (by
    intro p₁ p₂ ⟨k, h1, h2, heq⟩
    apply Quotient.sound
    exact ⟨k, h1, h2, by rw [map_inv₀, map_inv₀, heq]⟩)
  have mk_eq_trans : ∀ {m n : ℕ} (h : m ≤ n) (x : K m),
      Quotient.mk s ⟨m, x⟩ = Quotient.mk s ⟨n, trans m n h x⟩ :=
    fun h x => Quotient.sound (hRel_trans h x)
  have fAdd_same : ∀ (n : ℕ) (x y : K n),
      fAdd (Quotient.mk s ⟨n, x⟩) (Quotient.mk s ⟨n, y⟩) = Quotient.mk s ⟨n, x + y⟩ := by
    intro n x y
    apply Quotient.sound
    refine ⟨n, max_le le_rfl le_rfl, le_rfl, ?_⟩
    rw [map_add, trans_comp, trans_comp, trans_self, trans_self, trans_self]
  have fMul_same : ∀ (n : ℕ) (x y : K n),
      fMul (Quotient.mk s ⟨n, x⟩) (Quotient.mk s ⟨n, y⟩) = Quotient.mk s ⟨n, x * y⟩ := by
    intro n x y
    apply Quotient.sound
    refine ⟨n, max_le le_rfl le_rfl, le_rfl, ?_⟩
    rw [map_mul, trans_comp, trans_comp, trans_self, trans_self, trans_self]
  have hf_add_assoc : ∀ a b c : F, fAdd (fAdd a b) c = fAdd a (fAdd b c) := by
    intro a b c
    refine Quotient.inductionOn₃ a b c fun ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ => ?_
    let M := max (max i j) k
    have hi : i ≤ M := le_trans (le_max_left i j) (le_max_left _ k)
    have hj : j ≤ M := le_trans (le_max_right i j) (le_max_left _ k)
    have hk : k ≤ M := le_max_right _ k
    rw [mk_eq_trans hi x, mk_eq_trans hj y, mk_eq_trans hk z,
      fAdd_same, fAdd_same, fAdd_same, fAdd_same, add_assoc]
  have hf_zero_add : ∀ a : F, fAdd fZero a = a := by
    intro a
    refine Quotient.inductionOn a fun ⟨i, x⟩ => ?_
    change fAdd (Quotient.mk s ⟨0, 0⟩) (Quotient.mk s ⟨i, x⟩) = Quotient.mk s ⟨i, x⟩
    rw [mk_eq_trans (Nat.zero_le i) 0, map_zero, fAdd_same, zero_add]
  have hf_add_zero : ∀ a : F, fAdd a fZero = a := by
    intro a
    refine Quotient.inductionOn a fun ⟨i, x⟩ => ?_
    change fAdd (Quotient.mk s ⟨i, x⟩) (Quotient.mk s ⟨0, 0⟩) = Quotient.mk s ⟨i, x⟩
    rw [mk_eq_trans (Nat.zero_le i) 0, map_zero, fAdd_same, add_zero]
  have hf_neg_add_cancel : ∀ a : F, fAdd (fNeg a) a = fZero := by
    intro a
    refine Quotient.inductionOn a fun ⟨i, x⟩ => ?_
    change fAdd (Quotient.mk s ⟨i, -x⟩) (Quotient.mk s ⟨i, x⟩) = Quotient.mk s ⟨0, 0⟩
    rw [fAdd_same, neg_add_cancel, mk_eq_trans (Nat.zero_le i) 0, map_zero]
  have hf_add_comm : ∀ a b : F, fAdd a b = fAdd b a := by
    intro a b
    refine Quotient.inductionOn₂ a b fun ⟨i, x⟩ ⟨j, y⟩ => ?_
    rw [mk_eq_trans (le_max_left i j) x, mk_eq_trans (le_max_right i j) y,
      fAdd_same, fAdd_same, add_comm]
  have hf_mul_assoc : ∀ a b c : F, fMul (fMul a b) c = fMul a (fMul b c) := by
    intro a b c
    refine Quotient.inductionOn₃ a b c fun ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ => ?_
    let M := max (max i j) k
    have hi : i ≤ M := le_trans (le_max_left i j) (le_max_left _ k)
    have hj : j ≤ M := le_trans (le_max_right i j) (le_max_left _ k)
    have hk : k ≤ M := le_max_right _ k
    rw [mk_eq_trans hi x, mk_eq_trans hj y, mk_eq_trans hk z,
      fMul_same, fMul_same, fMul_same, fMul_same, mul_assoc]
  have hf_one_mul : ∀ a : F, fMul fOne a = a := by
    intro a
    refine Quotient.inductionOn a fun ⟨i, x⟩ => ?_
    change fMul (Quotient.mk s ⟨0, 1⟩) (Quotient.mk s ⟨i, x⟩) = Quotient.mk s ⟨i, x⟩
    rw [mk_eq_trans (Nat.zero_le i) 1, map_one, fMul_same, one_mul]
  have hf_mul_one : ∀ a : F, fMul a fOne = a := by
    intro a
    refine Quotient.inductionOn a fun ⟨i, x⟩ => ?_
    change fMul (Quotient.mk s ⟨i, x⟩) (Quotient.mk s ⟨0, 1⟩) = Quotient.mk s ⟨i, x⟩
    rw [mk_eq_trans (Nat.zero_le i) 1, map_one, fMul_same, mul_one]
  have hf_zero_mul : ∀ a : F, fMul fZero a = fZero := by
    intro a
    refine Quotient.inductionOn a fun ⟨i, x⟩ => ?_
    change fMul (Quotient.mk s ⟨0, 0⟩) (Quotient.mk s ⟨i, x⟩) = Quotient.mk s ⟨0, 0⟩
    rw [mk_eq_trans (Nat.zero_le i) 0, map_zero, fMul_same, zero_mul]
  have hf_mul_zero : ∀ a : F, fMul a fZero = fZero := by
    intro a
    refine Quotient.inductionOn a fun ⟨i, x⟩ => ?_
    change fMul (Quotient.mk s ⟨i, x⟩) (Quotient.mk s ⟨0, 0⟩) = Quotient.mk s ⟨0, 0⟩
    rw [mk_eq_trans (Nat.zero_le i) 0, map_zero, fMul_same, mul_zero]
  have hf_left_distrib : ∀ a b c : F, fMul a (fAdd b c) = fAdd (fMul a b) (fMul a c) := by
    intro a b c
    refine Quotient.inductionOn₃ a b c fun ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ => ?_
    let M := max (max i j) k
    have hi : i ≤ M := le_trans (le_max_left i j) (le_max_left _ k)
    have hj : j ≤ M := le_trans (le_max_right i j) (le_max_left _ k)
    have hk : k ≤ M := le_max_right _ k
    rw [mk_eq_trans hi x, mk_eq_trans hj y, mk_eq_trans hk z,
      fAdd_same, fMul_same, fMul_same, fMul_same, fAdd_same, left_distrib]
  have hf_right_distrib : ∀ a b c : F, fMul (fAdd a b) c = fAdd (fMul a c) (fMul b c) := by
    intro a b c
    refine Quotient.inductionOn₃ a b c fun ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ => ?_
    let M := max (max i j) k
    have hi : i ≤ M := le_trans (le_max_left i j) (le_max_left _ k)
    have hj : j ≤ M := le_trans (le_max_right i j) (le_max_left _ k)
    have hk : k ≤ M := le_max_right _ k
    rw [mk_eq_trans hi x, mk_eq_trans hj y, mk_eq_trans hk z,
      fAdd_same, fMul_same, fMul_same, fMul_same, fAdd_same, right_distrib]
  have hf_mul_comm : ∀ a b : F, fMul a b = fMul b a := by
    intro a b
    refine Quotient.inductionOn₂ a b fun ⟨i, x⟩ ⟨j, y⟩ => ?_
    rw [mk_eq_trans (le_max_left i j) x, mk_eq_trans (le_max_right i j) y,
      fMul_same, fMul_same, mul_comm]
  let fNsmul : ℕ → F → F := fun n x => Nat.rec fZero (fun _ acc => fAdd acc x) n
  let fZsmul : ℤ → F → F := fun z x =>
    match z with
    | Int.ofNat n => fNsmul n x
    | Int.negSucc n => fNeg (fNsmul (n + 1) x)
  let hCR : CommRing F :=
    { add := fAdd
      zero := fZero
      neg := fNeg
      mul := fMul
      one := fOne
      add_assoc := hf_add_assoc
      zero_add := hf_zero_add
      add_zero := hf_add_zero
      neg_add_cancel := hf_neg_add_cancel
      add_comm := hf_add_comm
      mul_assoc := hf_mul_assoc
      one_mul := hf_one_mul
      mul_one := hf_mul_one
      zero_mul := hf_zero_mul
      mul_zero := hf_mul_zero
      left_distrib := hf_left_distrib
      right_distrib := hf_right_distrib
      mul_comm := hf_mul_comm
      nsmul := fNsmul
      nsmul_zero := fun _ => rfl
      nsmul_succ := fun _ _ => rfl
      zsmul := fZsmul
      zsmul_zero' := fun _ => rfl
      zsmul_succ' := fun _ _ => rfl
      zsmul_neg' := fun _ _ => rfl }
  have hf_nontriv : ∃ a b : F, a ≠ b := by
    refine ⟨fZero, fOne, fun h => ?_⟩
    have hrel : Rel ⟨0, 0⟩ ⟨0, 1⟩ := Quotient.exact (s := s) h
    rcases hrel with ⟨k, h0, _, heq⟩
    rw [map_zero, map_one] at heq
    exact zero_ne_one heq
  have hf_mul_inv_cancel : ∀ a : F, a ≠ fZero → fMul a (fInv a) = fOne := by
    intro a
    refine Quotient.inductionOn a fun ⟨i, x⟩ hne => ?_
    have hx0 : x ≠ 0 := by
      intro h0
      apply hne
      subst h0
      change Quotient.mk s ⟨i, 0⟩ = Quotient.mk s ⟨0, 0⟩
      rw [mk_eq_trans (Nat.zero_le i) 0, map_zero]
    change fMul (Quotient.mk s ⟨i, x⟩) (Quotient.mk s ⟨i, x⁻¹⟩) = Quotient.mk s ⟨0, 1⟩
    rw [fMul_same, mul_inv_cancel₀ hx0, mk_eq_trans (Nat.zero_le i) 1, map_one]
  have hf_inv_zero : fInv fZero = fZero := by
    apply Quotient.sound
    exact ⟨0, le_rfl, le_rfl, by simp⟩
  let hFieldF : Field F :=
    { toCommRing := hCR
      inv := fInv
      exists_pair_ne := hf_nontriv
      mul_inv_cancel := hf_mul_inv_cancel
      inv_zero := hf_inv_zero
      nnqsmul := _
      qsmul := _ }
  let emb : ∀ n, K n →+* F := fun n =>
    { toFun := fun x => Quotient.mk s ⟨n, x⟩
      map_one' := by
        change Quotient.mk s ⟨n, 1⟩ = Quotient.mk s ⟨0, 1⟩
        rw [mk_eq_trans (Nat.zero_le n) 1, map_one]
      map_mul' := fun x y => (fMul_same n x y).symm
      map_zero' := by
        change Quotient.mk s ⟨n, 0⟩ = Quotient.mk s ⟨0, 0⟩
        rw [mk_eq_trans (Nat.zero_le n) 0, map_zero]
      map_add' := fun x y => (fAdd_same n x y).symm }
  refine ⟨F, hFieldF, emb, ?_, ?_⟩
  · intro n x
    apply Quotient.sound
    exact ⟨n + 1, le_rfl, Nat.le_succ n, by rw [trans_self, trans_succ le_rfl, trans_self]⟩
  · intro d v
    have hex : ∀ i : Fin d, ∃ p : Σ n : ℕ, K n, Quotient.mk s p = v i :=
      fun i => Quotient.exists_rep (v i)
    choose p hp using hex
    let N : ℕ := Finset.univ.sup fun i : Fin d => (p i).1
    let w : Fin d → K N := fun i =>
      trans (p i).1 N (Finset.le_sup (f := fun i : Fin d => (p i).1) (Finset.mem_univ i)) (p i).2
    refine ⟨N, w, fun i => ?_⟩
    rw [← hp i]
    apply Quotient.sound
    exact hRel_trans _ (p i).2

/- Cantor-dovetailing Merkurjev tower built from H1 (countable essential 9-form base) and H2
(single 10-form quadric extension), yielding a Type 0 field of characteristic not 2 where a
fixed diagonal 9-form remains anisotropic and every diagonal 10-form is isotropic. -/

lemma exists_u_invariant_nine_field_of_hypotheses (hH1 : H1) (hH2 : H2) (hH3 : H3) (hH4 : H4) :
    ∃ (F : Type) (_ : Field F) (_ : NeZero (2 : F)) (a : Fin 9 → F),
      (∀ x : Fin 9 → F, (∑ i : Fin 9, a i * x i ^ 2) = 0 → x = 0) ∧
      (∀ b : Fin 10 → F, ∃ y : Fin 10 → F, y ≠ 0 ∧ (∑ j : Fin 10, b j * y j ^ 2) = 0) := by
  classical
  let IsEss : ∀ (K : Type), Field K → (Fin 9 → K) → Prop :=
    fun K hF a =>
      let _ : Field K := hF
      (∀ i : Fin 9, a i ≠ 0) ∧
      (∀ x : Fin 9 → K, (∑ i : Fin 9, a i * x i ^ 2) = 0 → x = 0) ∧
      (∀ (c : K), c ≠ 0 → ∀ (u : Fin 4 → K), (∀ j : Fin 4, u j ≠ 0) →
        ∀ (T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K)),
          ¬ ∀ x : Fin 9 → K,
            (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
              c * ∑ i : Fin 9, a i * x i ^ 2) ∧
      (∀ p q : K, p ≠ 0 → q ≠ 0 →
        IsEmpty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
          Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K p 0 q)))
  let Stage : Type 1 :=
    Σ (K : Type) (hF : Field K),
      let _ : Field K := hF
      Σ (a : Fin 9 → K),
        PLift (NeZero (2 : K) ∧ Countable K ∧ IsEss K hF a) × (ℕ → ℕ → (Fin 10 → K))
  have hex_enum : ∀ (K : Type) [Field K] [Countable K],
      ∃ e : ℕ → (Fin 10 → K), Function.Surjective e := by
    intro K _ _
    have : Nonempty (Fin 10 → K) := ⟨0⟩
    exact exists_surjective_nat (Fin 10 → K)
  obtain ⟨K₀, hF₀, h2₀, hC₀, a₀, ha0_nz, ha0_an, ha0_np, ha0_cl⟩ := hH1
  let enum₀ : ℕ → (Fin 10 → K₀) := Classical.choose (hex_enum K₀)
  have henum₀ : Function.Surjective enum₀ := Classical.choose_spec (hex_enum K₀)
  let base : Stage :=
    ⟨K₀, hF₀, a₀, ⟨⟨h2₀, hC₀, ha0_nz, ha0_an, ha0_np, ha0_cl⟩⟩, fun _ m => enum₀ m⟩
  have hadv : ∀ (n : ℕ) (st : Stage),
      let _ : Field st.1 := st.2.1
      ∃ (st' : Stage),
        let _ : Field st'.1 := st'.2.1
        ∃ (f : st.1 →+* st'.1),
          (∀ i : Fin 9, st'.2.2.1 i = f (st.2.2.1 i)) ∧
          (∃ y : Fin 10 → st'.1, y ≠ 0 ∧
            (∑ j : Fin 10, f (st.2.2.2.2 (Nat.unpair n).1 (Nat.unpair n).2 j) * y j ^ 2) = 0) ∧
          (Function.Surjective (st'.2.2.2.2 (n + 1))) ∧
          (∀ r m j, r ≠ n + 1 → st'.2.2.2.2 r m j = f (st.2.2.2.2 r m j)) := by
    intro n st
    rcases st with ⟨K, hF, a, ⟨⟨h2, hC, ha_ess⟩⟩, S⟩
    let _ : Field K := hF
    have : NeZero (2 : K) := h2
    have : Countable K := hC
    let b : Fin 10 → K := S (Nat.unpair n).1 (Nat.unpair n).2
    obtain ⟨K', hF', hC', f, ⟨y, hy0, hy_eq⟩, ha'_an, ha'_np, ha'_cl⟩ :=
      single_step_extension hH2 hH3 hH4 K a ha_ess.1 ha_ess.2.1 ha_ess.2.2.1 ha_ess.2.2.2 b
    let _ : Field K' := hF'
    have : Countable K' := hC'
    have h2' : NeZero (2 : K') := by
      refine ⟨fun h => ?_⟩
      have hmap : f (2 : K) = (0 : K') := by
        rw [map_ofNat]
        exact h
      exact NeZero.ne (2 : K) (f.injective (by rw [hmap, map_zero]))
    have ha'_nz : ∀ i : Fin 9, f (a i) ≠ 0 :=
      fun i h => ha_ess.1 i (f.injective (by rw [h, map_zero]))
    obtain ⟨e', he'⟩ := hex_enum K'
    let S' : ℕ → ℕ → (Fin 10 → K') := fun r m =>
      if r = n + 1 then e' m else fun j => f (S r m j)
    let st' : Stage :=
      ⟨K', hF', fun i => f (a i), ⟨⟨h2', hC', ha'_nz, ha'_an, ha'_np, ha'_cl⟩⟩, S'⟩
    refine ⟨st', f, fun _ => rfl, ⟨y, hy0, hy_eq⟩, ?_, ?_⟩
    · intro w
      obtain ⟨m, hm⟩ := he' w
      refine ⟨m, ?_⟩
      change S' (n + 1) m = w
      simp [S', hm]
    · intro r m j hr
      change S' r m j = f (S r m j)
      simp [S', hr]
  have htower_ex : ∃ (tower : ℕ → Stage),
      Function.Surjective ((tower 0).2.2.2.2 0) ∧
      ∀ n : ℕ,
        let _ : Field (tower n).1 := (tower n).2.1
        let _ : Field (tower (n + 1)).1 := (tower (n + 1)).2.1
        ∃ f : (tower n).1 →+* (tower (n + 1)).1,
          (∀ i : Fin 9, (tower (n + 1)).2.2.1 i = f ((tower n).2.2.1 i)) ∧
          (∃ y : Fin 10 → (tower (n + 1)).1, y ≠ 0 ∧
            (∑ j : Fin 10, f ((tower n).2.2.2.2 (Nat.unpair n).1 (Nat.unpair n).2 j) * y j ^ 2) = 0) ∧
          (Function.Surjective ((tower (n + 1)).2.2.2.2 (n + 1))) ∧
          (∀ r m j, r ≠ n + 1 → (tower (n + 1)).2.2.2.2 r m j = f ((tower n).2.2.2.2 r m j)) :=
    ⟨Nat.rec base fun n st => Classical.choose (hadv n st), henum₀,
      fun n => Classical.choose_spec (hadv n _)⟩
  obtain ⟨tower, hsurj0, hstep_ex⟩ := htower_ex
  let K : ℕ → Type := fun n => (tower n).1
  let _ : ∀ n, Field (K n) := fun n => (tower n).2.1
  let step : ∀ n, K n →+* K (n + 1) := fun n => Classical.choose (hstep_ex n)
  have hstep_a : ∀ n (i : Fin 9), (tower (n + 1)).2.2.1 i = step n ((tower n).2.2.1 i) :=
    fun n => (Classical.choose_spec (hstep_ex n)).1
  have hstep_kill : ∀ n, ∃ y : Fin 10 → K (n + 1), y ≠ 0 ∧
      (∑ j : Fin 10, step n ((tower n).2.2.2.2 (Nat.unpair n).1 (Nat.unpair n).2 j) * y j ^ 2) = 0 :=
    fun n => (Classical.choose_spec (hstep_ex n)).2.1
  have hstep_surj : ∀ r : ℕ, Function.Surjective ((tower r).2.2.2.2 r) := by
    intro r
    cases r with
    | zero => exact hsurj0
    | succ n => exact (Classical.choose_spec (hstep_ex n)).2.2.1
  have hstep_S : ∀ n r m j, r ≠ n + 1 →
      (tower (n + 1)).2.2.2.2 r m j = step n ((tower n).2.2.2.2 r m j) :=
    fun n => (Classical.choose_spec (hstep_ex n)).2.2.2
  obtain ⟨F, hFieldF, emb, hemb_step, hlift⟩ := exists_direct_limit_field K step
  let _ : Field F := hFieldF
  have h2F : NeZero (2 : F) := by
    refine ⟨fun h => ?_⟩
    have hmap : emb 0 (2 : K 0) = (0 : F) := by
      rw [map_ofNat]
      exact h
    have h20 : (2 : K 0) ≠ 0 := (tower 0).2.2.2.1.down.1.out
    exact h20 ((emb 0).injective (by rw [hmap, map_zero]))
  have hemb_a : ∀ n (i : Fin 9), emb n ((tower n).2.2.1 i) = emb 0 ((tower 0).2.2.1 i) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro i
      rw [hstep_a n i, hemb_step n, ih i]
  have hemb_S : ∀ {r n : ℕ} (h : r ≤ n) (m : ℕ) (j : Fin 10),
      emb n ((tower n).2.2.2.2 r m j) = emb r ((tower r).2.2.2.2 r m j) := by
    intro r n
    induction n with
    | zero =>
      intro h m j
      obtain rfl : r = 0 := Nat.eq_zero_of_le_zero h
      rfl
    | succ n ih =>
      intro h m j
      by_cases hrn : r ≤ n
      · have hne : r ≠ n + 1 := by omega
        rw [hstep_S n r m j hne, hemb_step n, ih hrn m j]
      · have hr : r = n + 1 := by omega
        subst hr
        rfl
  let aF : Fin 9 → F := fun i => emb 0 ((tower 0).2.2.1 i)
  refine ⟨F, hFieldF, h2F, aF, ?_, ?_⟩
  · intro x hx
    obtain ⟨N, w, hw⟩ := hlift 9 x
    have hsum_emb : emb N (∑ i : Fin 9, (tower N).2.2.1 i * w i ^ 2) = 0 := by
      rw [map_sum]
      have hterm : ∀ i : Fin 9,
          emb N ((tower N).2.2.1 i * w i ^ 2) = aF i * x i ^ 2 := by
        intro i
        rw [map_mul, map_pow, hemb_a N i, hw i]
      simp only [hterm]
      exact hx
    have hsum_N : (∑ i : Fin 9, (tower N).2.2.1 i * w i ^ 2) = 0 :=
      (emb N).injective (by rw [hsum_emb, map_zero])
    have hw0 : w = 0 := (tower N).2.2.2.1.down.2.2.2.1 w hsum_N
    funext i
    rw [hw i, hw0]
    exact map_zero (emb N)
  · intro b
    obtain ⟨r, b₀, hb₀⟩ := hlift 10 b
    obtain ⟨m, hm⟩ := hstep_surj r b₀
    let n : ℕ := Nat.pair r m
    have hrn : r ≤ n := Nat.left_le_pair r m
    have hunp : Nat.unpair n = (r, m) := Nat.unpair_pair r m
    obtain ⟨y, hy0, hy_eq⟩ := hstep_kill n
    refine ⟨fun j => emb (n + 1) (y j), ?_, ?_⟩
    · intro h
      apply hy0
      funext j
      have hj : emb (n + 1) (y j) = 0 := congrFun h j
      exact (emb (n + 1)).injective (by rw [hj, Pi.zero_apply, map_zero])
    · have hpush : emb (n + 1) (∑ j : Fin 10,
          step n ((tower n).2.2.2.2 (Nat.unpair n).1 (Nat.unpair n).2 j) * y j ^ 2) = 0 := by
        rw [hy_eq, map_zero]
      rw [map_sum] at hpush
      have hterm : ∀ j : Fin 10,
          emb (n + 1) (step n ((tower n).2.2.2.2 (Nat.unpair n).1 (Nat.unpair n).2 j) * y j ^ 2) =
            b j * (emb (n + 1) (y j)) ^ 2 := by
        intro j
        rw [map_mul, map_pow, hemb_step n, hunp, hemb_S hrn m j]
        have hbj : (tower r).2.2.2.2 r m j = b₀ j := congrFun hm j
        rw [hbj, ← hb₀ j]
      simp only [hterm] at hpush
      exact hpush

lemma isGreatest_anisotropicDims_nine_of_forms (F : Type) [Field F] [NeZero (2 : F)]
    (a : Fin 9 → F)
    (ha : ∀ x : Fin 9 → F, (∑ i : Fin 9, a i * x i ^ 2) = 0 → x = 0)
    (hb : ∀ b : Fin 10 → F, ∃ y : Fin 10 → F, y ≠ 0 ∧ (∑ j : Fin 10, b j * y j ^ 2) = 0) :
    IsGreatest (QuadraticForm.anisotropicDims F) 9 := by
  refine ⟨?_, ?_⟩
  · rw [QuadraticForm.mem_anisotropicDims_iff]
    refine ⟨QuadraticMap.weightedSumSquares F a, fun x hx => ha x ?_⟩
    simpa only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul, sq] using hx
  · intro n hn
    rcases QuadraticForm.mem_anisotropicDims_iff.mp hn with ⟨Q, hQ⟩
    by_contra hlt
    have hn10 : 10 ≤ n := by omega
    let _ : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne (2 : F))
    obtain ⟨w, ⟨e⟩⟩ := Q.equivalent_weightedSumSquares
    have hfr : Module.finrank F (Fin n → F) = n := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    let emb10 : Fin 10 ↪ Fin (Module.finrank F (Fin n → F)) :=
      ⟨fun j => ⟨j.val, by omega⟩, fun j₁ j₂ h =>
        Fin.ext (congrArg (Fin.val (n := Module.finrank F (Fin n → F))) h)⟩
    let b : Fin 10 → F := fun j => w (emb10 j)
    obtain ⟨y, hy0, hy_eq⟩ := hb b
    let z : Fin (Module.finrank F (Fin n → F)) → F := fun i =>
      if hi : i.val < 10 then y ⟨i.val, hi⟩ else 0
    have hz_emb : ∀ j : Fin 10, z (emb10 j) = y j := by
      intro j
      change (if hi : j.val < 10 then y ⟨j.val, hi⟩ else 0) = y j
      split_ifs with hi
      · rfl
      · exact absurd j.isLt hi
    have hz_ne : z ≠ 0 := by
      intro hz0
      apply hy0
      funext j
      have h0 : z (emb10 j) = 0 := congrFun hz0 (emb10 j)
      rwa [hz_emb j] at h0
    have hz_val : QuadraticMap.weightedSumSquares F w z = 0 := by
      rw [QuadraticMap.weightedSumSquares_apply]
      have hsub : (Finset.univ.map emb10) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_map]
        have hterm : ∀ j : Fin 10, w (emb10 j) • (z (emb10 j) * z (emb10 j)) = b j * y j ^ 2 := by
          intro j
          rw [hz_emb j, smul_eq_mul, sq]
        simp only [hterm]
        exact hy_eq
      · intro i _ hi
        have hge : ¬ i.val < 10 := by
          intro hlt10
          apply hi
          rw [Finset.mem_map]
          exact ⟨⟨i.val, hlt10⟩, Finset.mem_univ _, Fin.ext rfl⟩
        change w i • ((if h : i.val < 10 then y ⟨i.val, h⟩ else 0) *
          (if h : i.val < 10 then y ⟨i.val, h⟩ else 0)) = 0
        simp [hge]
    have hv0 : e.symm z = 0 := hQ (e.symm z) (by rw [e.symm.map_app, hz_val])
    have hz0 : z = 0 := by
      have h1 : e (e.symm z) = e 0 := congrArg e hv0
      simpa using h1
    exact hz_ne hz0


theorem main : H1 → H2 → H3 → H4 → type_of% @KaplanskyUInvariant.u_invariant_values.variants.nine := by
  intro hH1 hH2 hH3 hH4
  obtain ⟨F, hFieldF, h2F, a, ha, hb⟩ := exists_u_invariant_nine_field_of_hypotheses hH1 hH2 hH3 hH4
  exact ⟨F, hFieldF, h2F, isGreatest_anisotropicDims_nine_of_forms F a ha hb⟩

end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R2
