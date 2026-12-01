import Mathlib

/-!
# Simultaneous Hahn-Banach theorem

Source: https://mathoverflow.net/questions/352834 (burtonpeterj, 16 February 2020)
Credit: @sobrien032

Question (MathOverflow 352834). Let `C(𝕋)` be the Banach algebra of continuous functions on the
unit circle. Let `n ∈ ℕ` and let `P_n(𝕋)` be the subspace of trigonometric polynomials of degree at
most `n`. Let `N ∈ ℕ` and let `ℓ_1, …, ℓ_N` be positive linear functionals on `P_n(𝕋)`. Define
`A_{j,k} = sup_{0 < p ∈ P_n(𝕋)} ℓ_j(p) / ℓ_k(p)`.
Do there exist positive linear extensions `ℓ̃_1, …, ℓ̃_N` of `ℓ_1, …, ℓ_N` to all of `C(𝕋)` such
that `ℓ̃_j(f) ≤ A_{j,k} ℓ̃_k(f)` for all nonnegative `f ∈ C(𝕋)` and all `j, k ∈ {1, …, N}`?

`main` states the affirmative answer: for every `n`, every `N` and every family of positive linear
functionals `ℓ_1, …, ℓ_N` on `P_n(𝕋)`, such simultaneous extensions exist.

Conventions:
* `𝕋` is Mathlib's `Circle`, the unit circle `{z ∈ ℂ : |z| = 1}`, and `C(𝕋)` is `C(Circle, ℂ)`, the
  complex-valued continuous functions (the Banach algebra of the question). The real-valued version
  of the question is equivalent: a positive functional is real on real-valued functions and is
  determined by those values, so restriction and complexification match positive functionals,
  their extensions and the constants `A_{j,k}` of the two versions.
* `monomial m` is the function `z ↦ z ^ m` for `m : ℤ` (that is `θ ↦ e^{imθ}`), and
  `trigPoly n` is `P_n(𝕋)`: the complex linear span of the `monomial m` with `-n ≤ m ≤ n`.
* Order: with `open scoped ComplexOrder`, `0 ≤ w` for `w : ℂ` means that `w` is real and `≥ 0`,
  and `0 < w` that `w` is real and `> 0`. A function `f ∈ C(𝕋)` is nonnegative when `0 ≤ f z` for
  every `z`. A positive linear functional on `P_n(𝕋)` (`IsPositiveFunctional`) is a `ℂ`-linear map
  `ℓ : P_n(𝕋) → ℂ` with `0 ≤ ℓ p` for every pointwise nonnegative `p ∈ P_n(𝕋)`.
* `A_{j,k}` is `ratioSup (ℓ j) (ℓ k)`. The condition `0 < p ∈ P_n(𝕋)` under the supremum is read as:
  `p ∈ P_n(𝕋)` and `p z > 0` for every `z ∈ 𝕋`. For such `p` both `ℓ_j(p)` and `ℓ_k(p)` are real
  and `≥ 0`; their quotient is taken in `[0, ∞]` (`ENNReal`, where `x / 0 = ∞` for `x > 0` and
  `0 / 0 = 0`; a zero denominator occurs only for `ℓ_k = 0`), and the supremum is taken in
  `[0, ∞]`, so an unbounded quotient gives `A_{j,k} = ∞` rather than a junk real value. Reading
  `0 < p` as `p ≥ 0, p ≠ 0` instead gives the same `A_{j,k}` (compare `p` with `p + ε`).
* For `A_{j,k} < ∞` the required inequality is `ℓ̃_j(f) ≤ A_{j,k} ℓ̃_k(f)` for every nonnegative `f`,
  compared in `ℂ` (both sides are real). For `A_{j,k} = ∞` no inequality is required: an infinite
  upper bound bounds nothing. This is the weakest reading of that case, so it can only make the
  claim easier to satisfy.
* The extensions `L j` are `ℂ`-linear maps `C(𝕋) → ℂ` that are positive (`0 ≤ L j f` for every
  nonnegative `f`) and agree with `ℓ j` on `P_n(𝕋)`. Continuity is not required: positive linear
  functionals on `C(𝕋)` are automatically bounded.
* The functionals are indexed by `Fin N`, that is `0, …, N - 1` instead of `1, …, N`. Both `n` and
  `N` range over all of `ℕ`. The cases `N = 0` (no functionals: vacuous) and `n = 0` (constants:
  multiples of one point evaluation are extensions with all the bounds) are true, so including
  them changes nothing.
* Nothing in the question is dropped.
-/

namespace OMA.S_mo_352834

open scoped ComplexOrder

/-- The trigonometric monomial `z ↦ z ^ m` (`m : ℤ`) on the unit circle, as an element of
`C(𝕋)`. -/
noncomputable def monomial (m : ℤ) : C(Circle, ℂ) where
  toFun z := (z : ℂ) ^ m
  continuous_toFun := continuous_subtype_val.zpow₀ m fun z => Or.inl (Circle.coe_ne_zero z)

/-- `P_n(𝕋)`: the trigonometric polynomials of degree at most `n`, i.e. the complex linear span
of the monomials `z ↦ z ^ m` with `-n ≤ m ≤ n`. -/
noncomputable def trigPoly (n : ℕ) : Submodule ℂ C(Circle, ℂ) :=
  Submodule.span ℂ (monomial '' Set.Icc (-(n : ℤ)) n)

/-- `ℓ` is a positive linear functional on `P_n(𝕋)`: `ℓ p` is real and `≥ 0` whenever
`p ∈ P_n(𝕋)` is (real and) `≥ 0` at every point of the circle. -/
def IsPositiveFunctional {n : ℕ} (ℓ : trigPoly n →ₗ[ℂ] ℂ) : Prop :=
  ∀ p : trigPoly n, (∀ z, 0 ≤ (p : C(Circle, ℂ)) z) → 0 ≤ ℓ p

/-- `A_{j,k} = sup_{0 < p ∈ P_n(𝕋)} ℓ_j(p) / ℓ_k(p)`, the supremum over the trigonometric
polynomials `p` that are strictly positive on the circle, with the quotient and the supremum taken
in `[0, ∞]`. -/
noncomputable def ratioSup {n : ℕ} (ℓj ℓk : trigPoly n →ₗ[ℂ] ℂ) : ENNReal :=
  ⨆ (p : trigPoly n) (_ : ∀ z, 0 < (p : C(Circle, ℂ)) z),
    ENNReal.ofReal (ℓj p).re / ENNReal.ofReal (ℓk p).re

/-- Simultaneous positive extension with the same ratio bounds: every family of positive linear
functionals `ℓ_0, …, ℓ_{N-1}` on `P_n(𝕋)` has positive linear extensions `L_0, …, L_{N-1}` to
`C(𝕋)` with `L_j f ≤ A_{j,k} L_k f` for every nonnegative `f ∈ C(𝕋)` and all `j, k` (for every
finite `A_{j,k}`). -/
theorem main : ∀ (n N : ℕ) (ℓ : Fin N → (trigPoly n →ₗ[ℂ] ℂ)),
    (∀ j, IsPositiveFunctional (ℓ j)) →
    ∃ L : Fin N → (C(Circle, ℂ) →ₗ[ℂ] ℂ),
      (∀ j (f : C(Circle, ℂ)), (∀ z, 0 ≤ f z) → 0 ≤ L j f) ∧
      (∀ j (p : trigPoly n), L j p = ℓ j p) ∧
      (∀ j k, ratioSup (ℓ j) (ℓ k) ≠ ⊤ → ∀ f : C(Circle, ℂ), (∀ z, 0 ≤ f z) →
        L j f ≤ ((ratioSup (ℓ j) (ℓ k)).toReal : ℂ) * L k f) := by
  sorry

end OMA.S_mo_352834
