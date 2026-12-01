import Mathlib

/-!
Source: https://mathoverflow.net/questions/196356

As in the question, `ψ : ℝ → ℝ` is non-negative and convex with `ψ 0 < 1` (neither `ψ 0 = 0` nor
monotonicity is assumed), and the Luxemburg norm uses `ψ (X / c)` without absolute value. The convex
conjugate `ψ* y = sup_x (x * y - ψ x)` may be `+∞` (for the paper's own example `ψ x = exp x / 2`
it is infinite on `y < 0`), so it is valued in `EReal`. For a function `φ` bounded below,
`E[φ (X / c)] ≤ 1` means that `φ (X / c)` is finite almost surely, integrable, with integral at
most `1`. The inequality between real numbers is read when both norms are finite, i.e. when both
sets of admissible `c` are non-empty. `E[XY]` is the Bochner integral: under these hypotheses only
the positive part of `XY` is controlled, and `XY` may fail to be integrable (then `E[XY] = -∞` in
the extended sense, while the Bochner integral is `0`; both lie below the non-negative right-hand side).
-/

open MeasureTheory

namespace OMA.S_mo_196356

/-- The convex (Fenchel) conjugate `ψ* y = sup_x (x * y - ψ x)`, with values in `(-∞, +∞]`. -/
noncomputable def conj (ψ : ℝ → ℝ) (y : ℝ) : EReal :=
  ⨆ x : ℝ, ((x * y - ψ x : ℝ) : EReal)

/-- `c` is admissible for `X` and `φ` (a function bounded below, with values in `(-∞, +∞]`):
`c > 0` and `E[φ (X / c)] ≤ 1`, i.e. `φ (X / c)` is finite almost surely, integrable,
and has integral at most `1`. -/
def Admissible {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (φ : ℝ → EReal)
    (X : Ω → ℝ) (c : ℝ) : Prop :=
  0 < c ∧ (∀ᵐ ω ∂μ, φ (X ω / c) ≠ ⊤) ∧ Integrable (fun ω => (φ (X ω / c)).toReal) μ ∧
    ∫ ω, (φ (X ω / c)).toReal ∂μ ≤ 1

/-- The Luxemburg–Orlicz norm `‖X‖_φ = inf {c > 0 | E[φ (X / c)] ≤ 1}`. -/
noncomputable def orliczNorm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (φ : ℝ → EReal)
    (X : Ω → ℝ) : ℝ :=
  sInf {c : ℝ | Admissible μ φ X c}

theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ψ : ℝ → ℝ), (∀ x, 0 ≤ ψ x) → ConvexOn ℝ Set.univ ψ → ψ 0 < 1 →
    ∀ X Y : Ω → ℝ, Measurable X → Measurable Y →
    {c : ℝ | Admissible μ (fun x => (ψ x : EReal)) X c}.Nonempty →
    {c : ℝ | Admissible μ (conj ψ) Y c}.Nonempty →
    ∫ ω, X ω * Y ω ∂μ ≤
      2 * orliczNorm μ (fun x => (ψ x : EReal)) X * orliczNorm μ (conj ψ) Y := by sorry

end OMA.S_mo_196356
