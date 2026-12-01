import Mathlib.Probability.Independence.Basic
import Mathlib.GroupTheory.GroupAction.SubMulAction

/-!
# Cartesian square root of a measure preserving action

Source: https://mathoverflow.net/questions/224397

A probability measure preserving action of a countable discrete group has a
Cartesian square root exactly under the following internal criterion. On an
invariant conull part of the action there is a measure preserving involution
commuting with the action and an invariant equivalence relation. The quotient
admits a measurable structure for which the quotient map and the induced
translates are measurable. The quotient maps before and after applying the
involution are independent, and their joint map is a measurable embedding.

A conull chart parametrizes an invariant measurable subset of full measure.
Two charts on a common measured action express isomorphism on invariant
conull subsets. The product action on the left is the diagonal action.
-/

namespace OMA.S_mo_224397

open MeasureTheory ProbabilityTheory

universe u v

/-- Each group element acts by a measurable map preserving the measure. -/
def PreservesMeasure {G : Type v} {X : Type u} [SMul G X] [MeasurableSpace X]
    (ν : Measure X) : Prop :=
  ∀ g : G, MeasurePreserving (fun x : X => g • x) ν ν

/-- An equivariant measured parametrization of an invariant conull subset. -/
def IsConullChart {G : Type v} {W X : Type u} [MeasurableSpace W] [MeasurableSpace X]
    [SMul G W] [SMul G X] (ρ : Measure W) (ν : Measure X) (i : W → X) : Prop :=
  MeasurableEmbedding i ∧ MeasurePreserving i ρ ν ∧
    ∀ (g : G) (w : W), i (g • w) = g • i w

/-- The given action is isomorphic modulo null sets to a diagonal square. -/
def HasCartesianRoot {G : Type v} {X : Type u} [Group G] [MeasurableSpace X]
    [MulAction G X] (ν : Measure X) : Prop :=
  ∃ (Y : Type u) (mY : MeasurableSpace Y) (aY : MulAction G Y),
    letI := mY
    letI := aY
    ∃ (μ : Measure Y), IsProbabilityMeasure μ ∧ PreservesMeasure (G := G) μ ∧
      ∃ (W : Type u) (mW : MeasurableSpace W) (aW : MulAction G W),
        letI := mW
        letI := aW
        ∃ (ρ : Measure W) (i : W → X) (f : W → Y × Y),
          IsConullChart (G := G) ρ ν i ∧ IsConullChart (G := G) ρ (μ.prod μ) f

/-- The translate defined on classes of a group-invariant equivalence relation. -/
def quotientTranslate {G : Type v} {W : Type u} [SMul G W] (r : Setoid W)
    (hr : ∀ (g : G) ⦃x y : W⦄, r x y → r (g • x) (g • y))
    (g : G) : Quotient r → Quotient r :=
  Quotient.map (fun x => g • x) (hr g)

/-- The two coordinate observations come from one quotient and an internal involution. -/
def HasIndependentFlip {G : Type v} {X : Type u} [Group G] [MeasurableSpace X]
    [MulAction G X] (ν : Measure X) : Prop :=
  ∃ (W : Type u) (mW : MeasurableSpace W) (aW : MulAction G W),
    letI := mW
    letI := aW
    ∃ (ρ : Measure W) (i : W → X), IsConullChart (G := G) ρ ν i ∧
      ∃ (s : W → W), Function.Involutive s ∧ MeasurePreserving s ρ ρ ∧
        (∀ (g : G) (x : W), s (g • x) = g • s x) ∧
        ∃ (r : Setoid W)
          (hr : ∀ (g : G) ⦃x y : W⦄, r x y → r (g • x) (g • y))
          (mQ : MeasurableSpace (Quotient r)),
          letI := mQ
          let q : W → Quotient r := Quotient.mk r
          Measurable q ∧ (∀ g : G, Measurable (quotientTranslate r hr g)) ∧
            IndepFun q (q ∘ s) ρ ∧ MeasurableEmbedding (fun x : W => (q x, q (s x)))

theorem main :
    ∀ {G : Type v} [Group G] [Countable G] {X : Type u} [MeasurableSpace X]
      [MulAction G X] (ν : Measure X) [IsProbabilityMeasure ν],
      PreservesMeasure (G := G) ν →
        (HasCartesianRoot (G := G) ν ↔ HasIndependentFlip (G := G) ν) := by
  sorry

end OMA.S_mo_224397
