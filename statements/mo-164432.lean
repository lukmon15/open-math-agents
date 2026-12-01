import Mathlib

/-!
# Differential of Haar integral function

Source: https://mathoverflow.net/questions/164432
Credit: @xor2k

The post reads: 'Let C^k action of a compact Lie group G on R^m, D(g) denote the differential of
the map x in R^m |-> g(x) in R^m at the origin and mu is the normalized Haar mesure on G,
consider a map: F(x) = int_G D(g)^{-1}(g(x)) d mu. How to calculate the differential DF of F at
origin? Is this right? DF(x) = int_G D(g)^{-1}(D(g)(x)) d mu = int_G D(g^{-1}) D(g)(x) d mu
= int_G D(g^{-1} g)(x) d mu = x'

`main` is the positive answer to 'Is this right?': the differential of `F` at the origin is the
identity map, `DF(x) = x`.

Reading choices.
* `R^m` is `EuclideanSpace ℝ (Fin m)`, and the group acts on it through a `MulAction`, written
  `g • x` for the post's `g(x)`.
* `G` is a compact topological group with its Borel sigma-algebra, and `mu` is a Haar measure of
  total mass one. A compact Lie group is such a group; no manifold structure on `G` is used.
* 'C^k action' (with `k ≥ 1`, needed for the differentials in the post to exist) is used through
  the consequences that a C^k map `G x R^m → R^m` has: the action map is jointly continuous
  (`ContinuousSMul`), every map `x |-> g • x` is continuously differentiable, and its differential
  at `x` depends jointly continuously on `(g, x)`. So the statement covers every C^k action of a
  compact Lie group with `k ≥ 1`, and a little more.
* `D g` is the Fréchet derivative of `x |-> g • x` at the origin. `D(g)^{-1}` is
  `ContinuousLinearMap.inverse (D g)`, the inverse continuous linear map (by Mathlib convention
  it is `0` for a map that is not invertible; under the hypotheses every `D g` is invertible).
* The post does not say that the origin is a fixed point of the action (it is in Bochner's
  linearization argument, where this `F` comes from, and the middle steps of the displayed
  computation use it). The final claim `DF(x) = x` does not need it, so it is not assumed.
* `F x` is the Bochner integral of `g |-> D(g)^{-1} (g • x)` over `G`, and 'the differential of
  `F` at origin is `x |-> x`' is `HasFDerivAt F (ContinuousLinearMap.id ℝ _) 0`.

The April 2024 data dump contains no answer to this question; later answers were not available.
-/

namespace OMA.S_mo_164432

open MeasureTheory

/-- `D g`: the differential at the origin of the map `x |-> g • x`. -/
noncomputable def D {m : ℕ} {G : Type*} [Group G] [MulAction G (EuclideanSpace ℝ (Fin m))]
    (g : G) : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  fderiv ℝ (fun x : EuclideanSpace ℝ (Fin m) => g • x) 0

/-- `F x = ∫_G D(g)^{-1} (g • x) d mu`. -/
noncomputable def F {m : ℕ} {G : Type*} [Group G] [MulAction G (EuclideanSpace ℝ (Fin m))]
    [MeasurableSpace G] (μ : Measure G) (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  ∫ g, (D g).inverse (g • x) ∂μ

/-- The differential of `F` at the origin is the identity. -/
theorem main :
    ∀ (m : ℕ) (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
      [MeasurableSpace G] [BorelSpace G]
      [MulAction G (EuclideanSpace ℝ (Fin m))] [ContinuousSMul G (EuclideanSpace ℝ (Fin m))]
      (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ],
      (∀ g : G, ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin m) => g • x)) →
      Continuous (fun p : G × EuclideanSpace ℝ (Fin m) =>
        fderiv ℝ (fun x : EuclideanSpace ℝ (Fin m) => p.1 • x) p.2) →
      HasFDerivAt (F μ) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) 0 := by
  sorry

end OMA.S_mo_164432
