import Mathlib

/-!
# Product rule and integration by parts in a Bochner Sobolev space

Source: https://mathoverflow.net/questions/461964
Credit: @harryxo

The question asks whether the product of two functions in temporal `H¹` with values in
spatial `L²(Ω)` has the stated product derivative in temporal `L²` with values in
spatial `L¹(Ω)`, and whether the integration by parts identity holds there.

Formalization notes:
* Spatial functions are real Lebesgue equivalence classes, with volume restricted to the
  open set `Ω`. The product map is the pointwise product on these classes given by Hölder.
* On a finite interval, the continuous representative of a Bochner Sobolev function is
  its initial value plus the indefinite Bochner integral of its weak derivative.
  This representation parametrizes the two input functions by their initial values and
  square-integrable derivatives. The condition `IsPrimitive` uses the same characterization
  for the claimed derivative of the product.
* The time measure uses `Ioc 0 T`, which agrees almost everywhere with the open interval.
  The identity holds in spatial `L¹(Ω)` with the continuous representatives at the endpoints.

`main` states both the product derivative rule and the integration by parts identity.
-/

namespace OMA.S_mo_461964

open Set MeasureTheory
open scoped ENNReal

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable abbrev SpatialLp {n : ℕ} (p : ℝ≥0∞) (Ω : Set (Space n)) :=
  Lp ℝ p (volume.restrict Ω)

noncomputable def spatialMul {n : ℕ} (Ω : Set (Space n)) :
    SpatialLp 2 Ω →L[ℝ] SpatialLp 2 Ω →L[ℝ] SpatialLp 1 Ω := by
  letI : ENNReal.HolderTriple 2 2 1 := by
    simpa using (NNReal.HolderConjugate.two_two.coe_ennreal : _)
  exact (ContinuousLinearMap.mul ℝ ℝ).holderL (volume.restrict Ω) 2 2 1

noncomputable def primitive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (f : ℝ → E) (t : ℝ) : E :=
  x + ∫ s in 0..t, f s

def IsPrimitive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (u du : ℝ → E) : Prop :=
  MemLp du 2 (volume.restrict (Ioc 0 T)) ∧ ∀ t ∈ Icc 0 T, u t = primitive (u 0) du t

theorem main : ∀ (n : ℕ) (Ω : Set (Space n)), IsOpen Ω →
    ∀ T : ℝ, 0 < T →
    ∀ (a b : SpatialLp 2 Ω) (du dv : ℝ → SpatialLp 2 Ω),
      MemLp du 2 (volume.restrict (Ioc 0 T)) →
      MemLp dv 2 (volume.restrict (Ioc 0 T)) →
      let u := primitive a du
      let v := primitive b dv
      let B := spatialMul Ω
      IsPrimitive T (fun t ↦ B (u t) (v t))
        (fun t ↦ B (du t) (v t) + B (u t) (dv t)) ∧
      (∫ t in 0..T, B (du t) (v t)) =
        B (u T) (v T) - B (u 0) (v 0) - ∫ t in 0..T, B (u t) (dv t) := by
  sorry

end OMA.S_mo_461964
