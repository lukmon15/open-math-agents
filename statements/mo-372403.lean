import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
Problem: mo-372403 — Does there exist an injective Lipschitz map on the disk whose gradient
switches between two given matrices?
Source: https://mathoverflow.net/questions/372403
LeftToSolve: https://lefttosolve.com/p/mo-372403

Let `A, B` be real `2 × 2` matrices with positive determinants and `rank(A - B) = 1`, and let
`D ⊆ ℝ²` be the closed unit disk. Does there exist a Lipschitz map `u : D → D` such that:
1. `∇u ∈ {A, B}` a.e. in `D` (genuinely switching between `A` and `B`, i.e., taking both
   values on subsets of `D` of positive Lebesgue measure),
2. `u` is surjective onto `D`,
3. `u⁻¹(y) ∩ D` is a singleton for almost every `y ∈ D`?
-/

namespace OMA.S_mo_372403

open MeasureTheory
open scoped NNReal

/-- A Lipschitz map `u` on the closed unit disk `D = closedBall 0 1 ⊆ ℝ²` sending `D`
surjectively onto `D`, whose Fréchet derivative lies in `{A, B}` a.e. in `D` and whose
fibers `u⁻¹(y) ∩ D` are singletons for a.e. `y ∈ D`. -/
def IsValidDiskMap (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∃ K : ℝ≥0, LipschitzOnWith K u (Metric.closedBall 0 1)) ∧
  u '' Metric.closedBall 0 1 = Metric.closedBall 0 1 ∧
  (∀ᵐ x ∂(volume.restrict (Metric.closedBall 0 1)),
    HasFDerivWithinAt u A.toEuclideanLin.toContinuousLinearMap (Metric.closedBall 0 1) x ∨
    HasFDerivWithinAt u B.toEuclideanLin.toContinuousLinearMap (Metric.closedBall 0 1) x) ∧
  (∀ᵐ y ∂(volume.restrict (Metric.closedBall 0 1)),
    ∃! x, x ∈ Metric.closedBall 0 1 ∧ u x = y)

/--
Does there exist a pair of real `2 × 2` matrices `A, B` with `det A > 0`, `det B > 0`, and
`rank(A - B) = 1`, together with a Lipschitz map `u : D → D` on the closed unit disk `D ⊆ ℝ²`
that maps `D` surjectively onto `D`, has singleton fibers a.e., has `∇u ∈ {A, B}` a.e. on `D`,
and genuinely switches between `A` and `B` (both `{∇u = A}` and `{∇u = B}` have positive measure)?
-/
theorem main :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ),
      0 < A.det ∧ 0 < B.det ∧ (A - B).rank = 1 ∧
      ∃ u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        IsValidDiskMap A B u ∧
        volume {x ∈ Metric.closedBall 0 1 |
          HasFDerivWithinAt u A.toEuclideanLin.toContinuousLinearMap
            (Metric.closedBall 0 1) x} ≠ 0 ∧
        volume {x ∈ Metric.closedBall 0 1 |
          HasFDerivWithinAt u B.toEuclideanLin.toContinuousLinearMap
            (Metric.closedBall 0 1) x} ≠ 0 := by
  sorry

end OMA.S_mo_372403
