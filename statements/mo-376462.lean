import Mathlib

/-!
# Minimum number of distinct triangles for tesselating the sphere

Source: https://mathoverflow.net/questions/376462
-- Credit: @max-otc

The question asks (in its "Rephrasing"): is there an integer `k` such that for all `ε > 0`
there is a polyhedron with triangular faces which approximates the unit sphere within `ε`
and has at most `k` distinct faces?

Reading / conventions:
* The ambient space is `EuclideanSpace ℝ (Fin 3)`.
* A polyhedron is a convex polytope `P = convexHull S` with `S` finite and nonempty interior.
* Its faces are the 2-dimensional exposed faces (facets); "triangular faces" means each facet
  is the convex hull of three affinely independent points.
* "Approximates the unit sphere within `ε`" means the Hausdorff distance between the boundary
  `frontier P` and the unit sphere is at most `ε`.
* "Distinct" faces are counted up to congruence (isometry of the ambient space): there is a
  finite set `T` of at most `k` sets such that every facet is congruent to a member of `T`.
-/

namespace OMA.S_mo_376462

/-- Three-dimensional Euclidean space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- `F` is a triangular set: the convex hull of three affinely independent points. -/
def IsTriangleSet (F : Set E3) : Prop :=
  ∃ a b c : E3, AffineIndependent ℝ ![a, b, c] ∧ F = convexHull ℝ {a, b, c}

/-- `F` is a facet of `P`: an exposed face whose affine span is 2-dimensional. -/
def IsFacet (P F : Set E3) : Prop :=
  IsExposed ℝ P F ∧ Module.finrank ℝ (affineSpan ℝ F).direction = 2

theorem main :
    ∃ k : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ S : Finset E3,
        (interior (convexHull ℝ (S : Set E3))).Nonempty ∧
        (∀ F : Set E3, IsFacet (convexHull ℝ (S : Set E3)) F → IsTriangleSet F) ∧
        Metric.hausdorffDist (frontier (convexHull ℝ (S : Set E3)))
          (Metric.sphere (0 : E3) 1) ≤ ε ∧
        ∃ T : Finset (Set E3), T.card ≤ k ∧
          ∀ F : Set E3, IsFacet (convexHull ℝ (S : Set E3)) F →
            ∃ G ∈ T, ∃ f : E3 ≃ᵢ E3, f '' F = G := by
  sorry

end OMA.S_mo_376462
