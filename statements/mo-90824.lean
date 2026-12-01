import Mathlib

/-!
# Minmax problem for polygons

Source: https://mathoverflow.net/questions/90824
Credit: @zarnab222-dev

The source defines Phi(n) as the infimum over convex n-gons P of the maximum over triangles T with
vertices among those of P of area(T) / area(P), and asserts: It is not hard to prove that
Phi(3) = 1, Phi(4) = 1/2. This states the value Phi(4) = 1/2 (the case n = 4 only).
A convex quadrilateral is given by its vertices p 0, p 1, p 2, p 3 in counterclockwise order with
every consecutive triple turning strictly left (positive cross product); listing the vertices
clockwise gives the same areas, so this loses nothing. Its area is the shoelace formula, a
triangle area is half the absolute cross product, and the four triangles are the 3-subsets of
the vertices.
-/

namespace OMA.S_mo_90824

/-- Twice the signed area of the triangle a b c. -/
def cross (a b c : ℝ × ℝ) : ℝ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- Vertices in counterclockwise order of a strictly convex quadrilateral. -/
def IsConvexQuad (p : Fin 4 → ℝ × ℝ) : Prop :=
  0 < cross (p 0) (p 1) (p 2) ∧ 0 < cross (p 1) (p 2) (p 3) ∧
    0 < cross (p 2) (p 3) (p 0) ∧ 0 < cross (p 3) (p 0) (p 1)

/-- The shoelace area of the quadrilateral p 0 p 1 p 2 p 3. -/
noncomputable def area4 (p : Fin 4 → ℝ × ℝ) : ℝ :=
  ((p 0).1 * (p 1).2 - (p 1).1 * (p 0).2 + ((p 1).1 * (p 2).2 - (p 2).1 * (p 1).2) +
    ((p 2).1 * (p 3).2 - (p 3).1 * (p 2).2) + ((p 3).1 * (p 0).2 - (p 0).1 * (p 3).2)) / 2

/-- The area of the triangle a b c. -/
noncomputable def triArea (a b c : ℝ × ℝ) : ℝ := |cross a b c| / 2

/-- The largest area of a triangle whose vertices are vertices of p. -/
noncomputable def maxTri (p : Fin 4 → ℝ × ℝ) : ℝ :=
  max (max (triArea (p 0) (p 1) (p 2)) (triArea (p 0) (p 1) (p 3)))
    (max (triArea (p 0) (p 2) (p 3)) (triArea (p 1) (p 2) (p 3)))

/-- Phi(4): the infimum of maxTri / area over convex quadrilaterals. -/
noncomputable def Phi4 : ℝ :=
  sInf {r : ℝ | ∃ p : Fin 4 → ℝ × ℝ, IsConvexQuad p ∧ r = maxTri p / area4 p}

theorem main : Phi4 = 1 / 2 := by
  sorry

end OMA.S_mo_90824
