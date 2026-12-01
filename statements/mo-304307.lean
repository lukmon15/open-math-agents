import Mathlib

/-!
# MathOverflow 304307: Miquel circles on sphere

Source: https://mathoverflow.net/questions/304307
Credit: @YevhenDiachenko0

On a sphere, a line through two points is the great circle through them and `(P,Q,R)` is the
circle through three points. For a spherical triangle `ABC` and points `D`, `E`, `F` on the lines
`BC`, `CA`, `AB`, let `X` be the second common point of the circles `(B,F,D)`, `(C,D,E)`, and
similarly `Y` of `(C,D,E)`, `(A,E,F)` and `Z` of `(A,E,F)`, `(B,F,D)`. Question 2 claims that the
lines `DX`, `EY`, `FZ` are concurrent, and Question 3 asks whether this also holds on the `n`-sphere
in `(n+1)`-dimensional Euclidean space. `main` states the concurrency for every `n` (Question 2 is
`n = 2`). Questions 1 (why the second intersection exists) and 4 (an open-ended request for the
planar problem obtained by projection) are not formalized; the existence of `X`, `Y`, `Z` is a
hypothesis, as in the post.
Conventions: the sphere is the unit sphere centred at the origin of `EuclideanSpace ℝ (Fin (n+1))`;
a triangle is three linearly independent unit vectors; a point is on the line `BC` if it is a unit
vector in `span {B, C}`; the circle `(P,Q,R)` through three distinct points of the sphere is the
set of unit vectors in `affineSpan ℝ {P, Q, R}`; each of the three triples consists of distinct
points; `X ≠ D` and `X ≠ -D` (so that the great circle `DX` is determined), likewise for `Y`, `Z`;
concurrency means that some point `P` of the sphere lies on all three great circles.
-/

namespace OMA.S_mo_304307

theorem main : ∀ (n : ℕ) (A B C D E F X Y Z : EuclideanSpace ℝ (Fin (n + 1))),
    ‖A‖ = 1 → ‖B‖ = 1 → ‖C‖ = 1 → LinearIndependent ℝ ![A, B, C] →
    ‖D‖ = 1 → ‖E‖ = 1 → ‖F‖ = 1 →
    D ∈ Submodule.span ℝ {B, C} → E ∈ Submodule.span ℝ {C, A} → F ∈ Submodule.span ℝ {A, B} →
    A ≠ E → E ≠ F → F ≠ A → B ≠ F → F ≠ D → D ≠ B → C ≠ D → D ≠ E → E ≠ C →
    ‖X‖ = 1 → ‖Y‖ = 1 → ‖Z‖ = 1 →
    X ∈ affineSpan ℝ {B, F, D} → X ∈ affineSpan ℝ {C, D, E} → X ≠ D → X ≠ -D →
    Y ∈ affineSpan ℝ {C, D, E} → Y ∈ affineSpan ℝ {A, E, F} → Y ≠ E → Y ≠ -E →
    Z ∈ affineSpan ℝ {A, E, F} → Z ∈ affineSpan ℝ {B, F, D} → Z ≠ F → Z ≠ -F →
    ∃ P : EuclideanSpace ℝ (Fin (n + 1)), ‖P‖ = 1 ∧ P ∈ Submodule.span ℝ {D, X} ∧
      P ∈ Submodule.span ℝ {E, Y} ∧ P ∈ Submodule.span ℝ {F, Z} := by
  sorry

end OMA.S_mo_304307
