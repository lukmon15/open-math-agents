import Mathlib

/-!
# Extending simplicial complex to a manifold

Source: https://mathoverflow.net/questions/121899
Credit: @xor2k

The question (MathOverflow 121899) reads, in full:
  Let $Y$ be a simplicial complex contained in a simplex $S\subseteq \mathbb{R}^n$. Can I find a
  simplicial complex $X\supseteq Y$ s.t. $|X|=|S|$? Moreover, can I do it without introducing new
  vertices, apart from $Y^{(0)}$ and $S^{(0)}$?
  If this is too basic for this site, let me know please. Thanks.

What is stated: the second sub-question (the sentence that begins with Moreover), read as the
claim that it can always be done: for every n, every simplicial complex Y in R^n and every
simplex S of R^n that contains Y, there is a simplicial complex X that contains Y as a
subcomplex, has underlying space S, and has no vertices other than those of Y and of S.
The claim is false (the proof file is a disproof): the boundary of the twisted prism of
Schoenhardt (1928), 8 triangles on 6 vertices, placed inside a tetrahedron of R^3, cannot be
extended to a triangulation of the tetrahedron without new vertices.

What is not stated: the first sub-question (the same without the condition on the vertices). It
is a weaker, positive existence claim of a different nature (new vertices are allowed), the
refutation of the second sub-question says nothing about it, and it is not settled here. The
closing sentence of the post is not mathematics.

Reading choices:
* Simplicial complexes are geometric simplicial complexes of R^n in the sense of Mathlib,
  `Geometry.SimplicialComplex ℝ (Fin n → ℝ)`: a set of nonempty finite sets of points (the faces,
  given by their vertices), closed under nonempty subsets, each face affinely independent, and
  the convex hulls of two faces meet in the convex hull of their common vertices. R^n is the
  vector space `Fin n → ℝ`; only its vector space structure is used by these notions. The
  question is read geometrically (Y lies in S, and |X| = |S| is an equality of subsets of R^n),
  not up to homeomorphism.
* Mathlib does not ask a simplicial complex to be finite or locally finite, so `main` quantifies
  over infinite Y as well; the counterexample of the disproof is a finite complex (26 faces).
* A simplex S of R^n is given by its vertex set, an affinely independent `Finset` of points;
  |S| is its convex hull and S^(0) is the vertex set. The dimension of S is not prescribed (in the
  counterexample S is a tetrahedron in R^3, of full dimension).
* Y contained in S: the underlying space `Y.space` (the union of the convex hulls of the faces)
  is a subset of the convex hull of S.
* X ⊇ Y: every face of Y is a face of X (`Y.faces ⊆ X.faces`), that is, Y is a subcomplex of X.
* |X| = |S|: `X.space = convexHull ℝ S`.
* Without introducing new vertices, apart from Y^(0) and S^(0): every vertex of X is a vertex of
  Y or a vertex of S (`X.vertices ⊆ Y.vertices ∪ S`). The vertices of S are allowed but not
  required to be vertices of X (they are vertices of X automatically when |X| = |S|).

The page had no answers in the public data dump of April 2024; later answers and edits were not
seen.
-/

namespace OMA.S_mo_121899

/-- Second sub-question, as a claim: every simplicial complex `Y` of `R^n` whose underlying space
lies in a simplex with vertex set `S` extends to a simplicial complex `X` (every face of `Y` is a
face of `X`) whose underlying space is the simplex and whose vertices are vertices of `Y` or
of `S`. -/
theorem main :
    ∀ (n : ℕ) (Y : Geometry.SimplicialComplex ℝ (Fin n → ℝ)) (S : Finset (Fin n → ℝ)),
      AffineIndependent ℝ ((↑) : S → Fin n → ℝ) →
      Y.space ⊆ convexHull ℝ (S : Set (Fin n → ℝ)) →
      ∃ X : Geometry.SimplicialComplex ℝ (Fin n → ℝ),
        Y.faces ⊆ X.faces ∧
        X.space = convexHull ℝ (S : Set (Fin n → ℝ)) ∧
        X.vertices ⊆ Y.vertices ∪ (S : Set (Fin n → ℝ)) := by
  sorry

end OMA.S_mo_121899
