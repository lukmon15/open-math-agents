import Mathlib

/-!
# Multiple solutions for the intersection of eight quadrics

Source: https://mathoverflow.net/questions/364714
Credit: @harryxo

For three unit vectors in real three-space, let P_i be projection onto the plane
orthogonal to e_i. The question asks for data q_i for which the system
u ⋅ v = 0, ‖u‖ = 1, e_i ⋅ u ≠ 0, and
k (e_i × u) + (e_i ⋅ u) P_i v − (e_i ⋅ u) q_i = 0
has multiple solutions in (k, u, v).

`main` asserts that such data exist for every choice of the three unit vectors.
A disproof would exhibit unit vectors for which every choice of data has at most
one solution.

Formalization notes:
* Vectors have three real coordinates indexed by `Fin 3`. The unit norm condition
  is equivalently that the dot product of the vector with itself equals one.
* The projection acts by sending v to v − (e_i ⋅ v) e_i.
* Multiple solutions means two distinct ordered triples. The question specifies
  ordinary vectors u and no identification between u and −u.
-/

namespace OMA.S_mo_364714

open scoped Matrix

abbrev Vec := Fin 3 → ℝ

def IsSolution (e q : Fin 3 → Vec) (x : ℝ × Vec × Vec) : Prop :=
  let (k, u, v) := x
  dotProduct u v = 0 ∧ dotProduct u u = 1 ∧
    ∀ i, dotProduct (e i) u ≠ 0 ∧
      k • (e i ⨯₃ u) + dotProduct (e i) u • (v - dotProduct (e i) v • e i)
        - dotProduct (e i) u • q i = 0

theorem main : ∀ e : Fin 3 → Vec, (∀ i, dotProduct (e i) (e i) = 1) →
    ∃ (q : Fin 3 → Vec) (x y : ℝ × Vec × Vec),
      x ≠ y ∧ IsSolution e q x ∧ IsSolution e q y := by
  sorry

end OMA.S_mo_364714
