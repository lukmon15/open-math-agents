import OMAStatements.S_mo_202861
import Mathlib

/-
MathOverflow 202861 (Igor Pak, 14 April 2015), https://mathoverflow.net/questions/202861
3-colorings of the unit distance graph of R^3

Question. Let A = (α, 0, 0), B = (0, β, 0), C = (-α, 0, 0), D = (0, -β, 0) be a unit rhombus,
α² + β² = 1, with α transcendental. Is there a coloring of the points of R³ with three colors such
that no unit equilateral triangle is rainbow (has three different colors) and the colors of A, B, C, D
are 1, 1, 2, 3? (In the formal statement the colors are 0, 0, 1, 2.)

Answer: YES, for every transcendental α; more generally whenever the diagonal 2α is not an algebraic
integer (`SpaceColoring.exists_coloring_of_diagonal`).

The argument.

1. Use null coordinates: to the point (x, y, z) of R³ belongs the triple (p₁, p₂, p₃) =
   (x + iy, x - iy, z) of complex numbers. The squared norm of a vector u becomes
   q(u) = u₁u₂ + u₃², and twice the inner product of two vectors becomes
   B(u, w) = u₁w₂ + u₂w₁ + 2u₃w₃. If P, Q, R is a unit triangle, u = Q - P and w = R - P, then
   q(u) = q(w) = 1 and B(u, w) = 2 (u, w) = 1.

2. Put a = α + iβ, b = α - iβ, so ab = 1. As a is no algebraic integer, it is not in the integral
   closure of ℤ in ℂ, and the integral closure of ℤ is the intersection of the valuation rings of ℂ.
   So there is a valuation ring V of ℂ with a ∉ V. Let v be its valuation (written multiplicatively):
   v(x) ≤ 1 iff x ∈ V. Then v(a) > 1 > v(b).

3. The coloring. Let (p₁, p₂, p₃) be the null coordinates of P - D. The point P gets
   - the color 2, if v(p₁), v(p₂), v(p₃) ≤ 1 (P is in D + lattice);
   - the color 1, if it has not the color 2 and v(p₂) > v(p₁), v(p₃), that is, if the reduction of
     P - D modulo the maximal ideal is the null direction (0 : 1 : 0);
   - the color 0 otherwise.

4. There is no rainbow unit triangle. Let P, Q, R be a unit triangle with the colors 2, 1, 0, and let
   u = Q - P, w = R - P. As P - D is in the lattice and Q - D, R - D are not, u and w have the same
   maximal valuations and the same reductions as Q - D and R - D. So m = v(u₂) > 1 is larger than v(u₁)
   and v(u₃). Let M > 1 be the maximum of v(w₁), v(w₂), v(w₃).
   From B(u, w) = 1 we have u₂w₁ = 1 - u₁w₂ - 2u₃w₃, hence m v(w₁) < mM and v(w₁) < M.
   From q(w) = 1 we have w₃² = 1 - w₁w₂, hence v(w₃)² < M² and v(w₃) < M.
   So M = v(w₂) is larger than v(w₁), v(w₃), and R has the color 1, a contradiction.
   (The reason: the reduced quadric is a smooth conic, also in residue characteristic 2, and two
   orthogonal null vectors of a nondegenerate ternary form are proportional. In a unit triangle that
   has long edges at P, these edges have the same null direction.)

5. The four points. D - D = 0 has the color 2. A - D has the null coordinates (a, b, 0): color 0.
   B - D has (a - b, -(a - b), 0), and v(a - b) = v(a) > 1: color 0. C - D has (-b, -a, 0): color 1.

6. If α is transcendental, then a is transcendental and so no algebraic integer: otherwise
   b = 1/a and α = (a + b)/2 would be algebraic, too.

Remarks. A. Glazyrin and I. Pak, Domes over curves, Int. Math. Res. Not. 2022 (arXiv:2005.02555),
section 5, conjecture the existence of such a coloring for the rhombus with the diagonals 1/2 and
√15/2 (Conjecture 5.12; here α = 1/4, see `SpaceColoring.exists_coloring_quarter`). By the Sperner type
argument of their Proposition 5.11 a planar unit rhombus with such a coloring does not bound a surface of
unit triangles (`SpaceColoring.no_dome`, for chains modulo 2). So the planar unit rhombi
that can be domed have diagonals that are algebraic integers. That gives their Conjectures 5.7 (only
countably many planar unit rhombi can be domed) and 5.9 (the one with the diagonals 1/2, √15/2 cannot).

Credits. The question is by Igor Pak (2015). The use of valuations for colorings without rainbow
triangles goes back to P. Monsky, On dividing a square into triangles, Amer. Math. Monthly 77 (1970).
Existence of valuation rings: Chevalley; in Mathlib by A. Yang, Y. Dillies, J. López-Contreras,
D. Funck and J. Xu.
-/

namespace SpaceColoring

open Complex

section Valuation

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation ℂ Γ)

/-- The key lemma. Points of space are written in null coordinates (x + iy, x - iy, z), in which the
squared norm is the form `x₁ x₂ + x₃²`. Let `p` be in the standard lattice, let `q` be outside and
have the reduction `(0 : 1 : 0)`, let `r` be outside the lattice, and let `r - p` have squared norm
`1` and inner product `1/2` with `q - p`. Then `r` has the reduction `(0 : 1 : 0)` as well. -/
theorem key (p₁ p₂ p₃ q₁ q₂ q₃ r₁ r₂ r₃ : ℂ)
    (hp₁ : v p₁ ≤ 1) (hp₂ : v p₂ ≤ 1) (hp₃ : v p₃ ≤ 1)
    (hq : 1 < v q₂) (hq₁ : v q₁ < v q₂) (hq₃ : v q₃ < v q₂)
    (hr : 1 < v r₁ ∨ 1 < v r₂ ∨ 1 < v r₃)
    (hw : (r₁ - p₁) * (r₂ - p₂) + (r₃ - p₃) ^ 2 = 1)
    (huw : (q₁ - p₁) * (r₂ - p₂) + (q₂ - p₂) * (r₁ - p₁)
      + 2 * ((q₃ - p₃) * (r₃ - p₃)) = 1) :
    v r₁ < v r₂ ∧ v r₃ < v r₂ := by
  have h2 : v (2 : ℂ) ≤ 1 := by
    have : (2 : ℂ) = 1 + 1 := by norm_num
    rw [this]
    exact v.map_add_le (by simp) (by simp)
  -- the vector `u = q - p`
  have hu₂ : v (q₂ - p₂) = v q₂ := v.map_sub_eq_of_lt_left (hp₂.trans_lt hq)
  have hu₁ : v (q₁ - p₁) < v q₂ := v.map_sub_lt hq₁ (hp₁.trans_lt hq)
  have hu₃ : v (q₃ - p₃) < v q₂ := v.map_sub_lt hq₃ (hp₃.trans_lt hq)
  -- the vector `w = r - p`
  set w₁ := r₁ - p₁ with hw₁
  set w₂ := r₂ - p₂ with hw₂
  set w₃ := r₃ - p₃ with hw₃
  obtain ⟨M, hM⟩ : ∃ M, M = max (v w₁) (max (v w₂) (v w₃)) := ⟨_, rfl⟩
  have hM₁ : v w₁ ≤ M := hM ▸ le_max_left _ _
  have hM₂ : v w₂ ≤ M := hM ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hM₃ : v w₃ ≤ M := hM ▸ (le_max_right _ _).trans (le_max_right _ _)
  have hM1 : 1 < M := by
    rcases hr with h | h | h
    · have : v w₁ = v r₁ := v.map_sub_eq_of_lt_left (hp₁.trans_lt h)
      exact (this ▸ h).trans_le hM₁
    · have : v w₂ = v r₂ := v.map_sub_eq_of_lt_left (hp₂.trans_lt h)
      exact (this ▸ h).trans_le hM₂
    · have : v w₃ = v r₃ := v.map_sub_eq_of_lt_left (hp₃.trans_lt h)
      exact (this ▸ h).trans_le hM₃
  have hM0 : 0 < M := zero_lt_one.trans hM1
  have hm0 : 0 < v q₂ := zero_lt_one.trans hq
  -- first step: `v w₁ < M`
  have h1 : v w₁ < M := by
    have e : (q₂ - p₂) * w₁ = 1 - (q₁ - p₁) * w₂ - 2 * ((q₃ - p₃) * w₃) := by
      linear_combination huw
    have b : v ((q₂ - p₂) * w₁) < v q₂ * M := by
      rw [e]
      refine v.map_sub_lt (v.map_sub_lt ?_ ?_) ?_
      · rw [map_one]
        exact one_lt_mul'' hq hM1
      · rw [map_mul]
        exact (mul_le_mul_right hM₂ _).trans_lt (mul_lt_mul_of_pos_right hu₁ hM0)
      · rw [map_mul, map_mul]
        calc v 2 * (v (q₃ - p₃) * v w₃) ≤ 1 * (v (q₃ - p₃) * v w₃) := by gcongr
          _ = v (q₃ - p₃) * v w₃ := one_mul _
          _ ≤ v (q₃ - p₃) * M := by gcongr
          _ < v q₂ * M := mul_lt_mul_of_pos_right hu₃ hM0
    rw [map_mul, hu₂] at b
    exact lt_of_mul_lt_mul_left b hm0.le
  -- second step: `v w₃ < M`
  have h3 : v w₃ < M := by
    have e : w₃ * w₃ = 1 - w₁ * w₂ := by linear_combination hw
    have b : v (w₃ * w₃) < M * M := by
      rw [e]
      refine v.map_sub_lt ?_ ?_
      · rw [map_one]
        exact one_lt_mul'' hM1 hM1
      · rw [map_mul]
        calc v w₁ * v w₂ ≤ v w₁ * M := by gcongr
          _ < M * M := mul_lt_mul_of_pos_right h1 hM0
    rw [map_mul] at b
    by_contra hc
    exact absurd b (not_lt.mpr (mul_le_mul' (not_lt.mp hc) (not_lt.mp hc)))
  -- so the maximum is attained by `w₂`
  have h2' : v w₂ = M := by
    refine le_antisymm hM₂ ?_
    by_contra hc
    have : max (v w₁) (max (v w₂) (v w₃)) < M := max_lt h1 (max_lt (not_le.mp hc) h3)
    exact absurd this (by rw [← hM]; exact lt_irrefl _)
  have e₁ : r₁ = w₁ + p₁ := by rw [hw₁]; ring
  have e₂ : r₂ = w₂ + p₂ := by rw [hw₂]; ring
  have e₃ : r₃ = w₃ + p₃ := by rw [hw₃]; ring
  have f₂ : v r₂ = M := by
    rw [e₂, v.map_add_eq_of_lt_left (by rw [h2']; exact hp₂.trans_lt hM1), h2']
  rw [f₂]
  refine ⟨?_, ?_⟩
  · rw [e₁]; exact v.map_add_lt h1 (hp₁.trans_lt hM1)
  · rw [e₃]; exact v.map_add_lt h3 (hp₃.trans_lt hM1)

end Valuation

section Coloring

/-- First null coordinate of a point of space: `x + i y`. -/
noncomputable def z₁ (P : EuclideanSpace ℝ (Fin 3)) : ℂ := (P 0 : ℂ) + (P 1 : ℂ) * I

/-- Second null coordinate of a point of space: `x - i y`. -/
noncomputable def z₂ (P : EuclideanSpace ℝ (Fin 3)) : ℂ := (P 0 : ℂ) - (P 1 : ℂ) * I

/-- Third null coordinate of a point of space: `z`. -/
noncomputable def z₃ (P : EuclideanSpace ℝ (Fin 3)) : ℂ := (P 2 : ℂ)

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation ℂ Γ)

/-- All three null coordinates are integral. -/
def InLattice (P : EuclideanSpace ℝ (Fin 3)) : Prop :=
  v (z₁ P) ≤ 1 ∧ v (z₂ P) ≤ 1 ∧ v (z₃ P) ≤ 1

/-- The second null coordinate is strictly larger than the two others. -/
def Dominant (P : EuclideanSpace ℝ (Fin 3)) : Prop :=
  v (z₁ P) < v (z₂ P) ∧ v (z₃ P) < v (z₂ P)

open Classical in
/-- The coloring of space with centre `D`: the points of `D +` lattice get the color `2`, the other
points get the color `1` if the second null coordinate of `P - D` dominates, and `0` if not. -/
noncomputable def color (D P : EuclideanSpace ℝ (Fin 3)) : Fin 3 :=
  if InLattice v (P - D) then 2 else if Dominant v (P - D) then 1 else 0

theorem color_eq_two {D P : EuclideanSpace ℝ (Fin 3)} (h : color v D P = 2) :
    InLattice v (P - D) := by
  unfold color at h
  split_ifs at h with h₁ h₂
  · exact h₁
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem color_eq_one {D P : EuclideanSpace ℝ (Fin 3)} (h : color v D P = 1) :
    ¬ InLattice v (P - D) ∧ Dominant v (P - D) := by
  unfold color at h
  split_ifs at h with h₁ h₂
  · exact absurd h (by decide)
  · exact ⟨h₁, h₂⟩
  · exact absurd h (by decide)

theorem color_eq_zero {D P : EuclideanSpace ℝ (Fin 3)} (h : color v D P = 0) :
    ¬ InLattice v (P - D) ∧ ¬ Dominant v (P - D) := by
  unfold color at h
  split_ifs at h with h₁ h₂
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact ⟨h₁, h₂⟩

theorem sq_sum_of_dist {P Q : EuclideanSpace ℝ (Fin 3)} (h : dist P Q = 1) :
    (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 + (P 2 - Q 2) ^ 2 = 1 := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at h
  simpa only [Real.dist_eq, sq_abs] using h

/-- There is no unit triangle with the colors `2`, `1`, `0` at the vertices `P`, `Q`, `R`. -/
theorem no_rainbow {D P Q R : EuclideanSpace ℝ (Fin 3)} (hPQ : dist Q P = 1) (hPR : dist R P = 1)
    (hQR : dist Q R = 1) (hP : color v D P = 2) (hQ : color v D Q = 1) (hR : color v D R = 0) :
    False := by
  obtain ⟨p₁, p₂, p₃⟩ := color_eq_two v hP
  obtain ⟨q, q₁, q₃⟩ := color_eq_one v hQ
  obtain ⟨r, r'⟩ := color_eq_zero v hR
  have e₁ := sq_sum_of_dist hPQ
  have e₂ := sq_sum_of_dist hPR
  have e₃ := sq_sum_of_dist hQR
  have hq : 1 < v (z₂ (Q - D)) := by
    by_contra hc
    have hc := not_lt.mp hc
    exact q ⟨q₁.le.trans hc, hc, q₃.le.trans hc⟩
  have hr : 1 < v (z₁ (R - D)) ∨ 1 < v (z₂ (R - D)) ∨ 1 < v (z₃ (R - D)) := by
    by_contra hc
    push Not at hc
    exact r hc
  refine r' (key v _ _ _ _ _ _ _ _ _ p₁ p₂ p₃ hq q₁ q₃ hr ?_ ?_)
  · have : (((R 0 - P 0) ^ 2 + (R 1 - P 1) ^ 2 + (R 2 - P 2) ^ 2 : ℝ) : ℂ) = 1 := by
      rw [e₂]; simp
    push_cast at this
    simp only [z₁, z₂, z₃, PiLp.sub_apply, ofReal_sub]
    linear_combination this - ((R 1 : ℂ) - (P 1 : ℂ)) ^ 2 * I_sq
  · have h₁ : (((Q 0 - P 0) ^ 2 + (Q 1 - P 1) ^ 2 + (Q 2 - P 2) ^ 2 : ℝ) : ℂ) = 1 := by
      rw [e₁]; simp
    have h₂ : (((R 0 - P 0) ^ 2 + (R 1 - P 1) ^ 2 + (R 2 - P 2) ^ 2 : ℝ) : ℂ) = 1 := by
      rw [e₂]; simp
    have h₃ : (((Q 0 - R 0) ^ 2 + (Q 1 - R 1) ^ 2 + (Q 2 - R 2) ^ 2 : ℝ) : ℂ) = 1 := by
      rw [e₃]; simp
    push_cast at h₁ h₂ h₃
    simp only [z₁, z₂, z₃, PiLp.sub_apply, ofReal_sub]
    linear_combination h₁ + h₂ - h₃
      - 2 * ((Q 1 : ℂ) - (P 1 : ℂ)) * ((R 1 : ℂ) - (P 1 : ℂ)) * I_sq

/-- Every unit triangle has two vertices of the same color. -/
theorem color_triangle (D x y z : EuclideanSpace ℝ (Fin 3)) (hxy : dist x y = 1)
    (hyz : dist y z = 1) (hzx : dist z x = 1) :
    color v D x = color v D y ∨ color v D y = color v D z ∨ color v D z = color v D x := by
  by_contra hc
  push Not at hc
  obtain ⟨h₁, h₂, h₃⟩ := hc
  have hyx := dist_comm x y ▸ hxy
  have hzy := dist_comm y z ▸ hyz
  have hxz := dist_comm z x ▸ hzx
  have cases : ∀ a b c : Fin 3, a ≠ b → b ≠ c → c ≠ a →
      (a = 2 ∧ b = 1 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨
      (a = 0 ∧ b = 2 ∧ c = 1) ∨ (a = 1 ∧ b = 0 ∧ c = 2) ∨ (a = 0 ∧ b = 1 ∧ c = 2) := by
    intro a b c h₁ h₂ h₃
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  rcases cases _ _ _ h₁ h₂ h₃ with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ |
    ⟨a, b, c⟩
  · exact no_rainbow v hyx hzx hyz a b c
  · exact no_rainbow v hzx hyx hzy a c b
  · exact no_rainbow v hxy hzy hxz b a c
  · exact no_rainbow v hzy hxy hzx b c a
  · exact no_rainbow v hxz hyz hxy c a b
  · exact no_rainbow v hyz hxz hyx c b a

end Coloring

/-- For a nonintegral complex number there is a valuation ring of the complex numbers that does not
contain it. -/
theorem exists_valuationSubring {a : ℂ} (ha : ¬ IsIntegral ℤ a) :
    ∃ V : ValuationSubring ℂ, a ∉ V := by
  have h : a ∉ (integralClosure ℤ ℂ).toSubring := ha
  obtain ⟨V, -, hV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn h
  exact ⟨V, hV⟩

/-- **Main result.** Let `α² + β² = 1` and let `α + i β` (equivalently: the diagonal `2 α` of the unit
rhombus with the vertices `(± α, 0, 0)`, `(0, ± β, 0)`) be no algebraic integer. Then space has a
coloring with three colors and without rainbow unit triangles, in which the vertices of the rhombus
have the colors `0, 0, 1, 2`. -/
theorem exists_coloring (α β : ℝ) (h : α ^ 2 + β ^ 2 = 1)
    (hα : ¬ IsIntegral ℤ ((α : ℂ) + (β : ℂ) * I)) :
    ∃ c : EuclideanSpace ℝ (Fin 3) → Fin 3,
      c (WithLp.toLp 2 ![α, 0, 0]) = 0 ∧
      c (WithLp.toLp 2 ![0, β, 0]) = 0 ∧
      c (WithLp.toLp 2 ![-α, 0, 0]) = 1 ∧
      c (WithLp.toLp 2 ![0, -β, 0]) = 2 ∧
      ∀ x y z : EuclideanSpace ℝ (Fin 3), dist x y = 1 → dist y z = 1 → dist z x = 1 →
        c x = c y ∨ c y = c z ∨ c z = c x := by
  obtain ⟨V, hV⟩ := exists_valuationSubring hα
  set a : ℂ := (α : ℂ) + (β : ℂ) * I with ha
  set b : ℂ := (α : ℂ) - (β : ℂ) * I with hb
  have hab : a * b = 1 := by
    have : ((α ^ 2 + β ^ 2 : ℝ) : ℂ) = 1 := by rw [h]; simp
    push_cast at this
    rw [ha, hb]
    linear_combination this - (β : ℂ) ^ 2 * I_sq
  have va : 1 < V.valuation a := by
    rw [← not_le, V.valuation_le_one_iff]
    exact hV
  have vab : V.valuation a * V.valuation b = 1 := by rw [← map_mul, hab, map_one]
  have vb : V.valuation b < 1 := by
    by_contra hc
    have hc := not_lt.mp hc
    have : 1 < V.valuation a * V.valuation b := va.trans_le (le_mul_of_one_le_right' hc)
    rw [vab] at this
    exact lt_irrefl _ this
  have vba : V.valuation b < V.valuation a := vb.trans va
  set D : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, -β, 0] with hD
  refine ⟨color V.valuation D, ?_, ?_, ?_, ?_, color_triangle V.valuation D⟩
  · have e₁ : z₁ (WithLp.toLp 2 ![α, 0, 0] - D) = a := by simp [z₁, hD, ha]
    have e₂ : z₂ (WithLp.toLp 2 ![α, 0, 0] - D) = b := by simp [z₂, hD, hb]
    have n₁ : ¬ InLattice V.valuation (WithLp.toLp 2 ![α, 0, 0] - D) := by
      intro hh
      have := hh.1
      rw [e₁] at this
      exact absurd va (not_lt.mpr this)
    have n₂ : ¬ Dominant V.valuation (WithLp.toLp 2 ![α, 0, 0] - D) := by
      intro hh
      have := hh.1
      rw [e₁, e₂] at this
      exact absurd vba (not_lt.mpr this.le)
    rw [color, if_neg n₁, if_neg n₂]
  · have e₁ : z₁ (WithLp.toLp 2 ![0, β, 0] - D) = a - b := by simp [z₁, hD, ha, hb]; ring
    have e₂ : z₂ (WithLp.toLp 2 ![0, β, 0] - D) = -(a - b) := by simp [z₂, hD, ha, hb]; ring
    have n₁ : ¬ InLattice V.valuation (WithLp.toLp 2 ![0, β, 0] - D) := by
      intro hh
      have := hh.1
      rw [e₁, V.valuation.map_sub_eq_of_lt_left vba] at this
      exact absurd va (not_lt.mpr this)
    have n₂ : ¬ Dominant V.valuation (WithLp.toLp 2 ![0, β, 0] - D) := by
      intro hh
      have := hh.1
      rw [e₁, e₂, Valuation.map_neg] at this
      exact lt_irrefl _ this
    rw [color, if_neg n₁, if_neg n₂]
  · have e₁ : z₁ (WithLp.toLp 2 ![-α, 0, 0] - D) = -b := by simp [z₁, hD, hb]; ring
    have e₂ : z₂ (WithLp.toLp 2 ![-α, 0, 0] - D) = -a := by simp [z₂, hD, ha]; ring
    have e₃ : z₃ (WithLp.toLp 2 ![-α, 0, 0] - D) = 0 := by simp [z₃, hD]
    have n₁ : ¬ InLattice V.valuation (WithLp.toLp 2 ![-α, 0, 0] - D) := by
      intro hh
      have := hh.2.1
      rw [e₂, Valuation.map_neg] at this
      exact absurd va (not_lt.mpr this)
    have n₂ : Dominant V.valuation (WithLp.toLp 2 ![-α, 0, 0] - D) := by
      refine ⟨?_, ?_⟩
      · rw [e₁, e₂, Valuation.map_neg, Valuation.map_neg]
        exact vba
      · rw [e₃, e₂, Valuation.map_neg, map_zero]
        exact zero_lt_one.trans va
    rw [color, if_neg n₁, if_pos n₂]
  · have n₁ : InLattice V.valuation (D - D) := by
      refine ⟨?_, ?_, ?_⟩ <;> simp [z₁, z₂, z₃]
    rw [color, if_pos n₁]

/-- The same result in terms of the diagonal `2 α` of the rhombus: the coloring exists whenever the
diagonal is no algebraic integer. -/
theorem exists_coloring_of_diagonal (α β : ℝ) (h : α ^ 2 + β ^ 2 = 1)
    (hα : ¬ IsIntegral ℤ (2 * α)) :
    ∃ c : EuclideanSpace ℝ (Fin 3) → Fin 3,
      c (WithLp.toLp 2 ![α, 0, 0]) = 0 ∧
      c (WithLp.toLp 2 ![0, β, 0]) = 0 ∧
      c (WithLp.toLp 2 ![-α, 0, 0]) = 1 ∧
      c (WithLp.toLp 2 ![0, -β, 0]) = 2 ∧
      ∀ x y z : EuclideanSpace ℝ (Fin 3), dist x y = 1 → dist y z = 1 → dist z x = 1 →
        c x = c y ∨ c y = c z ∨ c z = c x := by
  refine exists_coloring α β h fun hi => hα ?_
  have h₁ : IsIntegral ℤ ((starRingEnd ℂ) ((α : ℂ) + (β : ℂ) * I)) :=
    hi.map (starRingEnd ℂ).toIntAlgHom
  have h₂ := hi.add h₁
  have h₃ : (α : ℂ) + (β : ℂ) * I + (starRingEnd ℂ) ((α : ℂ) + (β : ℂ) * I)
      = algebraMap ℝ ℂ (2 * α) := by
    simp only [map_add, map_mul, conj_ofReal, conj_I, coe_algebraMap, ofReal_mul, ofReal_ofNat]
    ring
  rw [h₃] at h₂
  exact (isIntegral_algebraMap_iff (algebraMap ℝ ℂ).injective).mp h₂

/-- The rational number `1/2` is no algebraic integer. -/
theorem not_isIntegral_half : ¬ IsIntegral ℤ (2 * (1 / 4) : ℝ) := by
  intro h
  have e : (2 * (1 / 4) : ℝ) = algebraMap ℚ ℝ (1 / 2) := by
    rw [eq_ratCast]
    push_cast
    norm_num
  rw [e] at h
  have h' : IsIntegral ℤ (1 / 2 : ℚ) :=
    (isIntegral_algebraMap_iff (algebraMap ℚ ℝ).injective).mp h
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp h'
  have h2 : (n : ℚ) = 1 / 2 := by simpa using hn
  have h3 : (2 * n : ℤ) = 1 := by
    have : (2 * n : ℚ) = 1 := by rw [h2]; norm_num
    exact_mod_cast this
  omega

/-- Conjecture 5.12 in A. Glazyrin and I. Pak, Domes over curves: the coloring exists for the planar
unit rhombus with the diagonals `1/2` and `√15/2`. -/
theorem exists_coloring_quarter :
    ∃ c : EuclideanSpace ℝ (Fin 3) → Fin 3,
      c (WithLp.toLp 2 ![1 / 4, 0, 0]) = 0 ∧
      c (WithLp.toLp 2 ![0, √15 / 4, 0]) = 0 ∧
      c (WithLp.toLp 2 ![-(1 / 4), 0, 0]) = 1 ∧
      c (WithLp.toLp 2 ![0, -(√15 / 4), 0]) = 2 ∧
      ∀ x y z : EuclideanSpace ℝ (Fin 3), dist x y = 1 → dist y z = 1 → dist z x = 1 →
        c x = c y ∨ c y = c z ∨ c z = c x := by
  refine exists_coloring_of_diagonal (1 / 4) (√15 / 4) ?_ not_isIntegral_half
  rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- A planar unit rhombus whose diagonal `2 α` is no algebraic integer is not the boundary modulo 2 of
a finite family of unit triangles; so it cannot be domed. -/
theorem no_dome (α β : ℝ) (h : α ^ 2 + β ^ 2 = 1) (hα : ¬ IsIntegral ℤ (2 * α))
    {ι : Type*} [Fintype ι] (x y z : ι → EuclideanSpace ℝ (Fin 3))
    (hxy : ∀ i, dist (x i) (y i) = 1) (hyz : ∀ i, dist (y i) (z i) = 1)
    (hzx : ∀ i, dist (z i) (x i) = 1)
    (hb : ∑ i, (Finsupp.single s(x i, y i) (1 : ZMod 2) + Finsupp.single s(y i, z i) 1
        + Finsupp.single s(z i, x i) 1)
      = Finsupp.single s(WithLp.toLp 2 ![α, 0, 0], WithLp.toLp 2 ![0, β, 0]) 1
        + Finsupp.single s(WithLp.toLp 2 ![0, β, 0], WithLp.toLp 2 ![-α, 0, 0]) 1
        + Finsupp.single s(WithLp.toLp 2 ![-α, 0, 0], WithLp.toLp 2 ![0, -β, 0]) 1
        + Finsupp.single s(WithLp.toLp 2 ![0, -β, 0], WithLp.toLp 2 ![α, 0, 0]) 1) :
    False := by
  obtain ⟨c, hA, hB, hC, hD, hc⟩ := exists_coloring_of_diagonal α β h hα
  -- the parity of the number of edges with the colors `1` and `2`
  let g : Sym2 (EuclideanSpace ℝ (Fin 3)) → ZMod 2 := fun e => if e.map c = s(1, 2) then 1 else 0
  have hφ := congrArg (Finsupp.linearCombination (ZMod 2) g) hb
  have key' : ∀ a b d : Fin 3, (a = b ∨ b = d ∨ d = a) →
      (if s(a, b) = s((1 : Fin 3), 2) then (1 : ZMod 2) else 0)
      + (if s(b, d) = s((1 : Fin 3), 2) then (1 : ZMod 2) else 0)
      + (if s(d, a) = s((1 : Fin 3), 2) then (1 : ZMod 2) else 0) = 0 := by
    decide
  have hL : ∀ i, g s(x i, y i) + g s(y i, z i) + g s(z i, x i) = 0 := fun i =>
    key' _ _ _ (hc _ _ _ (hxy i) (hyz i) (hzx i))
  simp only [map_sum, map_add, Finsupp.linearCombination_single, one_smul, hL,
    Finset.sum_const_zero] at hφ
  have hR : g s(WithLp.toLp 2 ![α, 0, 0], WithLp.toLp 2 ![0, β, 0])
      + g s(WithLp.toLp 2 ![0, β, 0], WithLp.toLp 2 ![-α, 0, 0])
      + g s(WithLp.toLp 2 ![-α, 0, 0], WithLp.toLp 2 ![0, -β, 0])
      + g s(WithLp.toLp 2 ![0, -β, 0], WithLp.toLp 2 ![α, 0, 0]) = 1 := by
    simp only [g, Sym2.map_mk, hA, hB, hC, hD]
    decide
  rw [hR] at hφ
  exact absurd hφ (by decide)

end SpaceColoring

theorem OMA.solution : type_of% @OMA.S_mo_202861.main := by
  intro α β _ _ h hα
  refine SpaceColoring.exists_coloring α β h fun hi => hα ?_
  have h₁ : IsAlgebraic ℚ ((α : ℂ) + (β : ℂ) * Complex.I) := (hi.tower_top (A := ℚ)).isAlgebraic
  have h₂ : ((α : ℂ) + (β : ℂ) * Complex.I) * ((α : ℂ) - (β : ℂ) * Complex.I) = 1 := by
    have : ((α ^ 2 + β ^ 2 : ℝ) : ℂ) = 1 := by rw [h]; simp
    push_cast at this
    linear_combination this - (β : ℂ) ^ 2 * Complex.I_sq
  have h₃ : (α : ℂ) - (β : ℂ) * Complex.I = ((α : ℂ) + (β : ℂ) * Complex.I)⁻¹ :=
    eq_inv_of_mul_eq_one_right h₂
  have h₄ : IsAlgebraic ℚ ((α : ℂ) - (β : ℂ) * Complex.I) := h₃ ▸ h₁.inv
  have h₅ : IsAlgebraic ℚ ((2 : ℚ)⁻¹ • (((α : ℂ) + (β : ℂ) * Complex.I)
      + ((α : ℂ) - (β : ℂ) * Complex.I))) := (h₁.add h₄).smul _
  have h₆ : (2 : ℚ)⁻¹ • (((α : ℂ) + (β : ℂ) * Complex.I) + ((α : ℂ) - (β : ℂ) * Complex.I))
      = algebraMap ℝ ℂ α := by
    rw [Algebra.smul_def]
    simp
    ring
  rw [h₆] at h₅
  exact (isAlgebraic_algebraMap_iff (algebraMap ℝ ℂ).injective).mp h₅
