import Mathlib

/-!
# Krenn-Engelhardt equation system for perfect-matching colourings

Source: https://mathoverflow.net/questions/341983
Credit: Sudharsan Rajendiran

The question considers complex unknowns ω(v, w, a, b), for vertices v, w in {1, ..., n} and colours
a, b in {0, ..., c-1}, with ω(w, v, b, a) = ω(v, w, a, b) and ω(v, v, a, b) = 0, subject to the
equations (one for each colouring x of the vertices)

  Σ_{σ ∈ S_n} Π_{j=1}^{n/2} ω(σ(2j-1), σ(2j), x(σ(2j-1)), x(σ(2j))) = Π_{i=1}^{n-1} δ(x_i, x_{i+1}).

Solutions are known for c = 2 (every even n) and for n = 4, c = 3. Question 1 asks whether there are
solutions for any other (n, c); the asker writes that it seems likely the answer is no (Ilya Bogdanov
proved this for positive real ω). We state that conjectured direction.

Formalisation conventions:
* n is even (the product runs over n/2 pairs, i.e. perfect matchings), written n = 2m, with vertices
  Fin (m * 2); the j-th pair (0-indexed) is the vertices 2j and 2j+1, obtained as
  finProdFinEquiv (j, 0) and finProdFinEquiv (j, 1).
* The right-hand side Π δ(x_i, x_{i+1}) equals 1 if all colours x_i agree and 0 otherwise.
* The trivial cases n = 2 (solvable for every c) and c ≤ 2 are excluded by the hypotheses
  2 ≤ m and 3 ≤ c; the known solvable case (m, c) = (2, 3) is excluded explicitly.
-/

namespace OMA.S_mo_341983

/-- The j-th vertex pair (j, b) with b ∈ {0, 1}, i.e. vertex 2j + b of Fin (m * 2). -/
def pairVertex (m : ℕ) (j : Fin m) (b : Fin 2) : Fin (m * 2) :=
  finProdFinEquiv (j, b)

/-- ω is an admissible weight system: symmetric under swapping (v, a) with (w, b), and zero on loops. -/
def Admissible (m c : ℕ) (ω : Fin (m * 2) → Fin (m * 2) → Fin c → Fin c → ℂ) : Prop :=
  (∀ v w a b, ω w v b a = ω v w a b) ∧ (∀ v a b, ω v v a b = 0)

/-- ω solves the equation system: for every colouring x, the permutation sum equals
1 if x is constant and 0 otherwise. -/
def Solves (m c : ℕ) (ω : Fin (m * 2) → Fin (m * 2) → Fin c → Fin c → ℂ) : Prop :=
  ∀ x : Fin (m * 2) → Fin c,
    (∑ σ : Equiv.Perm (Fin (m * 2)), ∏ j : Fin m,
        ω (σ (pairVertex m j 0)) (σ (pairVertex m j 1))
          (x (σ (pairVertex m j 0))) (x (σ (pairVertex m j 1)))) =
      if ∀ i k, x i = x k then 1 else 0

/-- Conjectured answer to Question 1: for n = 2m ≥ 4 vertices and c ≥ 3 colours, the system has no
solution except in the known case n = 4, c = 3. -/
theorem main :
    ∀ m c : ℕ, 2 ≤ m → 3 ≤ c → (m, c) ≠ (2, 3) →
      ¬ ∃ ω : Fin (m * 2) → Fin (m * 2) → Fin c → Fin c → ℂ, Admissible m c ω ∧ Solves m c ω := by
  sorry

end OMA.S_mo_341983
