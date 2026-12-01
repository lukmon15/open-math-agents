import Mathlib

/-!
For random variables on a finite common state space, define the proposed
positive dependence condition by the closed convex hull of product laws
with equal marginals. Every such law has nonnegative expectation of
h(X)h(Y) for every real test function h. The converse fails for a symmetric
probability law on five states. A linear inequality detecting the failure
comes from the cycle on the five states.

Source: https://mathoverflow.net/questions/121922
-/

namespace OMA.S_mo_121922

abbrev Joint (n : ℕ) := Fin n × Fin n → ℝ

def productLaw {n : ℕ} (p : Fin n → ℝ) : Joint n :=
  fun ij => p ij.1 * p ij.2

def mixtures (n : ℕ) : Set (Joint n) :=
  closure (convexHull ℝ (productLaw '' stdSimplex ℝ (Fin n)))

def symmetricProbability {n : ℕ} (P : Joint n) : Prop :=
  (∀ i j, 0 ≤ P (i, j)) ∧ (∀ i j, P (i, j) = P (j, i)) ∧
  ∑ i : Fin n, ∑ j : Fin n, P (i, j) = 1

def expectation {n : ℕ} (P : Joint n) (h : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (h i * h j) * P (i, j)

def cycleGap (P : Joint 5) : ℝ :=
  (∑ i : Fin 5, ∑ j : Fin 5, P (i, j)) -
    4 * (P (0, 1) + P (1, 2) + P (2, 3) + P (3, 4) + P (4, 0))

theorem main :
    (∀ (n : ℕ) (P : Joint n), P ∈ mixtures n →
      ∀ h : Fin n → ℝ, 0 ≤ expectation P h) ∧
    (∀ P ∈ mixtures 5, 0 ≤ cycleGap P) ∧
    (∃ P : Joint 5, symmetricProbability P ∧
      (∀ h : Fin 5 → ℝ, 0 ≤ expectation P h) ∧ cycleGap P < 0 ∧ P ∉ mixtures 5) :=
  by sorry

end OMA.S_mo_121922
