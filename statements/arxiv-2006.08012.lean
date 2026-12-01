import Mathlib

/-!
# Vertices of the multimarginal transportation polytope are sparse

Source: https://arxiv.org/abs/2006.08012, Lemma 2.2 (Jason M. Altschuler and Enric Boix-Adsera,
"Wasserstein barycenters can be computed in polynomial time in fixed dimension")

For vectors mu_1, ..., mu_k in R^n, the transportation polytope M(mu_1, ..., mu_k) is the set of
entrywise nonnegative tensors P indexed by [n]^k whose i-th marginal is mu_i for every i, where the
l-th entry of the i-th marginal of P is the sum of the entries P_j over all index tuples j with
j_i = l. Lemma 2.2 of the paper: every vertex of M(mu_1, ..., mu_k) has at most nk - k + 1
non-zero entries.

Modelling notes. Index tuples are functions `Fin k → Fin n`, a tensor is a real-valued function
on index tuples, and a vertex is an extreme point of the polytope (`Set.extremePoints`): a point
of the set that lies in no open segment between two other points of the set. The paper applies
the lemma to probability vectors mu_i; no such assumption is needed, so the mu_i are arbitrary
real vectors (if the polytope is empty the claim is vacuous). The bound is written with natural
number subtraction; for n = 0 it reads 1. This is a lemma proved in the paper, not an open
question.
-/

namespace OMA.S_arxiv_2006_08012

/-- The `l`-th entry of the `i`-th marginal of the tensor `P`: the sum of `P j` over all index
tuples `j` whose `i`-th coordinate is `l`. -/
noncomputable def marginal {n k : ℕ} (P : (Fin k → Fin n) → ℝ) (i : Fin k) (l : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin k → Fin n => j i = l), P j

/-- The transportation polytope `M(μ 0, ..., μ (k-1))`: the entrywise nonnegative tensors whose
`i`-th marginal is `μ i` for every `i`. -/
def transportPolytope {n k : ℕ} (μ : Fin k → Fin n → ℝ) : Set ((Fin k → Fin n) → ℝ) :=
  {P | (∀ j, 0 ≤ P j) ∧ ∀ i l, marginal P i l = μ i l}

theorem main : ∀ (n k : ℕ) (μ : Fin k → Fin n → ℝ) (P : (Fin k → Fin n) → ℝ),
    P ∈ (transportPolytope μ).extremePoints ℝ →
      (Finset.univ.filter (fun j : Fin k → Fin n => P j ≠ 0)).card ≤ n * k - k + 1 := by
  sorry

end OMA.S_arxiv_2006_08012
