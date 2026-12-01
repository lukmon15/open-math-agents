import Mathlib

/-!
# A discrete comparison principle for weighted graph evolution inequalities

Source: https://arxiv.org/abs/2402.15311, Lemma 3.2 (Francisco Cirelli, Pablo Groisman,
Ruojun Huang and Hernán Vivas, "Scaling Limit of the Kuramoto Model on Random Geometric Graphs")

Let V be a finite set of points, each point i having a set N(i) of neighbours, and let
a(t, i, j) be nonnegative weights. Let u and v be real functions of time t ≥ 0 and of the
points, differentiable in time, such that for every point i and every t ≥ 0

  du_i/dt − ∑_{j ∈ N(i)} a(t, i, j) (u_j − u_i) > dv_i/dt − ∑_{j ∈ N(i)} a(t, i, j) (v_j − v_i),

and u(0, i) ≥ v(0, i) for every i. Then u(t, i) ≥ v(t, i) for every t ≥ 0 and every i.

Modelling notes. In the paper V is a point cloud in the torus, extended periodically to
Euclidean space, and u, v are periodic functions on the extended cloud; a periodic function on
the extended cloud is the same thing as a function on V, and N(i) is a set of indices of V, so
the lemma is stated here on the finite set V with arbitrary neighbour sets `N i`. The time
derivatives are the functions `du` and `dv`; at time 0 the derivative is the one-sided one
(derivative within `[0, ∞)`). The paper also assumes that the weights are strictly positive
on neighbours; only nonnegativity on neighbours (at times t ≥ 0) is assumed here, which is
weaker. This is a result proved in the paper, not an open question.
-/

namespace OMA.S_arxiv_2402_15311

theorem main : ∀ (V : Type*) [Finite V] (N : V → Finset V) (a : ℝ → V → V → ℝ)
    (u v du dv : ℝ → V → ℝ)
    (ha : ∀ t : ℝ, 0 ≤ t → ∀ i : V, ∀ j ∈ N i, 0 ≤ a t i j)
    (hu : ∀ t : ℝ, 0 ≤ t → ∀ i : V,
      HasDerivWithinAt (fun s : ℝ => u s i) (du t i) (Set.Ici 0) t)
    (hv : ∀ t : ℝ, 0 ≤ t → ∀ i : V,
      HasDerivWithinAt (fun s : ℝ => v s i) (dv t i) (Set.Ici 0) t)
    (hineq : ∀ t : ℝ, 0 ≤ t → ∀ i : V,
      dv t i - ∑ j ∈ N i, a t i j * (v t j - v t i) <
        du t i - ∑ j ∈ N i, a t i j * (u t j - u t i))
    (h0 : ∀ i : V, v 0 i ≤ u 0 i),
    ∀ t : ℝ, 0 ≤ t → ∀ i : V, v t i ≤ u t i := by
  sorry

end OMA.S_arxiv_2402_15311
