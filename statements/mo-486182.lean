import Mathlib

/-!
# Asymptotic behavior of softmax of Gaussian random vectors

Source: https://mathoverflow.net/questions/486182
Credit: @Aryan-Poonacha
I want to show that
$$EF_n \leq \frac{C_{\Sigma, \theta}}{n^2},$$
where $C_{\Sigma, \theta}$ is some explicit constant depending on $\Sigma, \theta$.
No. I read the question, Iosif Pinelis's answer of 2025-01-19, and the
displayed comments on 2026-11-29 UTC. There was no accepted answer.
Pinelis gave the standard normal counterexample by the strong law and
Fatou's lemma. Only the Lean formalization is this submission's own.
The weaker linear rate requested later in the comments is omitted.
The sample size n+1 ranges over positive integers. The squared norm is Euclidean.
-/

namespace OMA.S_mo_486182

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable def softmaxSq {d n : ℕ} (theta : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  let w (i : Fin (n + 1)) : ℝ :=
    Real.exp (∑ j : Fin d, ∑ k : Fin d, x 0 j * theta j k * x i k)
  ∑ j : Fin d, (w 0 * x 0 j / (∑ i : Fin (n + 1), w i)) ^ 2

theorem main :
    ¬ (∀ d : ℕ, 0 < d → ∀ cov theta : Matrix (Fin d) (Fin d) ℝ,
      cov.PosDef → ∃ C : ℝ,
          ∀ n : ℕ,
            (∫ x, softmaxSq (n := n) theta x
              ∂(Measure.pi (fun _ : Fin (n + 1) => multivariateGaussian 0 cov))) ≤
              C / ((n : ℝ) + 1) ^ 2) := by
  sorry

end OMA.S_mo_486182
