import Mathlib

/-!
# An unusual uniqueness property for entire functions

Source: https://mathoverflow.net/questions/480882
Credit: @Aryan-Poonacha

Question: If $f(z)=g(z),\;z\in \mathbb{C},$ does it follow that either $f(z)$ is a polynomial or that all $a_k=b_k$?
Answer: yes. Question 2 asks for consequences in the event of a negative answer.
Both products use the same complex coefficients, as Deepti confirmed in the comments.
The empty product is one. Polynomiality means agreeing everywhere with a complex polynomial.
On 2026-11-29 UTC the source had no answers. I read the question and all six comments,
which clarify the formula. The answer and argument are this submission's own.
-/

namespace OMA.S_mo_480882

open Filter
open scoped Topology BigOperators

noncomputable def expansion (c : ℕ → ℂ) (a : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, c k * ∏ j ∈ Finset.range k, (z + (a j : ℂ)) / (1 + (a j : ℂ))

theorem main : ∀ (q C : ℝ), q ∈ Set.Ioo 0 1 → ∀ (c : ℕ → ℂ),
    (∀ k : ℕ, ‖c k‖ ≤ C * q ^ ((k : ℝ) ^ 2 / 3)) →
    ∀ (a b : ℕ → ℝ), (∀ k, 0 ≤ a k) → (∀ k, 0 ≤ b k) →
    Monotone a → Monotone b →
    (∃ A : ℝ, Tendsto a atTop (𝓝 A)) →
    (∃ B : ℝ, Tendsto b atTop (𝓝 B)) → (∀ k, b k ≤ a k) →
    (∀ z : ℂ, expansion c a z = expansion c b z) →
    (∃ p : Polynomial ℂ, ∀ z : ℂ, expansion c a z = p.eval z) ∨
      (∀ k : ℕ, a k = b k) := by
  sorry

end OMA.S_mo_480882
