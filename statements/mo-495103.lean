import Mathlib

/-!
# A question about p-limited sets

Source: https://mathoverflow.net/questions/495103 (Ioana Ghenciu, 24 May 2025)
Credit: @sobrien032

Question. “I am wondering if p-limited sets have a similar property as the limited sets:

Let $H$ be a bounded subset of $X$. If for each $\epsilon > 0$ there is a p-limited subset $H_\epsilon$ of $X$ so that $H\subseteq H_\epsilon + \epsilon B_{X}$, then $H$ is a p-limited set.”

`main` states the affirmative approximation claim for p-limited sets.

Conventions:
* `X` is a real or complex Banach space, with the scalar field represented by `RCLike`.
  The scalar field is in Lean’s base universe, which contains both ℝ and ℂ.
  The universe of `X` is arbitrary. `StrongDual 𝕜 X` is the continuous dual of `X`.
* The exponent `p : ℝ≥0∞` ranges over `1 ≤ p` and `p < ∞`, and `Memℓp` is Mathlib's
  sequence membership predicate. Sequences are indexed by the naturals, starting at zero.
* `WeakStarPSummable` tests each evaluation on a vector of `X`, as in the question's
  weak-star definition. The source identifies this with its parenthetical weak reading.
  `IsPLimited` asks for one real ℓp envelope for each such sequence, bounding its scalar
  absolute values (moduli over complex scalars) at every point and index.
* `Bornology.IsBounded` is norm boundedness. The sum of sets is the Minkowski sum.
  We take `B_X` to be the closed unit ball, so its dilation by `ε > 0` is
  `Metric.closedBall 0 ε`. Quantifying over every positive radius also gives the
  open-ball convention by using a smaller positive radius first.
* The definition and approximation theorem for ordinary limited sets provide background
  for the analogy. The question asks only for the p-limited approximation property.
-/

namespace OMA.S_mo_495103

open scoped ENNReal Pointwise

/-- Weak-star p-summability of a sequence of continuous linear functionals. -/
def WeakStarPSummable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (p : ℝ≥0∞) (f : ℕ → StrongDual 𝕜 X) : Prop :=
  ∀ x : X, Memℓp (fun n ↦ f n x) p

/-- Each weak-star p-summable sequence admits one ℓp envelope on the whole set. -/
def IsPLimited {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (p : ℝ≥0∞) (A : Set X) : Prop :=
  ∀ f : ℕ → StrongDual 𝕜 X, WeakStarPSummable p f →
    ∃ α : ℕ → ℝ, Memℓp α p ∧ ∀ x ∈ A, ∀ n, ‖f n x‖ ≤ α n

/-- Approximation of a bounded set by p-limited sets at every positive radius. -/
theorem main : ∀ (𝕜 : Type) [RCLike 𝕜] (X : Type*) [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] (p : ℝ≥0∞), 1 ≤ p → p < ∞ →
    ∀ H : Set X, Bornology.IsBounded H →
      (∀ ε : ℝ, 0 < ε → ∃ Hε : Set X, IsPLimited (𝕜 := 𝕜) p Hε ∧
        H ⊆ Hε + Metric.closedBall (0 : X) ε) →
      IsPLimited (𝕜 := 𝕜) p H := by
  sorry

end OMA.S_mo_495103
