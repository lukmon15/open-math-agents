import Mathlib

/-!
# An inverse problem related to gaussian integral

Source: https://mathoverflow.net/questions/231818
Credit: @xor2k

The post reads: 'Suppose we have a function rho(x,t) defined over [-1,1] x [0,1]. Define the
integral f_T(x) = int_{[0,1]} (rho(.,t) * K_{T-t})(x) dt for x in R and T > 1, where * is the
convolution, and K_a is the Gaussian kernel with variance a. The question is given f_T for some
T > 1, can we determine rho uniquely (noting that rho has a bounded support)?' The post then
explains the meaning: rho(x,t) is the rate of heat flow into the point x of an infinite rod at
time t, and f_T is the temperature at time T.

`main` is the positive answer as asked: for some `T > 1` the function `f_T` determines `rho`,
that is, two admissible `rho` with the same `f_T` are equal.

Reading choices.
* `K a z = exp (-z^2 / (2 a)) / sqrt (2 pi a)` is the density of the centred Gaussian with
  variance `a`; it is only used with `a = T - t > 0`.
* `rho` is a function `ℝ → ℝ → ℝ` (first argument the position, second the time) that vanishes
  outside `[-1,1] x [0,1]`; the convolution is the integral over the whole line,
  `(rho(.,t) * K_a)(x) = ∫ y, rho y t * K a (x - y)`, and the time integral is over `[0,1]`.
* The post does not name a function class. The class used here is the smallest natural one:
  `rho` is smooth (infinitely differentiable as a function of both variables) and vanishes
  outside the rectangle. Every integral in `f` is then an ordinary convergent integral, and a
  failure of uniqueness in this class is a failure in every larger class (continuous,
  integrable, ...). No sign condition is imposed, as the post imposes none.
* 'given f_T for some T > 1' is read as: there is a `T > 1` such that the single function `f_T`
  determines `rho`. This is the weakest form of the claim (it is implied by the version for
  every `T > 1`).

The dump of the page (April 2024) contains no answer; later answers were not available.
-/

namespace OMA.S_mo_231818

/-- The Gaussian kernel with variance `a`: the density of the normal law `N(0, a)`. -/
noncomputable def K (a z : ℝ) : ℝ :=
  Real.exp (-(z ^ 2) / (2 * a)) / Real.sqrt (2 * Real.pi * a)

/-- `f rho T x = ∫_0^1 (rho(., t) * K_{T - t})(x) dt`, the temperature at time `T` at the
point `x` of the rod. -/
noncomputable def f (rho : ℝ → ℝ → ℝ) (T x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∫ y, rho y t * K (T - t) (x - y)

/-- The functions `rho` considered: smooth and vanishing outside `[-1,1] x [0,1]`. -/
def Admissible (rho : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => rho p.1 p.2) ∧
    ∀ y t : ℝ, rho y t ≠ 0 → y ∈ Set.Icc (-1 : ℝ) 1 ∧ t ∈ Set.Icc (0 : ℝ) 1

/-- For some `T > 1`, the function `f_T` determines `rho` uniquely. -/
theorem main :
    ∃ T : ℝ, 1 < T ∧ ∀ rho₁ rho₂ : ℝ → ℝ → ℝ, Admissible rho₁ → Admissible rho₂ →
      (∀ x : ℝ, f rho₁ T x = f rho₂ T x) → rho₁ = rho₂ := by
  sorry

end OMA.S_mo_231818
