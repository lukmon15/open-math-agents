import Mathlib

/-!
# Analogue of Carlson's theorem for poles in the upperhalf plane?

Source: https://mathoverflow.net/questions/396186
Credit: @Aryan-Poonacha

Do conditions 1-3 imply that $\mathrm{ord}_{z=n}f(z)=\mathrm{ord}_{z=1}f(z)$ and $\mathrm{res}_{z=n}f(z)=\mathrm{res}_{z=1}f(z)$ for negative integers $n$ as well?

Answer: no. Limits at real points are taken through the upper half-plane. For a pole of order k+1, I read the analogous definition of residue as the coefficient of degree −1 in the one-sided principal part, with an error of order little-o of 1/(z−x). I include zero among the natural numbers, consistent with the counterexample suggested in the thread. No other ask is omitted.
I read the question and displayed comments on 2026-11-29 UTC. There was no accepted answer. Uwe Müller (2021-06-26) proposed a counterexample series, and Milo Moses agreed the same day. The negative answer comes from that exchange; only the Lean formalization is this submission's own.
-/

namespace OMA.S_mo_396186

open Filter
open scoped Topology BigOperators

def upper : Set ℂ := {z | 0 < z.im}

def hasOrder (f : ℂ → ℂ) (x t : ℝ) : Prop :=
  ∃ b : ℂ, b ≠ 0 ∧ Tendsto (fun z : ℂ => f z / (z - (x : ℂ)) ^ (t : ℂ))
    (𝓝[upper] (x : ℂ)) (𝓝 b)

def poleData (f : ℂ → ℂ) (x : ℝ) (k : ℕ) (r : ℂ) : Prop :=
  ∃ b : ℕ → ℂ, b 0 ≠ 0 ∧ b k = r ∧
    Tendsto (fun z : ℂ => (z - (x : ℂ)) * f z -
      ∑ j ∈ Finset.range (k + 1), b j / (z - (x : ℂ)) ^ (k - j))
      (𝓝[upper] (x : ℂ)) (𝓝 0)

theorem main :
    ¬ (∀ f : ℂ → ℂ, DifferentiableOn ℂ f upper →
      (∀ x : ℝ, ∃ m : ℤ, hasOrder f x (m : ℝ) ∧
        ∀ t : ℝ, hasOrder f x t → t = (m : ℝ)) →
      (∃ C : ℝ, 0 < C ∧ Tendsto (fun z : ℂ => f z / z ^ (C : ℂ))
        (Filter.comap (fun z : ℂ => ‖z‖) atTop ⊓
          Filter.principal {z : ℂ | 1 ≤ z.im}) (𝓝 0)) →
      ∀ (k : ℕ) (r : ℂ), (∀ n : ℕ, poleData f (n : ℝ) k r) →
        ∀ n : ℤ, n < 0 → poleData f (n : ℝ) k r) := by
  sorry

end OMA.S_mo_396186
