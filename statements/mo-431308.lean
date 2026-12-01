import Mathlib

/-!
Explicit estimates on summability kernels

Source: https://mathoverflow.net/questions/431308

The question asks for a summability kernel whose tail integral still tends to zero when
the cutoff varies with the index and exceeds $1/n^c$ for some fixed $0<c<1$.
Here a summability kernel has integral one on $[0,1)$, uniformly bounded integrals
of its absolute value, and vanishing tails for each fixed cutoff in $(0,1/2]$.
A disproof would rule out such a kernel.

Formalization notes:
* The functions are complex valued and only their restriction to $[0,1)$ is used.
  Integrals are Lebesgue integrals, and integrability on this interval is explicit.
* The source tail window $\delta < |t| < 1/2$ is intersected with the domain.
* The bound and the range for the moving cutoff apply eventually as $n$ tends to infinity.
  The indexing starts at zero in Lean, which has no effect on these limits.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace OMA.S_mo_431308

noncomputable def tail (k : ℕ → ℝ → ℂ) (n : ℕ) (δ : ℝ) : ℝ :=
  ∫ t in Ico (0 : ℝ) 1 ∩ {t | δ < |t| ∧ |t| < 1 / 2}, ‖k n t‖

def IsSummabilityKernel (k : ℕ → ℝ → ℂ) : Prop :=
  (∀ n, IntegrableOn (k n) (Ico (0 : ℝ) 1)) ∧
  (∀ n, (∫ t in Ico (0 : ℝ) 1, k n t) = 1) ∧
  (∃ C : ℝ, ∀ n, (∫ t in Ico (0 : ℝ) 1, ‖k n t‖) ≤ C) ∧
  ∀ δ ∈ Ioc (0 : ℝ) (1 / 2), Tendsto (fun n => tail k n δ) atTop (𝓝 0)

theorem main : ∃ (k : ℕ → ℝ → ℂ) (c : ℝ),
    IsSummabilityKernel k ∧ c ∈ Ioo (0 : ℝ) 1 ∧
    ∀ δ : ℕ → ℝ, (∀ᶠ n : ℕ in atTop, 1 / (n : ℝ) ^ c < δ n ∧ δ n ≤ 1 / 2) →
      Tendsto (fun n => tail k n (δ n)) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_431308
