import Mathlib

/-!
# Nearest stochastically monotone kernels on a finite ordered state space

Source: https://mathoverflow.net/questions/164083
Credit: @strickvl

The source asks for examples and an explicit projection, leaving the conditions
and metric open. This version takes a finite chain and the maximum Kolmogorov
distance over starting states. A row is represented by its cumulative
distribution function. Stochastic monotonicity on a chain means these row CDFs
decrease in the starting state at each threshold (equivalently, use the common
uniform quantile coupling). The midpoint of the two order envelopes attains
the optimal radius, half the greatest upward violation across ordered rows.
-/

namespace OMA.S_mo_164083

abbrev Rows (n : ℕ) := Fin (n + 1) → Fin (n + 1) → ℝ

def IsKernel {n : ℕ} (F : Rows n) : Prop :=
  (∀ i t, 0 ≤ F i t ∧ F i t ≤ 1) ∧
  (∀ i, Monotone (F i)) ∧ (∀ i, F i (Fin.last n) = 1)

def StochMonotone {n : ℕ} (F : Rows n) : Prop :=
  ∀ t, Antitone (fun i => F i t)

def Within {n : ℕ} (F G : Rows n) (ε : ℝ) : Prop :=
  ∀ i t, |F i t - G i t| ≤ ε

noncomputable def upper {n : ℕ} (F : Rows n) (i t : Fin (n + 1)) : ℝ :=
  (Finset.Ici i).sup' ⟨i, Finset.mem_Ici.mpr le_rfl⟩ (fun j => F j t)

noncomputable def lower {n : ℕ} (F : Rows n) (i t : Fin (n + 1)) : ℝ :=
  (Finset.Iic i).inf' ⟨i, Finset.mem_Iic.mpr le_rfl⟩ (fun j => F j t)

noncomputable def project {n : ℕ} (F : Rows n) : Rows n :=
  fun i t => (upper F i t + lower F i t) / 2

theorem main : ∀ (n : ℕ) (F : Rows n), IsKernel F →
    IsKernel (project F) ∧ StochMonotone (project F) ∧
      ∀ ε : ℝ, 0 ≤ ε →
        ((∀ i j t, i ≤ j → F j t - F i t ≤ 2 * ε) ↔ Within F (project F) ε) ∧
        (∀ G : Rows n, IsKernel G → StochMonotone G → Within F G ε → Within F (project F) ε) := by
  sorry

end OMA.S_mo_164083
