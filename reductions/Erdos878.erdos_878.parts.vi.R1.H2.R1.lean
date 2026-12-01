import OMAReductions.R_Erdos878_erdos_878_parts_vi_R1
import Mathlib

/-! Iterated natural logarithms replace the iterated real logarithms at large inputs. -/

open Filter

namespace OMA.R_Erdos878_erdos_878_parts_vi_R1_H2_R1

/-- The nested dyadic logarithm is eventually bounded by a constant times the nested real logarithm. -/
def H1 : Prop :=
  ∀ᶠ k : ℕ in atTop,
    (Nat.log 2 (Nat.log 2 (Nat.log 2 k)) : ℝ) ≤
      4 * Real.log (Real.log (Real.log (k : ℝ)))

/-- A bound whose right-hand side is computed by integer arithmetic. -/
def H2 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
    Erdos878.H (2 ^ k) ≤ ((C * 2 ^ k * Nat.log 2 (Nat.log 2 (Nat.log 2 k)) : ℕ) : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos878_erdos_878_parts_vi_R1.H2 := by
  intro hl h
  obtain ⟨C, hC, hc⟩ := h
  refine ⟨4 * (C : ℝ), by positivity, ?_⟩
  filter_upwards [hl, hc] with k hk hh
  push_cast at hh
  refine hh.trans ?_
  calc
    (C : ℝ) * 2 ^ k * (Nat.log 2 (Nat.log 2 (Nat.log 2 k)) : ℝ) ≤
        (C : ℝ) * 2 ^ k * (4 * Real.log (Real.log (Real.log (k : ℝ)))) :=
      mul_le_mul_of_nonneg_left hk (by positivity)
    _ = _ := by ring

end OMA.R_Erdos878_erdos_878_parts_vi_R1_H2_R1
