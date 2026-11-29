import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A doubly stochastic map fixing a vector cannot mix its distinct levels. -/
namespace GraphIsoResearch.QuadraticSupport

open scoped BigOperators
variable {n : ℕ}

def energy (X : Fin n → Fin n → ℚ) (d : Fin n → ℚ) : ℚ :=
  ∑ i : Fin n, ∑ j : Fin n, X i j * (d i - d j)^2

theorem energy_zero (X : Fin n → Fin n → ℚ) (d : Fin n → ℚ)
    (hrow : ∀ i, ∑ j, X i j = 1)
    (hcol : ∀ j, ∑ i, X i j = 1)
    (hfix : ∀ i, ∑ j, X i j * d j = d i) : energy X d = 0 := by
  have h1 : (∑ i, ∑ j, X i j * (d i)^2) = ∑ i, (d i)^2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_mul, hrow i, one_mul]
  have h2 : (∑ i, ∑ j, X i j * (d j)^2) = ∑ j, (d j)^2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← Finset.sum_mul, hcol j, one_mul]
  have h3 : (∑ i, ∑ j, X i j * (2 * d i * d j)) = ∑ i, 2 * (d i)^2 := by
    apply Finset.sum_congr rfl
    intro i hi
    have : (∑ j, X i j * (2 * d i * d j)) = 2 * d i * (∑ j, X i j * d j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [this, hfix i]
    ring
  unfold energy
  have he : (∑ i, ∑ j, X i j * (d i - d j)^2) =
      (∑ i, ∑ j, X i j * (d i)^2) +
      (∑ i, ∑ j, X i j * (d j)^2) -
      (∑ i, ∑ j, X i j * (2 * d i * d j)) := by
    calc
      _ = ∑ i : Fin n, ∑ j : Fin n,
          (X i j * (d i)^2 + X i j * (d j)^2 - X i j * (2 * d i * d j)) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [he, h1, h2, h3]
  have : (∑ i : Fin n, 2 * d i ^ 2) = 2 * (∑ i : Fin n, d i ^ 2) := by
    rw [Finset.mul_sum]
  rw [this]
  ring

theorem support_preserves_value (X : Fin n → Fin n → ℚ) (d : Fin n → ℚ)
    (hnonneg : ∀ i j, 0 ≤ X i j)
    (hrow : ∀ i, ∑ j, X i j = 1)
    (hcol : ∀ j, ∑ i, X i j = 1)
    (hfix : ∀ i, ∑ j, X i j * d j = d i)
    (i j : Fin n) (hpos : 0 < X i j) : d i = d j := by
  have ht : ∀ a b, 0 ≤ X a b * (d a - d b)^2 := by
    intro a b
    exact mul_nonneg (hnonneg a b) (sq_nonneg _)
  have hr : ∀ a, 0 ≤ ∑ b, X a b * (d a - d b)^2 := by
    intro a
    exact Finset.sum_nonneg fun b _ => ht a b
  have hrowle := Finset.single_le_sum (f := fun a : Fin n => ∑ b, X a b * (d a - d b)^2)
    (fun a _ => hr a) (Finset.mem_univ i)
  have hle := Finset.single_le_sum (f := fun b : Fin n => X i b * (d i - d b)^2)
    (fun b _ => ht i b) (Finset.mem_univ j)
  have hz := energy_zero X d hrow hcol hfix
  unfold energy at hz
  have hle0 : X i j * (d i - d j)^2 ≤ 0 := by
    calc
      _ ≤ ∑ b, X i b * (d i - d b)^2 := hle
      _ ≤ ∑ a, ∑ b, X a b * (d a - d b)^2 := hrowle
      _ = 0 := hz
  have hzero : X i j * (d i - d j)^2 = 0 := le_antisymm hle0 (ht i j)
  have hsq : (d i - d j)^2 = 0 := (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hpos)
  rw [pow_two] at hsq
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsq).elim id id)

end GraphIsoResearch.QuadraticSupport
