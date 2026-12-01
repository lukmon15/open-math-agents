import OMAStatements.S_oeis_a034097
import Mathlib.Tactic.Ring

private theorem sqrtBound (k c j : ℕ) :
    10 * k + c ≤ (100 * j).sqrt ↔ 100 * k^2 + 20 * k * c + c^2 ≤ 100 * j := by
  rw [Nat.le_sqrt', show (10 * k + c)^2 = 100 * k^2 + 20 * k * c + c^2 by ring]

theorem OMA.solution : type_of% @OMA.S_oeis_a034097.main := by
  intro n h
  let k := n.sqrt
  let lo := k^2 + k / 5 + 1
  let hi := k^2 + 2 * k / 5
  have leRoot := sqrtBound k
  have rootLt (c j : ℕ) : (100 * j).sqrt < 10 * k + c ↔
      100 * j < 100 * k^2 + 20 * k * c + c^2 := by
    rw [← Nat.not_le, leRoot, Nat.not_le]
  have hk : k^2 ≤ n := Nat.sqrt_le' n
  have hk' : n < (k + 1)^2 := Nat.lt_succ_sqrt' n
  rw [show (k + 1)^2 = k^2 + 2 * k + 1 by ring] at hk'
  have hn₀ := (leRoot 0 n).2 (by omega)
  have hn₁ := (rootLt 10 n).2 (by omega)
  have hn : (100 * n).sqrt = 10 * k + 1 := by omega
  have hlo := (leRoot 1 n).1 (by omega)
  have hhi := (rootLt 2 n).1 (by omega)
  refine ⟨lo, hi, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · intro j h₀ h₁
    have := (leRoot 1 j).2 (by omega)
    have := (rootLt 2 j).2 (by omega)
    omega
  · have := (leRoot 0 (lo - 1)).2 (by omega)
    have := (rootLt 1 (lo - 1)).2 (by omega)
    omega
  · have := (leRoot 2 (hi + 1)).2 (by omega)
    have := (rootLt 11 (hi + 1)).2 (by omega)
    omega
  · have hr : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
    rcases hr with hr | hr | hr | hr | hr <;> omega
