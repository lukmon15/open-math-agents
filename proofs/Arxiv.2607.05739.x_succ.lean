import FormalConjectures.Arxiv.«2607.05739».TanArctanSum

/-! `A n ≠ 0` follows from `B n = n (2 - n) A n` in `ZMod 3`, by induction on both at once. -/

open Arxiv.«2607.05739»

theorem OMA.solution : type_of% @Arxiv.«2607.05739».x_succ := by
  intro n _
  have S n : A (n + 1) = A n - (n + 1) * B n ∧ B (n + 1) = B n + (n + 1) * A n := by
    simp [A, B, gaussProd, Finset.prod_Icc_succ_top]
    constructor <;> ring
  have I : (A n : ZMod 3) ≠ 0 ∧ (B n : ZMod 3) = n * (2 - n) * A n := by
    clear * - S
    induction n with
    | zero => simp [A, B, gaussProd]
    | succ n h =>
      simp only [S]
      push_cast
      generalize (A n : ZMod 3) = a, (B n : ZMod 3) = b, (n : ZMod 3) = c at *
      clear S
      decide +revert
  have h : (A n : ℚ) ≠ 0 := fun h => I.1 (by simp [Int.cast_eq_zero.1 h])
  simp [x, S]
  field_simp
