import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-! A pointwise rounding criterion for quadratic binary graph mismatch. -/
namespace GraphIsoResearch.QuadraticResidual

variable {n : ℕ}
abbrev MatrixQ (n : ℕ) := Fin n → Fin n → ℚ
abbrev BinaryMatrix (n : ℕ) := Fin n → Fin n → Bool

def residual (A B : BinaryMatrix n) (Q : MatrixQ n) (i j : Fin n) : ℚ :=
  ∑ k : Fin n, ∑ l : Fin n, Q i k * Q j l * (if A i j = B k l then 0 else 1)

/-- If a coupling assigns at least `t` mass to each chosen pair, every chosen
    adjacency disagreement contributes at least `t²` to that entry's residual. -/
theorem residual_lower_of_mismatch (A B : BinaryMatrix n) (Q : MatrixQ n)
    (p : Fin n → Fin n) (t : ℚ) (ht : 0 ≤ t)
    (hnonneg : ∀ i k, 0 ≤ Q i k)
    (hfloor : ∀ i, t ≤ Q i (p i)) (i j : Fin n)
    (hmis : A i j ≠ B (p i) (p j)) :
    t * t ≤ residual A B Q i j := by
  have hterms : ∀ k l, 0 ≤ Q i k * Q j l * (if A i j = B k l then 0 else 1) := by
    intro k l
    exact mul_nonneg (mul_nonneg (hnonneg i k) (hnonneg j l)) (by split_ifs <;> norm_num)
  have hrow : ∀ k, 0 ≤ ∑ l : Fin n, Q i k * Q j l * (if A i j = B k l then 0 else 1) := by
    intro k
    exact Finset.sum_nonneg fun l _ => hterms k l
  have ha := Finset.single_le_sum (f := fun k : Fin n => ∑ l : Fin n,
    Q i k * Q j l * (if A i j = B k l then 0 else 1))
    (fun k _ => hrow k) (Finset.mem_univ (p i))
  have hb := Finset.single_le_sum (f := fun l : Fin n =>
    Q i (p i) * Q j l * (if A i j = B (p i) l then 0 else 1))
    (fun l _ => hterms (p i) l) (Finset.mem_univ (p j))
  have hp : t*t ≤ Q i (p i) * Q j (p j) := by
    have h₁ := hfloor i
    have h₂ := hfloor j
    have hn₁ := hnonneg i (p i)
    nlinarith
  simp only [hmis, if_false, mul_one] at hb
  exact hp.trans (hb.trans ha)

/-- A permutation supported above `t` is a graph-matching permutation when
    every ordered-pair mismatch residual is strictly less than `t²`. -/
theorem exact_of_residual_lt (A B : BinaryMatrix n) (Q : MatrixQ n)
    (p : Equiv.Perm (Fin n)) (t : ℚ) (ht : 0 ≤ t)
    (hnonneg : ∀ i k, 0 ≤ Q i k)
    (hfloor : ∀ i, t ≤ Q i (p i))
    (hsmall : ∀ i j, residual A B Q i j < t * t) :
    ∀ i j, A i j = B (p i) (p j) := by
  intro i j
  by_contra hmis
  exact (not_lt_of_ge (residual_lower_of_mismatch A B Q p t ht hnonneg hfloor i j hmis))
    (hsmall i j)

/-- The target adjacency averaged independently under two rows of `Q`. -/
def mixedEntry (B : BinaryMatrix n) (Q : MatrixQ n) (i j : Fin n) : ℚ :=
  ∑ k : Fin n, ∑ l : Fin n, Q i k * Q j l * (if B k l then 1 else 0)

/-- For stochastic nonnegative rows, binary mismatch loss equals the absolute
    entrywise error between the source adjacency and the mixed target adjacency. -/
theorem residual_eq_abs (A B : BinaryMatrix n) (Q : MatrixQ n)
    (hnonneg : ∀ i k, 0 ≤ Q i k)
    (hrow : ∀ i, ∑ k : Fin n, Q i k = 1) (i j : Fin n) :
    residual A B Q i j = |(if A i j then (1 : ℚ) else 0) - mixedEntry B Q i j| := by
  have hsum : (∑ k : Fin n, ∑ l : Fin n, Q i k * Q j l) = 1 := by
    simp [← Finset.mul_sum, hrow]
  have hnon : 0 ≤ residual A B Q i j := by
    unfold residual
    apply Finset.sum_nonneg
    intro k hk
    apply Finset.sum_nonneg
    intro l hl
    apply mul_nonneg (mul_nonneg (hnonneg i k) (hnonneg j l))
    split_ifs <;> norm_num
  have hmass : 0 ≤ mixedEntry B Q i j := by
    unfold mixedEntry
    apply Finset.sum_nonneg
    intro k hk
    apply Finset.sum_nonneg
    intro l hl
    apply mul_nonneg (mul_nonneg (hnonneg i k) (hnonneg j l))
    split_ifs <;> norm_num
  cases ha : A i j with
  | false =>
    have heq : residual A B Q i j = mixedEntry B Q i j := by
      unfold residual mixedEntry
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro l hl
      cases hb : B k l <;> simp [ha]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_sub, abs_neg, abs_of_nonneg hmass]
    exact heq
  | true =>
    have heq : residual A B Q i j + mixedEntry B Q i j = 1 := by
      rw [← hsum]
      unfold residual mixedEntry
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro l hl
      cases hb : B k l <;> simp [ha]
    have : 0 ≤ 1 - mixedEntry B Q i j := by linarith
    simp only [↓reduceIte, abs_of_nonneg this]
    linarith

end GraphIsoResearch.QuadraticResidual
