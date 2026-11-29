import QuadraticRounding
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators

/-! A regular graph with a strict best-response permutation of positive cost. -/

namespace GraphIsoResearch.QuadraticTrap

open GraphIsoResearch.QuadraticRounding
open scoped BigOperators

abbrev Vertex := Fin 16

private def rowMask : Vertex → ℕ :=
  ![284, 556, 1091, 2179, 4193, 8338, 16532, 32872,
    5633, 10498, 18692, 34312, 24848, 37408, 37952, 26752]

/-- The adjacency bits of the switched 4-cube. -/
def adjacency (v : Vertex × Vertex) : Bool := (rowMask v.1).testBit v.2.val

private def bitDifference (i j : Vertex) (b : ℕ) : ℕ :=
  if i.val.testBit b = j.val.testBit b then 0 else 1

private def cube (i j : Vertex) : Bool :=
  decide (bitDifference i j 0 + bitDifference i j 1 + bitDifference i j 2 +
    bitDifference i j 3 = 1)

private abbrev edge (a b i j : Vertex) : Prop := (i = a ∧ j = b) ∨ (i = b ∧ j = a)

theorem adjacency_switch :
    ∀ i j,
      adjacency (i, j) =
        if edge 0 1 i j ∨ edge 2 3 i j then false
        else if edge 0 3 i j ∨ edge 1 2 i j then true
        else cube i j := by decide +kernel

theorem adjacency_symm : ∀ i j, adjacency (i, j) = adjacency (j, i) := by decide +kernel

theorem adjacency_loopless : ∀ i, adjacency (i, i) = false := by decide +kernel

theorem adjacency_degree_four :
    ∀ i, (Finset.univ.filter (fun j => adjacency (i, j) = true)).card = 4 := by decide +kernel

private def permute : Vertex → Vertex :=
  ![4, 5, 6, 7, 0, 1, 2, 3, 12, 13, 14, 15, 8, 9, 10, 11]

private theorem permute_twice : ∀ i, permute (permute i) = i := by decide +kernel

/-- Toggle bit 2 of the vertex number. -/
def P : Equiv.Perm Vertex where
  toFun := permute
  invFun := permute
  left_inv := permute_twice
  right_inv := permute_twice

theorem P_xor_four : ∀ i, (P i).val = (i.val ^^^ 4) := by decide +kernel

/-- The contribution of column `j` when it is assigned to target `k`,
with the row permutation held fixed at `P`. -/
def columnCost (j k : Vertex) : ℕ :=
  (Finset.univ.filter (fun i => adjacency (i, j) ≠ adjacency (P i, k))).card

theorem column_margin : ∀ j k, k ≠ P j → columnCost j (P j) + 2 ≤ columnCost j k := by
  decide +kernel

theorem planted_cost : discrepancy adjacency adjacency P P = 16 := by decide +kernel

theorem identity_cost :
    discrepancy adjacency adjacency (Equiv.refl Vertex) (Equiv.refl Vertex) = 0 := by
  decide +kernel

theorem discrepancy_eq_sum_columnCost (q : Equiv.Perm Vertex) :
    discrepancy adjacency adjacency P q = ∑ j, columnCost j (q j) := by
  change (Finset.univ.filter (fun v : Vertex × Vertex =>
    adjacency v ≠ adjacency (P v.1, q v.2))).card =
    ∑ j, (Finset.univ.filter (fun i => adjacency (i, j) ≠ adjacency (P i, q j))).card
  simp only [Finset.card_filter]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem discrepancy_transpose (p q : Equiv.Perm Vertex) :
    discrepancy adjacency adjacency q p = discrepancy adjacency adjacency p q := by
  let swap : Vertex × Vertex ≃ Vertex × Vertex := Equiv.prodComm _ _
  have left : adjacency ∘ swap = adjacency := by
    funext v
    exact adjacency_symm v.2 v.1
  have right : pull adjacency p q ∘ swap = pull adjacency q p := by
    funext v
    exact adjacency_symm (p v.2) (q v.1)
  have h := distance_reindex swap adjacency (pull adjacency p q)
  rw [left, right] at h
  exact h

/-- Every different column permutation increases the objective by at least two. -/
theorem strict_best_response (q : Equiv.Perm Vertex) (distinct : q ≠ P) :
    18 ≤ discrepancy adjacency adjacency P q := by
  have hd : ∃ j, q j ≠ P j := by
    by_contra! h
    exact distinct (Equiv.ext h)
  obtain ⟨j₀, hj₀⟩ := hd
  have point (j : Vertex) :
      columnCost j (P j) + (if j = j₀ then 2 else 0) ≤ columnCost j (q j) := by
    by_cases h : j = j₀
    · subst j
      simpa using column_margin j₀ (q j₀) hj₀
    · by_cases e : q j = P j
      · simp [h, e]
      · simpa [h] using (Nat.le_add_right (columnCost j (P j)) 2).trans (column_margin _ _ e)
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => point j)
  rw [Finset.sum_add_distrib] at sum
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, ← discrepancy_eq_sum_columnCost,
    planted_cost] at sum
  exact sum

end GraphIsoResearch.QuadraticTrap
