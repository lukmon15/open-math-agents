import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-! A quantitative support matching for doubly stochastic rational matrices. -/

namespace GraphIsoResearch.QuadraticMatching

open scoped BigOperators

/-- Keeping entries at least one over the square of the order still leaves a
perfect matching. A deficient cut would force at least one unit of mass into
a rectangle of small entries. -/
theorem exists_perm_ge_inv_sq {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℚ)
    (nonneg : ∀ i j, 0 ≤ Q i j) (rows : ∀ i, ∑ j, Q i j = 1)
    (cols : ∀ j, ∑ i, Q i j = 1) :
    ∃ p : Equiv.Perm (Fin n), ∀ i, ((n : ℚ)^2)⁻¹ ≤ Q i (p i) := by
  classical
  let τ : ℚ := ((n : ℚ)^2)⁻¹
  let choices (i : Fin n) := Finset.univ.filter fun j : Fin n => τ ≤ Q i j
  have hall (S : Finset (Fin n)) : S.card ≤ (S.biUnion choices).card := by
    let T := S.biUnion choices
    change S.card ≤ T.card
    by_contra h
    have hc : T.card < S.card := Nat.lt_of_not_ge h
    have hs : S.card ≤ n := by simpa using Finset.card_le_univ S
    have hn : 0 < n := by omega
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    have hT : (Tᶜ : Finset (Fin n)).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    have hsmall {i j : Fin n} (hi : i ∈ S) (hj : j ∈ Tᶜ) : Q i j < τ := by
      apply lt_of_not_ge
      intro hij
      exact (Finset.mem_compl.mp hj) (Finset.mem_biUnion.mpr
        ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩)
    have splitRows (i : Fin n) :
        (∑ j ∈ T, Q i j) + (∑ j ∈ Tᶜ, Q i j) = 1 :=
      (Finset.sum_add_sum_compl T (Q i)).trans (rows i)
    have hRow :
        (∑ i ∈ S, ∑ j ∈ T, Q i j) + (∑ i ∈ S, ∑ j ∈ Tᶜ, Q i j) = (S.card : ℚ) := by
      rw [← Finset.sum_add_distrib]
      simp [splitRows]
    have hCol : (∑ i ∈ S, ∑ j ∈ T, Q i j) ≤ (T.card : ℚ) := by
      calc
        _ = ∑ j ∈ T, ∑ i ∈ S, Q i j := Finset.sum_comm
        _ ≤ ∑ j ∈ T, ∑ i, Q i j :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ S) (fun i _ _ => nonneg i j)
        _ = _ := by simp [cols]
    have hcut : (∑ i ∈ S, ∑ j ∈ Tᶜ, Q i j) < 1 := by
      have htc : (Tᶜ : Finset (Fin n)).card ≤ n := by
        simpa using Finset.card_le_univ (Tᶜ : Finset (Fin n))
      have hbound : (S.card : ℚ) * ((Tᶜ : Finset (Fin n)).card : ℚ) ≤ (n : ℚ)^2 := by
        rw [pow_two]
        exact mul_le_mul (by exact_mod_cast hs) (by exact_mod_cast htc) (by positivity)
          (by positivity)
      calc
        _ < ∑ i ∈ S, ∑ j ∈ Tᶜ, τ :=
          Finset.sum_lt_sum_of_nonempty hS fun i hi =>
            Finset.sum_lt_sum_of_nonempty hT fun j hj => hsmall hi hj
        _ = (S.card : ℚ) * ((Tᶜ : Finset (Fin n)).card : ℚ) * τ := by
          simp [nsmul_eq_mul, mul_assoc]
        _ ≤ (n : ℚ)^2 * τ := mul_le_mul_of_nonneg_right hbound (by dsimp [τ]; positivity)
        _ = 1 := by
          have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
          exact mul_inv_cancel₀ (pow_ne_zero _ hnq)
    have hgap : (T.card : ℚ) + 1 ≤ (S.card : ℚ) := by exact_mod_cast hc
    linarith
  obtain ⟨f, hf, hmatch⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective choices).mp hall
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),
    fun i => (Finset.mem_filter.mp (hmatch i)).2⟩

end GraphIsoResearch.QuadraticMatching
