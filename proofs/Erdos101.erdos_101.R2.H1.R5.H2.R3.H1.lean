import OMAReductions.R_Erdos101_erdos_101_R2_H1_R5_H2_R3
import Mathlib

-- Step Erdos101.erdos_101.R2.H1.R5.H2.R3.H1: peeling a dense set of triples to minimum fiber size.
-- Put theta = delta n / 6 with n = |V|. For a set X of pairs (coordinate, value) let keep X be the
-- triples of E whose coordinates avoid all the values of X, and call X good when
-- |E| - theta |X| <= |keep X|. The empty set is good; take a good X of largest size and U = keep X.
-- Since |X| <= 3 n, |U| >= |E| - theta 3 n >= delta n ^ 2 - delta n ^ 2 / 2. If some e in U had a
-- coordinate fiber in U with fewer than theta triples, that pair (coordinate, value of e) is not in
-- X, and adding it removes fewer than theta triples, so X would not be largest.

namespace OMAStepE101PeelTriples

open Finset
open scoped Classical

/-- The elements of `E` whose `f k` values avoid all pairs `(k, v)` of `X`. The `Fintype`
instances make the bounded quantifier decidable through the same instance as at the use sites. -/
noncomputable def keep {T V ι : Type*} [Fintype V] [Fintype ι] (f : ι → T → V) (E : Finset T)
    (X : Finset (ι × V)) : Finset T :=
  E.filter (fun t => ∀ kv ∈ X, f kv.1 t ≠ kv.2)

theorem peel {T V ι : Type*} [Fintype V] [Fintype ι] (f : ι → T → V) (θ : ℝ) (hθ : 0 ≤ θ)
    (E : Finset T) :
    ∃ U ⊆ E, (E.card : ℝ) - θ * ((Fintype.card ι * Fintype.card V : ℕ) : ℝ) ≤ U.card ∧
      ∀ e ∈ U, ∀ k, θ ≤ ((U.filter (fun t => f k t = f k e)).card : ℝ) := by
  have h0 : (∅ : Finset (ι × V)) ∈ (univ : Finset (ι × V)).powerset.filter
      (fun X => (E.card : ℝ) - θ * X.card ≤ (keep f E X).card) := by
    rw [mem_filter]
    refine ⟨empty_mem_powerset _, ?_⟩
    have hk : keep f E ∅ = E := by
      unfold keep
      exact filter_true_of_mem (fun t _ kv hkv => absurd hkv (notMem_empty kv))
    rw [hk, card_empty, Nat.cast_zero, mul_zero, sub_zero]
  obtain ⟨X, hXG, hmax⟩ := exists_max_image ((univ : Finset (ι × V)).powerset.filter
      (fun X => (E.card : ℝ) - θ * X.card ≤ (keep f E X).card)) card ⟨∅, h0⟩
  obtain ⟨-, hXgood⟩ := mem_filter.mp hXG
  refine ⟨keep f E X, filter_subset _ _, ?_, ?_⟩
  · have hXc : (X.card : ℝ) ≤ ((Fintype.card ι * Fintype.card V : ℕ) : ℝ) := by
      have h := card_le_univ X
      rw [Fintype.card_prod] at h
      exact_mod_cast h
    have := mul_le_mul_of_nonneg_left hXc hθ
    linarith
  · intro e he k
    by_contra hlt
    push_neg at hlt
    have hkX : (k, f k e) ∉ X := by
      intro h
      exact (mem_filter.mp he).2 (k, f k e) h rfl
    have hins : keep f E (insert (k, f k e) X) =
        (keep f E X).filter (fun t => ¬ f k t = f k e) := by
      unfold keep
      ext t
      simp only [mem_filter, mem_insert, forall_eq_or_imp, ne_eq]
      tauto
    have hsplit := card_filter_add_card_filter_not (s := keep f E X) (fun t => f k t = f k e)
    have hsplitR : (((keep f E X).filter (fun t => f k t = f k e)).card : ℝ) +
        ((keep f E X).filter (fun t => ¬ f k t = f k e)).card = (keep f E X).card := by
      exact_mod_cast hsplit
    have hgood' : insert (k, f k e) X ∈ (univ : Finset (ι × V)).powerset.filter
        (fun X => (E.card : ℝ) - θ * X.card ≤ (keep f E X).card) := by
      rw [mem_filter]
      refine ⟨mem_powerset.mpr (subset_univ _), ?_⟩
      rw [hins, card_insert_of_notMem hkX]
      push_cast
      linarith
    have hle := hmax _ hgood'
    rw [card_insert_of_notMem hkX] at hle
    omega

theorem main (V : Type) [Fintype V] (δ : ℝ) (E : Finset (V × V × V)) (hδ : 0 < δ)
    (hE : δ * (Fintype.card V : ℝ) ^ 2 ≤ E.card) :
    ∃ U ⊆ E, δ / 2 * (Fintype.card V : ℝ) ^ 2 ≤ U.card ∧
      ∀ e ∈ U, ∀ p ∈ ([Prod.fst, fun t => t.2.1, fun t => t.2.2] : List ((V × V × V) → V)),
        δ / 6 * Fintype.card V ≤ ((U.filter fun t => p t = p e).card : ℝ) := by
  obtain ⟨U, hUE, hUc, hUf⟩ := peel
    (![Prod.fst, fun t => t.2.1, fun t => t.2.2] : Fin 3 → (V × V × V) → V)
    (δ / 6 * Fintype.card V) (mul_nonneg (div_nonneg hδ.le (by norm_num)) (Nat.cast_nonneg _)) E
  refine ⟨U, hUE, ?_, ?_⟩
  · rw [Fintype.card_fin] at hUc
    push_cast at hUc
    nlinarith
  · intro e he p hp
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact hUf e he 0
    · exact hUf e he 1
    · exact hUf e he 2

end OMAStepE101PeelTriples

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R3.H1 := by
  intro V _ δ E hδ hE
  exact OMAStepE101PeelTriples.main V δ E hδ hE
