import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1_H3_R3
import Mathlib

-- Step Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R1.H3.R3.H1: a random 3-coloring followed by peeling. For a
-- triple e with distinct coordinates, the colorings c : S -> Fin 3 with c e.1 = 0, c e.2.1 = 1 and
-- c e.2.2 = 2 are those with three prescribed values, 3 ^ (n - 3) of the 3 ^ n colorings, so some
-- coloring keeps a set F' of at least |F| / 27 triples. Then peel F' with theta = eta n / 54: among
-- sets X of pairs (coordinate, value) with |F'| - theta |X| <= |keep X| take one of largest size. Only
-- the n pairs (c v, v) can occur, since a triple of F' has its k-th coordinate in color class k, so
-- the result keeps at least |F'| - theta n >= eta n ^ 2 / 27 - eta n ^ 2 / 54 triples, and a coordinate
-- fiber below theta would let X grow.

namespace OMAStepE101ColorPeel

open Finset
open scoped Classical

/-- The elements of `E` whose `f k` values avoid all pairs `(k, v)` of `X`. -/
noncomputable def keep {T V ι : Type*} (f : ι → T → V) (E : Finset T) (X : Finset (ι × V)) :
    Finset T :=
  E.filter (fun t => ∀ kv ∈ X, f kv.1 t ≠ kv.2)

/-- Peeling when only the pairs of `Y` can occur. -/
theorem peelY {T V ι : Type*} (f : ι → T → V) (θ : ℝ) (hθ : 0 ≤ θ) (E : Finset T)
    (Y : Finset (ι × V)) (hY : ∀ e ∈ E, ∀ k, (k, f k e) ∈ Y) :
    ∃ U ⊆ E, (E.card : ℝ) - θ * Y.card ≤ U.card ∧
      ∀ e ∈ U, ∀ k, θ ≤ ((U.filter (fun t => f k t = f k e)).card : ℝ) := by
  have h0 : (∅ : Finset (ι × V)) ∈ Y.powerset.filter
      (fun X => (E.card : ℝ) - θ * X.card ≤ (keep f E X).card) := by
    rw [mem_filter]
    refine ⟨empty_mem_powerset _, ?_⟩
    have hk : keep f E ∅ = E := by
      unfold keep
      exact filter_true_of_mem (fun t _ kv hkv => absurd hkv (notMem_empty kv))
    rw [hk, card_empty, Nat.cast_zero, mul_zero, sub_zero]
  obtain ⟨X, hXG, hmax⟩ := exists_max_image (Y.powerset.filter
      (fun X => (E.card : ℝ) - θ * X.card ≤ (keep f E X).card)) card ⟨∅, h0⟩
  obtain ⟨hXY, hXgood⟩ := mem_filter.mp hXG
  rw [mem_powerset] at hXY
  refine ⟨keep f E X, filter_subset _ _, ?_, ?_⟩
  · have hXc : (X.card : ℝ) ≤ Y.card := by exact_mod_cast card_le_card hXY
    have := mul_le_mul_of_nonneg_left hXc hθ
    linarith
  · intro e he k
    by_contra hlt
    push_neg at hlt
    have heE : e ∈ E := (mem_filter.mp he).1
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
    have hgood' : insert (k, f k e) X ∈ Y.powerset.filter
        (fun X => (E.card : ℝ) - θ * X.card ≤ (keep f E X).card) := by
      rw [mem_filter, mem_powerset]
      refine ⟨insert_subset (hY e heE k) hXY, ?_⟩
      rw [hins, card_insert_of_notMem hkX]
      push_cast
      linarith
    have hle := hmax _ hgood'
    rw [card_insert_of_notMem hkX] at hle
    omega

/-- Functions with prescribed values on `A`. -/
theorem card_prescribed {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (A : Finset α)
    (g : α → β) :
    ((univ : Finset (α → β)).filter (fun c => ∀ x ∈ A, c x = g x)).card =
      Fintype.card β ^ (Fintype.card α - A.card) := by
  have h : (univ : Finset (α → β)).filter (fun c => ∀ x ∈ A, c x = g x) =
      Fintype.piFinset (fun x => if x ∈ A then {g x} else univ) := by
    ext c
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hc x
      split_ifs with hx
      · exact mem_singleton.mpr (hc x hx)
      · exact mem_univ _
    · intro hc x hx
      have hcx := hc x
      rw [if_pos hx] at hcx
      exact mem_singleton.mp hcx
  have h2 : ∀ x, (if x ∈ A then ({g x} : Finset β) else univ).card =
      if x ∈ A then 1 else Fintype.card β := by
    intro x
    split_ifs
    · exact card_singleton _
    · exact card_univ
  have h3 : (univ : Finset α).filter (fun x => ¬ x ∈ A) = univ \ A := by
    ext x
    simp
  rw [h, Fintype.card_piFinset, prod_congr rfl (fun x _ => h2 x), prod_ite, prod_const_one,
    one_mul, prod_const, h3, card_univ_sdiff]

theorem card_good {α : Type*} [Fintype α] (e : α × α × α)
    (hd : e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2) :
    ((univ : Finset (α → Fin 3)).filter
      (fun c => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)).card = 3 ^ (Fintype.card α - 3) := by
  obtain ⟨h12, h13, h23⟩ := hd
  have hA : ({e.1, e.2.1, e.2.2} : Finset α).card = 3 := by
    rw [card_insert_of_notMem, card_pair h23]
    simp [h12, h13]
  have heq : (univ : Finset (α → Fin 3)).filter
      (fun c => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) =
      (univ : Finset (α → Fin 3)).filter (fun c => ∀ x ∈ ({e.1, e.2.1, e.2.2} : Finset α),
        c x = (fun x => if x = e.1 then 0 else if x = e.2.1 then 1 else 2) x) := by
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, forall_eq_or_imp,
      forall_eq]
    simp [h12.symm, h13.symm, h23.symm]
  rw [heq, card_prescribed, hA, Fintype.card_fin]

theorem coloring {α : Type*} [Fintype α] (F : Finset (α × α × α))
    (hd : ∀ e ∈ F, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2) :
    ∃ c : α → Fin 3, F.card ≤
      27 * (F.filter (fun e => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)).card := by
  have hsum : ∑ c ∈ (univ : Finset (α → Fin 3)), F.card ≤ ∑ c ∈ (univ : Finset (α → Fin 3)),
      27 * (F.filter (fun e => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)).card := by
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul, ← mul_sum]
    simp only [card_filter]
    rw [sum_comm]
    have hc : ∀ e ∈ F, ∑ c : α → Fin 3,
        (if c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2 then 1 else 0) = 3 ^ (Fintype.card α - 3) := by
      intro e he
      rw [← card_filter]
      exact card_good e (hd e he)
    rw [sum_congr rfl hc, sum_const, smul_eq_mul]
    have h27 : 3 ^ Fintype.card α ≤ 27 * 3 ^ (Fintype.card α - 3) := by
      rcases Nat.lt_or_ge (Fintype.card α) 3 with h | h
      · have h0 : Fintype.card α - 3 = 0 := by omega
        rw [h0, pow_zero, mul_one]
        calc 3 ^ Fintype.card α ≤ 3 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ ≤ 27 := by norm_num
      · rw [show 27 = 3 ^ 3 by norm_num, ← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 3 ^ Fintype.card α * F.card ≤ 27 * 3 ^ (Fintype.card α - 3) * F.card :=
          Nat.mul_le_mul_right _ h27
      _ = 27 * (F.card * 3 ^ (Fintype.card α - 3)) := by ring
  obtain ⟨c, _, hc⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨c, hc⟩

theorem main3 {α : Type*} [Fintype α] (η : ℝ) (hη : 0 < η) (F : Finset (α × α × α))
    (hF : η * (Fintype.card α : ℝ) ^ 2 ≤ F.card)
    (hd : ∀ e ∈ F, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2) :
    ∃ U ⊆ F, (η / 54) * (Fintype.card α : ℝ) ^ 2 ≤ U.card ∧
      (∃ c : α → Fin 3, ∀ e ∈ U, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) ∧
      (∀ e ∈ U, (η / 54) * (Fintype.card α : ℝ) ≤ ((U.filter (fun f => f.1 = e.1)).card : ℝ) ∧
        (η / 54) * (Fintype.card α : ℝ) ≤ ((U.filter (fun f => f.2.1 = e.2.1)).card : ℝ) ∧
        (η / 54) * (Fintype.card α : ℝ) ≤ ((U.filter (fun f => f.2.2 = e.2.2)).card : ℝ)) := by
  obtain ⟨c, hc⟩ := coloring F hd
  have hθ : 0 ≤ (η / 54) * (Fintype.card α : ℝ) :=
    mul_nonneg (div_nonneg hη.le (by norm_num)) (Nat.cast_nonneg _)
  obtain ⟨U, hUF', hUc, hUf⟩ :=
    peelY (![Prod.fst, fun t => t.2.1, fun t => t.2.2] : Fin 3 → (α × α × α) → α)
      ((η / 54) * Fintype.card α) hθ
      (F.filter (fun e => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2))
      ((univ : Finset α).image (fun v => (c v, v))) (by
        intro e he k
        have hg := (mem_filter.mp he).2
        refine mem_image.mpr ⟨(![Prod.fst, fun t => t.2.1, fun t => t.2.2] :
          Fin 3 → (α × α × α) → α) k e, mem_univ _, ?_⟩
        refine Prod.ext ?_ rfl
        show c ((![Prod.fst, fun t => t.2.1, fun t => t.2.2] : Fin 3 → (α × α × α) → α) k e) = k
        fin_cases k
        · exact hg.1
        · exact hg.2.1
        · exact hg.2.2)
  have hY : (((univ : Finset α).image (fun v => (c v, v))).card : ℝ) ≤ Fintype.card α := by
    exact_mod_cast card_image_le.trans (le_of_eq card_univ)
  have hcR : (F.card : ℝ) ≤ 27 * (F.filter (fun e => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)).card := by
    exact_mod_cast hc
  refine ⟨U, hUF'.trans (filter_subset _ _), ?_, ⟨c, fun e he => (mem_filter.mp (hUF' he)).2⟩, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left hY hθ
    nlinarith
  · intro e he
    exact ⟨hUf e he 0, hUf e he 1, hUf e he 2⟩

end OMAStepE101ColorPeel

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1_H3_R3.H1 := by
  intro η hη S F hF hd
  have h := OMAStepE101ColorPeel.main3 η hη F (by rw [Fintype.card_coe]; exact hF) hd
  rw [Fintype.card_coe] at h
  -- `main3` decides equality in `↥S` classically, the statement through the instance of `ℝ²`.
  convert h
