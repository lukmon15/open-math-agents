import OMAStatements.S_mo_345359
import Mathlib

private theorem zmod2_ne_zero_eq_one (z : ZMod 2) (hz : z ≠ 0) : z = 1 := by
  fin_cases z
  · exact (hz rfl).elim
  · rfl

private theorem no_nonzero_pair_sum_product :
    ∀ a : Fin 2 → ZMod 2, (∀ i, a i ≠ 0) →
      (∑ i, a i) ≠ ∏ i, a i := by
  intro a ha
  have h0 := zmod2_ne_zero_eq_one (a 0) (ha 0)
  have h1 := zmod2_ne_zero_eq_one (a 1) (ha 1)
  simp [Fin.sum_univ_two, Fin.prod_univ_two, h0, h1]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_345359.main) := by
  intro h
  obtain ⟨a, ha, hsum⟩ := h (ZMod 2)
    (by rw [ZMod.ringChar_zmod_n]; norm_num) 2 (by decide)
  exact no_nonzero_pair_sum_product a ha hsum
