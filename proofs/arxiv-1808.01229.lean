import OMAStatements.S_arxiv_1808_01229

open OMA.S_arxiv_1808_01229

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_01229.main := by
  intro hC2 n F h3 h2
  let U : Finset (Finset (Fin n)) := Finset.univ.filter fun H => ∃ A ∈ F, A ⊆ H
  have hFU : F ⊆ U := fun A hA => Finset.mem_filter.mpr ⟨Finset.mem_univ _, A, hA, Finset.Subset.refl _⟩
  have hU_up : IsUpSet U := fun A hA H hAH => by
    obtain ⟨A₀, hA₀, hAA⟩ := (Finset.mem_filter.mp hA).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, A₀, hA₀, hAA.trans hAH⟩
  have hU3 : ThreeWiseInt 1 U := fun A hA B hB C hC => by
    obtain ⟨A₀, hA₀, hAA⟩ := (Finset.mem_filter.mp hA).2
    obtain ⟨B₀, hB₀, hBB⟩ := (Finset.mem_filter.mp hB).2
    obtain ⟨C₀, hC₀, hCC⟩ := (Finset.mem_filter.mp hC).2
    exact (h3 A₀ hA₀ B₀ hB₀ C₀ hC₀).trans
      (Finset.card_le_card (Finset.inter_subset_inter (Finset.inter_subset_inter hAA hBB) hCC))
  have hU2 : TwoWiseInt 3 U := fun A hA B hB => by
    obtain ⟨A₀, hA₀, hAA⟩ := (Finset.mem_filter.mp hA).2
    obtain ⟨B₀, hB₀, hBB⟩ := (Finset.mem_filter.mp hB).2
    exact (h2 A₀ hA₀ B₀ hB₀).trans (Finset.card_le_card (Finset.inter_subset_inter hAA hBB))
  have hσ_int : ∀ X ∈ sigma U, ∀ Y ∈ sigma U, (X ∩ Y).Nonempty := by
    have hmem : ∀ X ∈ sigma U, ∃ A ∈ U, (A \ X).card ≤ 1 := fun X hX => by
      rcases Finset.mem_union.mp hX with hXU | hXs
      · exact ⟨X, hXU, by simp⟩
      · obtain ⟨A, hAU, _, hcard⟩ := Finset.mem_shadow_iff_exists_sdiff.mp hXs; exact ⟨A, hAU, hcard.le⟩
    intro X hX Y hY
    obtain ⟨A, hAU, hAX⟩ := hmem X hX
    obtain ⟨B, hBU, hBY⟩ := hmem Y hY
    have hsub : A ∩ B ⊆ (X ∩ Y) ∪ (A \ X) ∪ (B \ Y) := fun x hx => by
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx ⊢; tauto
    have hle := (hU2 A hAU B hBU).trans (Finset.card_le_card hsub)
    have h1 := Finset.card_union_le ((X ∩ Y) ∪ (A \ X)) (B \ Y)
    have h2' := Finset.card_union_le (X ∩ Y) (A \ X)
    exact Finset.card_pos.mp (by omega)
  have hdisj : Disjoint (sigma U) ((sigma U).image compl) := by
    rw [Finset.disjoint_left]; intro X hX hXc
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hXc
    obtain ⟨x, hx⟩ := hσ_int Yᶜ hX Y hY
    rw [Finset.mem_inter, Finset.mem_compl] at hx; exact hx.1 hx.2
  have hσ_le : 2 * (sigma U).card ≤ 2 ^ n := by
    have hunion : (sigma U ∪ (sigma U).image compl).card ≤ 2 ^ n :=
      (Finset.card_le_univ _).trans_eq (by simp)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ compl_injective] at hunion
    omega
  have hC2U := hC2 n U hU_up hU3
  have hFU_card := Finset.card_le_card hFU
  omega
