import OMAStatements.S_arxiv_2607_06247

open OMA.S_arxiv_2607_06247

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_06247.main := by
  refine fun _ τ => ⟨fun h i j hij hi _ => ?_, fun h ⟨a, b, c, hab, hbc, hcb, hba⟩ => ?_⟩
  · by_contra hle
    have hlt : τ j < τ i := lt_of_le_of_ne (not_lt.mp hle) (τ.injective.ne hij.ne')
    unfold IsLRMax at hi
    push Not at hi
    obtain ⟨a, hai, ha⟩ := hi
    exact h ⟨a, i, j, hai, hij, hlt, lt_of_le_of_ne ha (τ.injective.ne hai.ne')⟩
  · exact lt_asymm hcb (h b c hbc (fun hm => lt_asymm hba (hm a hab))
      (fun hm => lt_asymm hcb (hm b hbc)))
