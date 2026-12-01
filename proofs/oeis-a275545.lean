import OMAStatements.S_oeis_a275545

open OMA.S_oeis_a275545 in
theorem OMA.solution : type_of% @OMA.S_oeis_a275545.main := by
  have h : ∀ i, level (-1) i = (level 1 i).image (-·) := by
    intro i
    induction i with
    | zero => simp [level]
    | succ i ih =>
      simp only [level, step, ih, Finset.image_union, Finset.image_image]
      congr 1 <;> exact Finset.image_congr fun x _ => by simp; ring
  rintro (_ | n)
  · rfl
  · simp [a, h, Finset.card_image_of_injective _ neg_injective]
