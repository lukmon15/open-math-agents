import OMAStatements.S_oeis_a233574

-- At n = 0 the required strict distance bound is impossible.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a233574.main) := by
  intro h
  obtain ⟨a, ha, _⟩ := h 0
  have impossible : Nat.dist 0 a < a := ha.1
  simpa [Nat.dist_zero_left] using impossible
