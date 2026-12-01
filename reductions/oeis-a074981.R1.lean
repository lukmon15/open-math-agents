import OMAStatements.S_oeis_a074981

namespace OMA.R_oeis_a074981_R1

/-- Every exception is 2 modulo 4. -/
def H1 : Prop := ∀ n : ℕ, n % 4 ≠ 2 →
  ∃ r s i j : ℕ, 0 < r ∧ 0 < s ∧ 1 < i ∧ 1 < j ∧ r ^ i = s ^ j + n

/-- The exceptional class 2 modulo 4 has precisely the conjectured list of failures. -/
def H2 : Prop := ∀ n : ℕ, n % 4 = 2 →
  ((∀ r s i j : ℕ, 0 < r → 0 < s → 1 < i → 1 < j → r ^ i ≠ s ^ j + n) ↔
    n ∈ ({6, 14, 34, 42, 50, 58, 62, 66, 70, 78, 82, 86, 90, 102, 110,
       114, 130, 134, 158, 178, 182, 202, 206, 210, 226, 230, 238, 246,
       254, 258, 266, 274, 278, 290, 302, 306, 310, 314, 322, 326, 330,
       358, 374, 378, 390, 394, 398, 402, 410, 418, 422, 426} : Set ℕ))

set_option maxRecDepth 2000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a074981.main := by
  intro oddOrFour residual
  apply Set.ext
  intro n
  by_cases h : n % 4 = 2
  · exact residual n h
  constructor
  · intro hnone
    obtain ⟨r,s,i,j,hr,hs,hi,hj,he⟩ := oddOrFour n h
    exact (hnone r s i j hr hs hi hj he).elim
  · intro hmem
    exfalso
    apply h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end OMA.R_oeis_a074981_R1
