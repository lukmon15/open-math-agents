import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2

-- Reduction Erdos1182.erdos_1182.variants.small_values.R2.H2.R1 of step Erdos1182.erdos_1182.variants.small_values.R2.H2
-- Credit: @CharlesDardaman

/-! Splitting the Brandt–Brinkmann–Harmuth certificate into universal-containment
sub-hypotheses, one per order of the templates. -/

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1

open SimpleGraph

/-- Orders 7-8 (four masks): universal containment of the template graph in the
complement of every triangle-free graph. -/
def H1 : Prop :=
  (∀ m ∈ ([8757838336, 33688088] : List ℕ),
    ∀ C : SimpleGraph (Fin 13), C.CliqueFree 3 →
      let G : SimpleGraph (Fin 7) :=
        { Adj := fun i j => i ≠ j ∧ m.testBit ((min i j).val*7+(max i j).val) = false
          symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
          loopless := ⟨by simp⟩ }
      G ⊑ Cᶜ) ∧
  (∀ m ∈ ([36169948434793600, 70781333153792] : List ℕ),
    ∀ C : SimpleGraph (Fin 15), C.CliqueFree 3 →
      let G : SimpleGraph (Fin 8) :=
        { Adj := fun i j => i ≠ j ∧ m.testBit ((min i j).val*8+(max i j).val) = false
          symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
          loopless := ⟨by simp⟩ }
      G ⊑ Cᶜ)

/-- Orders 9-10 (three masks): universal containment. -/
def H2 : Prop :=
  (∀ m ∈ ([2251801971660822] : List ℕ),
    ∀ C : SimpleGraph (Fin 17), C.CliqueFree 3 →
      let G : SimpleGraph (Fin 9) :=
        { Adj := fun i j => i ≠ j ∧ m.testBit ((min i j).val*9+(max i j).val) = false
          symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
          loopless := ⟨by simp⟩ }
      G ⊑ Cᶜ) ∧
  (∀ m ∈ ([618970019714747783169716278, 72057645653176374] : List ℕ),
    ∀ C : SimpleGraph (Fin 19), C.CliqueFree 3 →
      let G : SimpleGraph (Fin 10) :=
        { Adj := fun i j => i ≠ j ∧ m.testBit ((min i j).val*10+(max i j).val) = false
          symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
          loopless := ⟨by simp⟩ }
      G ⊑ Cᶜ)

/-- Order 11 (two masks): universal containment. -/
def H3 : Prop :=
  ∀ m ∈ ([158495020111019088292975255562, 9444734656926049394710] : List ℕ),
    ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
      let G : SimpleGraph (Fin 11) :=
        { Adj := fun i j => i ≠ j ∧ m.testBit ((min i j).val*11+(max i j).val) = false
          symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
          loopless := ⟨by simp⟩ }
      G ⊑ Cᶜ

/-- Order 12 (four masks): universal containment. -/
def H4 : Prop :=
  ∀ m ∈ ([14855280693082744087392632874, 4951760378943817067685560330, 604831853708092460023990, 40564825856395375891792278241302] : List ℕ),
    ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
      let G : SimpleGraph (Fin 12) :=
        { Adj := fun i j => i ≠ j ∧ m.testBit ((min i j).val*12+(max i j).val) = false
          symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
          loopless := ⟨by simp⟩ }
      G ⊑ Cᶜ

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2.H2 := by
  intro h1 h2 h3 h4 k
  fin_cases k
  · dsimp only
    obtain ⟨h7, _⟩ := h1
    intro m hm
    exact BBHFinite.certificate_of_universal (pos := by decide) _ (h7 m hm)
  · dsimp only
    obtain ⟨_, h8⟩ := h1
    intro m hm
    exact BBHFinite.certificate_of_universal (pos := by decide) _ (h8 m hm)
  · dsimp only
    obtain ⟨h9, _⟩ := h2
    intro m hm
    exact BBHFinite.certificate_of_universal (pos := by decide) _ (h9 m hm)
  · dsimp only
    obtain ⟨_, h10⟩ := h2
    intro m hm
    exact BBHFinite.certificate_of_universal (pos := by decide) _ (h10 m hm)
  · dsimp only
    intro m hm
    exact BBHFinite.certificate_of_universal (pos := by decide) _ (h3 m hm)
  · dsimp only
    intro m hm
    exact BBHFinite.certificate_of_universal (pos := by decide) _ (h4 m hm)

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1
