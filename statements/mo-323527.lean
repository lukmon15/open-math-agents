import Mathlib

namespace OMA.S_mo_323527

abbrev CantorCylinder := Subtype (fun x : ℝ => x ∈ cantorSet) × Set.Icc (0 : ℝ) 1

def AtApex (p : CantorCylinder) : Prop := (p.2 : ℝ) = 1

/-- The only points identified are those at the top of the cylinder. -/
def collapseApex : Setoid CantorCylinder where
  r p q := p = q ∨ (AtApex p ∧ AtApex q)
  iseqv := ⟨fun p => Or.inl rfl,
    fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr ⟨h.2, h.1⟩),
    fun h₁ h₂ => by
      rcases h₁ with rfl | ⟨hp, hq⟩
      · exact h₂
      · rcases h₂ with rfl | ⟨_, hr⟩
        · exact Or.inr ⟨hp, hq⟩
        · exact Or.inr ⟨hp, hr⟩⟩

abbrev CantorFan := Quotient collapseApex

/-- MathOverflow 323527. Is there a connected dense subset of the Cantor
fan in which intersections of connected subsets are connected, allowing
the empty intersection? -/
theorem main :
    ∃ X : Set CantorFan, IsConnected X ∧ Dense X ∧
      ∀ A B : Set CantorFan, A ⊆ X → B ⊆ X → IsConnected A → IsConnected B →
        IsPreconnected (A ∩ B) := by
  sorry

end OMA.S_mo_323527
