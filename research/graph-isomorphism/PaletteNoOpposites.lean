import PaletteEncoding
import LiftAntipodes
import Mathlib.Tactic.FinCases

/-! The fixed palette prevents complementary closed-neighborhood rows. -/

namespace GraphIsoResearch.PaletteNoOpposites

open PaletteEncoding LiftAntipodes

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool)

theorem no_opposite (x y : V ⊕ Fin 7) : ¬ Opposite (palette G c) x y := by
  intro h
  have h3 := h (.inr 3)
  have h4 := h (.inr 4)
  have h5 := h (.inr 5)
  have h6 := h (.inr 6)
  simp only [mem_closedNeighbors] at h3 h4 h5 h6
  rcases x with x | i <;> rcases y with y | j
  · simp [palette, coloredEdge] at h3
  · fin_cases j <;> simp_all [palette, coloredEdge, paletteEdge]
  · fin_cases i <;> simp_all [palette, coloredEdge, paletteEdge]
  · fin_cases i <;> fin_cases j <;> simp_all [palette, paletteEdge]

end GraphIsoResearch.PaletteNoOpposites
