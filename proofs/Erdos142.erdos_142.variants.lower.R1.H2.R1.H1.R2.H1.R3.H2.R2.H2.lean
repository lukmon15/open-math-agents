import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R3_H2_R2
import Mathlib

-- Base-12 digits coloured by a three-colouring of the residues mod 12 without monochromatic
-- progressions, then induction on the number of digits (the argument of the first merged proof).
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R3_H2_R2.H2 := fun k => by
  induction k with
  | zero => exact ⟨fun _ => 0, by simp⟩
  | succ k h =>
    obtain ⟨c, h⟩ := h
    let g : ZMod 12 → Fin 3 := (![0, 0, 1, 0, 0, 1, 1, 2, 2, 1, 2, 2] : Fin 12 → Fin 3)
    refine ⟨fun a => finProdFinEquiv (c (a / 12), g a), fun a t x y => ?_⟩
    replace x := Prod.ext_iff.1 (finProdFinEquiv.injective x)
    replace y := Prod.ext_iff.1 (finProdFinEquiv.injective y)
    have z := (by decide : ∀ r s : ZMod 12, g r = g (r + s) → g (r + s) = g (r + 2 * s) → s = 0)
      a t (by simpa using x.2) (by simpa using y.2)
    obtain ⟨u, rfl⟩ := (ZMod.natCast_eq_zero_iff t 12).1 z
    rw [(by omega : (a + 12 * u) / 12 = a / 12 + u)] at x y
    rw [(by omega : (a + 2 * (12 * u)) / 12 = a / 12 + 2 * u)] at y
    exact pow_succ' 12 k ▸ Nat.mul_dvd_mul_left 12 (h _ _ x.1 y.1)
