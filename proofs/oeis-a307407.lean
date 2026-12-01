import OMAStatements.S_oeis_a307407
import Mathlib

open OMA.S_oeis_a307407

theorem sq7 (k : ℕ) (s : Option ℕ) (h : ∀ y, s = some y → y % 2 = 0 ∧ y ≠ 8) :
    ∀ y, squeezed k s = some y → y % 2 = 0 ∧ y ≠ 8 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro y hy
    obtain ⟨x, hx, hd⟩ := Option.bind_eq_some_iff.mp hy
    simp [divide] at hd
    have := ih x hx
    omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a307407.main) := by
  rintro ⟨-, h⟩
  obtain ⟨⟨r, j⟩, hp, -⟩ := h 8 (by norm_num)
  simp only [printed, wordPrefix] at hp
  split_ifs at hp
  have hs := sq7 (j / 4) (if j % 2 = 0 then some (4 * seed r) else (divide (seed r)).map (4 * ·))
    (by split_ifs <;> simp [seed, divide] <;> omega)
  by_cases h4 : j % 4 < 2 <;> simp only [candidate, h4, if_true, if_false] at hp
  · exact (hs 8 hp).2 rfl
  · obtain ⟨x, hx, hd⟩ := Option.bind_eq_some_iff.mp hp
    simp [divide] at hd
    have := hs x hx
    omega
