import OMAReductions.R_oeis_a087676_R1
import Mathlib

/-!
Reduction of oeis-a087676.R1.H4: split Finset residues mod 729 into four blocks.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a087676_R1_H4_R1

open OMA.S_oeis_a087676

/-- Block 1: residues 17 … 251 (mod 729). -/
def H1 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ ({17, 179, 197, 251} : Finset ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)
/-- Block 2: residues 260 … 413 (mod 729). -/
def H2 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ ({260, 314, 359, 413} : Finset ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)
/-- Block 3: residues 422 … 494 (mod 729). -/
def H3 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ ({422, 440, 476, 494} : Finset ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)
/-- Block 4: residues 557 … 719 (mod 729). -/
def H4 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ ({557, 602, 656, 719} : Finset ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a087676_R1.H4 := by
  intro h1 h2 h3 h4 n hn hmem
  have hOr : n % 729 = 17 ∨ n % 729 = 179 ∨ n % 729 = 197 ∨ n % 729 = 251 ∨ n % 729 = 260 ∨ n % 729 = 314 ∨ n % 729 = 359 ∨ n % 729 = 413 ∨ n % 729 = 422 ∨ n % 729 = 440 ∨ n % 729 = 476 ∨ n % 729 = 494 ∨ n % 729 = 557 ∨ n % 729 = 602 ∨ n % 729 = 656 ∨ n % 729 = 719 := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
  rcases hOr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])

end OMA.R_oeis_a087676_R1_H4_R1
