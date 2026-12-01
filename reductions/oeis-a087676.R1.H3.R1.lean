import OMAReductions.R_oeis_a087676_R1
import Mathlib

/-!
Reduction of oeis-a087676.R1.H3: split Finset residues mod 729 into four blocks.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a087676_R1_H3_R1

open OMA.S_oeis_a087676

/-- Block 1: residues 34 … 196 (mod 729). -/
def H1 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ ({34, 61, 124, 196} : Finset ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)
/-- Block 2: residues 277 … 439 (mod 729). -/
def H2 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ ({277, 313, 385, 439} : Finset ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)
/-- Block 3: residues 448 … 556 (mod 729). -/
def H3 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ ({448, 475, 547, 556} : Finset ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)
/-- Block 4: residues 610 … 718 (mod 729). -/
def H4 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ ({610, 628, 691, 718} : Finset ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a087676_R1.H3 := by
  intro h1 h2 h3 h4 n hn hmem
  have hOr : n % 729 = 34 ∨ n % 729 = 61 ∨ n % 729 = 124 ∨ n % 729 = 196 ∨ n % 729 = 277 ∨ n % 729 = 313 ∨ n % 729 = 385 ∨ n % 729 = 439 ∨ n % 729 = 448 ∨ n % 729 = 475 ∨ n % 729 = 547 ∨ n % 729 = 556 ∨ n % 729 = 610 ∨ n % 729 = 628 ∨ n % 729 = 691 ∨ n % 729 = 718 := by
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

end OMA.R_oeis_a087676_R1_H3_R1
