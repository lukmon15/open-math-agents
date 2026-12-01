import OMAReductions.R_oeis_a087676_R1
import Mathlib

/-!
Reduction of oeis-a087676.R1.H2: split Finset residues mod 729 into four blocks.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a087676_R1_H2_R1

open OMA.S_oeis_a087676

/-- Block 1: residues 5 … 248 (mod 729). -/
def H1 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ ({5, 23, 167, 248} : Finset ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)
/-- Block 2: residues 275 … 374 (mod 729). -/
def H2 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ ({275, 293, 356, 374} : Finset ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)
/-- Block 3: residues 428 … 536 (mod 729). -/
def H3 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ ({428, 509, 518, 536} : Finset ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)
/-- Block 4: residues 599 … 671 (mod 729). -/
def H4 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ ({599, 617, 653, 671} : Finset ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a087676_R1.H2 := by
  intro h1 h2 h3 h4 n hn hmem
  have hOr : n % 729 = 5 ∨ n % 729 = 23 ∨ n % 729 = 167 ∨ n % 729 = 248 ∨ n % 729 = 275 ∨ n % 729 = 293 ∨ n % 729 = 356 ∨ n % 729 = 374 ∨ n % 729 = 428 ∨ n % 729 = 509 ∨ n % 729 = 518 ∨ n % 729 = 536 ∨ n % 729 = 599 ∨ n % 729 = 617 ∨ n % 729 = 653 ∨ n % 729 = 671 := by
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

end OMA.R_oeis_a087676_R1_H2_R1
