import OMAReductions.R_oeis_a087676_R1
import Mathlib

/-!
Reduction of oeis-a087676.R1.H1: split Finset residues mod 729 into four blocks.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a087676_R1_H1_R1

open OMA.S_oeis_a087676

/-- Block 1: residues 4 … 193 (mod 729). -/
def H1 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ ({4, 13, 40, 193} : Finset ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)
/-- Block 2: residues 202 … 274 (mod 729). -/
def H2 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ ({202, 247, 256, 274} : Finset ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)
/-- Block 3: residues 328 … 517 (mod 729). -/
def H3 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ ({328, 337, 445, 517} : Finset ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)
/-- Block 4: residues 526 … 679 (mod 729). -/
def H4 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 729 ∈ ({526, 571, 580, 679} : Finset ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a087676_R1.H1 := by
  intro h1 h2 h3 h4 n hn hmem
  have hOr : n % 729 = 4 ∨ n % 729 = 13 ∨ n % 729 = 40 ∨ n % 729 = 193 ∨ n % 729 = 202 ∨ n % 729 = 247 ∨ n % 729 = 256 ∨ n % 729 = 274 ∨ n % 729 = 328 ∨ n % 729 = 337 ∨ n % 729 = 445 ∨ n % 729 = 517 ∨ n % 729 = 526 ∨ n % 729 = 571 ∨ n % 729 = 580 ∨ n % 729 = 679 := by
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

end OMA.R_oeis_a087676_R1_H1_R1
