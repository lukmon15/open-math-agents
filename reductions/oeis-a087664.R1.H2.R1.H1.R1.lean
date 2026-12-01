import OMAReductions.R_oeis_a087664_R1_H2_R1
import Mathlib

/-!
Reduction of oeis-a087664.R1.H2.R1.H1: split List residues mod 1024 into four blocks.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a087664_R1_H2_R1_H1_R1

open OMA.S_oeis_a087664

/-- Block 1: residues 5 … 31 (mod 1024). -/
def H1 : Prop := ∀ n : ℕ, 8 ≤ n →
  n % 1024 ∈ ([5, 7, 13, 15, 29, 31] : List ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)
/-- Block 2: residues 37 … 75 (mod 1024). -/
def H2 : Prop := ∀ n : ℕ, 8 ≤ n →
  n % 1024 ∈ ([37, 45, 47, 55, 71, 75] : List ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)
/-- Block 3: residues 77 … 141 (mod 1024). -/
def H3 : Prop := ∀ n : ℕ, 8 ≤ n →
  n % 1024 ∈ ([77, 89, 103, 133, 135, 141] : List ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)
/-- Block 4: residues 143 … 217 (mod 1024). -/
def H4 : Prop := ∀ n : ℕ, 8 ≤ n →
  n % 1024 ∈ ([143, 173, 175, 203, 213, 217] : List ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a087664_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 n hn hmem
  have hOr : n % 1024 = 5 ∨ n % 1024 = 7 ∨ n % 1024 = 13 ∨ n % 1024 = 15 ∨ n % 1024 = 29 ∨ n % 1024 = 31 ∨ n % 1024 = 37 ∨ n % 1024 = 45 ∨ n % 1024 = 47 ∨ n % 1024 = 55 ∨ n % 1024 = 71 ∨ n % 1024 = 75 ∨ n % 1024 = 77 ∨ n % 1024 = 89 ∨ n % 1024 = 103 ∨ n % 1024 = 133 ∨ n % 1024 = 135 ∨ n % 1024 = 141 ∨ n % 1024 = 143 ∨ n % 1024 = 173 ∨ n % 1024 = 175 ∨ n % 1024 = 203 ∨ n % 1024 = 213 ∨ n % 1024 = 217 := by
    simpa [List.mem_cons, List.mem_singleton] using hmem
  rcases hOr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h3 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])

end OMA.R_oeis_a087664_R1_H2_R1_H1_R1
