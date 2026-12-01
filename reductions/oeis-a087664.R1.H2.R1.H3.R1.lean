import OMAReductions.R_oeis_a087664_R1_H2_R1
import Mathlib

/-!
Reduction of oeis-a087664.R1.H2.R1.H3: split List residues mod 1024 into four blocks.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a087664_R1_H2_R1_H3_R1

open OMA.S_oeis_a087664

/-- Block 1: residues 473 … 527 (mod 1024). -/
def H1 : Prop := ∀ n : ℕ, 8 ≤ n →
  n % 1024 ∈ ([473, 487, 495, 517, 519, 527] : List ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)
/-- Block 2: residues 541 … 587 (mod 1024). -/
def H2 : Prop := ∀ n : ℕ, 8 ≤ n →
  n % 1024 ∈ ([541, 543, 559, 567, 583, 587] : List ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)
/-- Block 3: residues 589 … 655 (mod 1024). -/
def H3 : Prop := ∀ n : ℕ, 8 ≤ n →
  n % 1024 ∈ ([589, 601, 615, 645, 647, 655] : List ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)
/-- Block 4: residues 677 … 743 (mod 1024). -/
def H4 : Prop := ∀ n : ℕ, 8 ≤ n →
  n % 1024 ∈ ([677, 685, 715, 725, 729, 743] : List ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a087664_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 n hn hmem
  have hOr : n % 1024 = 473 ∨ n % 1024 = 487 ∨ n % 1024 = 495 ∨ n % 1024 = 517 ∨ n % 1024 = 519 ∨ n % 1024 = 527 ∨ n % 1024 = 541 ∨ n % 1024 = 543 ∨ n % 1024 = 559 ∨ n % 1024 = 567 ∨ n % 1024 = 583 ∨ n % 1024 = 587 ∨ n % 1024 = 589 ∨ n % 1024 = 601 ∨ n % 1024 = 615 ∨ n % 1024 = 645 ∨ n % 1024 = 647 ∨ n % 1024 = 655 ∨ n % 1024 = 677 ∨ n % 1024 = 685 ∨ n % 1024 = 715 ∨ n % 1024 = 725 ∨ n % 1024 = 729 ∨ n % 1024 = 743 := by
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

end OMA.R_oeis_a087664_R1_H2_R1_H3_R1
