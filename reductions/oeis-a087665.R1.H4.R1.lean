import OMAReductions.R_oeis_a087665_R1
import Mathlib

/-!
Reduction of oeis-a087665.R1.H4: split Finset residues mod 1024 into four blocks.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a087665_R1_H4_R1

open OMA.S_oeis_a087665

/-- Block 1: residues 7 … 203 (mod 1024). -/
def H1 : Prop := ∀ n : ℕ, 8 ≤ n →
  n % 1024 ∈ ({7, 15, 31, 47, 55, 71, 75, 103, 135, 143, 175, 203} : Finset ℕ) →
  ∃ k : ℕ, (b n k).den = 1
/-- Block 2: residues 271 … 495 (mod 1024). -/
def H2 : Prop := ∀ n : ℕ, 8 ≤ n →
  n % 1024 ∈ ({271, 287, 295, 311, 331, 335, 391, 399, 431, 459, 487, 495} : Finset ℕ) →
  ∃ k : ℕ, (b n k).den = 1
/-- Block 3: residues 519 … 743 (mod 1024). -/
def H3 : Prop := ∀ n : ℕ, 8 ≤ n →
  n % 1024 ∈ ({519, 527, 543, 559, 567, 583, 587, 615, 647, 655, 715, 743} : Finset ℕ) →
  ∃ k : ℕ, (b n k).den = 1
/-- Block 4: residues 775 … 1007 (mod 1024). -/
def H4 : Prop := ∀ n : ℕ, 8 ≤ n →
  n % 1024 ∈ ({775, 799, 807, 815, 823, 843, 847, 871, 943, 971, 999, 1007} : Finset ℕ) →
  ∃ k : ℕ, (b n k).den = 1

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a087665_R1.H4 := by
  intro h1 h2 h3 h4 n hn hmem
  have hOr : n % 1024 = 7 ∨ n % 1024 = 15 ∨ n % 1024 = 31 ∨ n % 1024 = 47 ∨ n % 1024 = 55 ∨ n % 1024 = 71 ∨ n % 1024 = 75 ∨ n % 1024 = 103 ∨ n % 1024 = 135 ∨ n % 1024 = 143 ∨ n % 1024 = 175 ∨ n % 1024 = 203 ∨ n % 1024 = 271 ∨ n % 1024 = 287 ∨ n % 1024 = 295 ∨ n % 1024 = 311 ∨ n % 1024 = 331 ∨ n % 1024 = 335 ∨ n % 1024 = 391 ∨ n % 1024 = 399 ∨ n % 1024 = 431 ∨ n % 1024 = 459 ∨ n % 1024 = 487 ∨ n % 1024 = 495 ∨ n % 1024 = 519 ∨ n % 1024 = 527 ∨ n % 1024 = 543 ∨ n % 1024 = 559 ∨ n % 1024 = 567 ∨ n % 1024 = 583 ∨ n % 1024 = 587 ∨ n % 1024 = 615 ∨ n % 1024 = 647 ∨ n % 1024 = 655 ∨ n % 1024 = 715 ∨ n % 1024 = 743 ∨ n % 1024 = 775 ∨ n % 1024 = 799 ∨ n % 1024 = 807 ∨ n % 1024 = 815 ∨ n % 1024 = 823 ∨ n % 1024 = 843 ∨ n % 1024 = 847 ∨ n % 1024 = 871 ∨ n % 1024 = 943 ∨ n % 1024 = 971 ∨ n % 1024 = 999 ∨ n % 1024 = 1007 := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
  rcases hOr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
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
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])

end OMA.R_oeis_a087665_R1_H4_R1
