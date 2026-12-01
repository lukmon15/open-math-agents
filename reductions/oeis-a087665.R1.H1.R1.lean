import OMAReductions.R_oeis_a087665_R1
import Mathlib

/-!
Reduction of oeis-a087665.R1.H1: split Finset residues mod 1024 into four blocks.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a087665_R1_H1_R1

open OMA.S_oeis_a087665

/-- Block 1: residues 5 … 213 (mod 1024). -/
def H1 : Prop := ∀ n : ℕ, 8 ≤ n →
  n % 1024 ∈ ({5, 13, 29, 37, 45, 77, 133, 141, 173, 213} : Finset ℕ) →
  ∃ k : ℕ, (b n k).den = 1
/-- Block 2: residues 237 … 397 (mod 1024). -/
def H2 : Prop := ∀ n : ℕ, 8 ≤ n →
  n % 1024 ∈ ({237, 261, 269, 285, 293, 301, 325, 357, 389, 397} : Finset ℕ) →
  ∃ k : ℕ, (b n k).den = 1
/-- Block 3: residues 421 … 725 (mod 1024). -/
def H3 : Prop := ∀ n : ℕ, 8 ≤ n →
  n % 1024 ∈ ({421, 429, 469, 517, 541, 589, 645, 677, 685, 725} : Finset ℕ) →
  ∃ k : ℕ, (b n k).den = 1
/-- Block 4: residues 749 … 981 (mod 1024). -/
def H4 : Prop := ∀ n : ℕ, 8 ≤ n →
  n % 1024 ∈ ({749, 781, 797, 805, 813, 837, 869, 909, 933, 981} : Finset ℕ) →
  ∃ k : ℕ, (b n k).den = 1

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a087665_R1.H1 := by
  intro h1 h2 h3 h4 n hn hmem
  have hOr : n % 1024 = 5 ∨ n % 1024 = 13 ∨ n % 1024 = 29 ∨ n % 1024 = 37 ∨ n % 1024 = 45 ∨ n % 1024 = 77 ∨ n % 1024 = 133 ∨ n % 1024 = 141 ∨ n % 1024 = 173 ∨ n % 1024 = 213 ∨ n % 1024 = 237 ∨ n % 1024 = 261 ∨ n % 1024 = 269 ∨ n % 1024 = 285 ∨ n % 1024 = 293 ∨ n % 1024 = 301 ∨ n % 1024 = 325 ∨ n % 1024 = 357 ∨ n % 1024 = 389 ∨ n % 1024 = 397 ∨ n % 1024 = 421 ∨ n % 1024 = 429 ∨ n % 1024 = 469 ∨ n % 1024 = 517 ∨ n % 1024 = 541 ∨ n % 1024 = 589 ∨ n % 1024 = 645 ∨ n % 1024 = 677 ∨ n % 1024 = 685 ∨ n % 1024 = 725 ∨ n % 1024 = 749 ∨ n % 1024 = 781 ∨ n % 1024 = 797 ∨ n % 1024 = 805 ∨ n % 1024 = 813 ∨ n % 1024 = 837 ∨ n % 1024 = 869 ∨ n % 1024 = 909 ∨ n % 1024 = 933 ∨ n % 1024 = 981 := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
  rcases hOr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

end OMA.R_oeis_a087665_R1_H1_R1
