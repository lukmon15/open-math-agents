import OMAReductions.R_oeis_a087664_R1_H2_R1
import Mathlib

/-!
Reduction of oeis-a087664.R1.H2.R1.H4: split List residues mod 1024 into four blocks.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a087664_R1_H2_R1_H4_R1

open OMA.S_oeis_a087664

/-- Block 1: residues 749 … 805 (mod 1024). -/
def H1 : Prop := ∀ n : ℕ, 8 ≤ n →
  n % 1024 ∈ ([749, 775, 781, 797, 799, 805] : List ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)
/-- Block 2: residues 807 … 843 (mod 1024). -/
def H2 : Prop := ∀ n : ℕ, 8 ≤ n →
  n % 1024 ∈ ([807, 813, 815, 823, 837, 843] : List ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)
/-- Block 3: residues 847 … 933 (mod 1024). -/
def H3 : Prop := ∀ n : ℕ, 8 ≤ n →
  n % 1024 ∈ ([847, 857, 869, 871, 909, 933] : List ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)
/-- Block 4: residues 943 … 1007 (mod 1024). -/
def H4 : Prop := ∀ n : ℕ, 8 ≤ n →
  n % 1024 ∈ ([943, 971, 981, 985, 999, 1007] : List ℕ) →
  ∃ k : ℕ, ∃ m : ℤ, b n k = (m : ℚ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a087664_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 n hn hmem
  have hOr : n % 1024 = 749 ∨ n % 1024 = 775 ∨ n % 1024 = 781 ∨ n % 1024 = 797 ∨ n % 1024 = 799 ∨ n % 1024 = 805 ∨ n % 1024 = 807 ∨ n % 1024 = 813 ∨ n % 1024 = 815 ∨ n % 1024 = 823 ∨ n % 1024 = 837 ∨ n % 1024 = 843 ∨ n % 1024 = 847 ∨ n % 1024 = 857 ∨ n % 1024 = 869 ∨ n % 1024 = 871 ∨ n % 1024 = 909 ∨ n % 1024 = 933 ∨ n % 1024 = 943 ∨ n % 1024 = 971 ∨ n % 1024 = 981 ∨ n % 1024 = 985 ∨ n % 1024 = 999 ∨ n % 1024 = 1007 := by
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

end OMA.R_oeis_a087664_R1_H2_R1_H4_R1
