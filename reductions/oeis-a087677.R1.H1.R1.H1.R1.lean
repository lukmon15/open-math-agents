import OMAReductions.R_oeis_a087677_R1_H1_R1
import Mathlib

/-!
Reduction of oeis-a087677.R1.H1.R1.H1: split List residues mod 6561 into four blocks.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a087677_R1_H1_R1_H1_R1



/-- Block 1: residues 4 … 5872 (mod 6561). -/
def H1 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 6561 ∈ ([4, 733, 2191, 5107, 13, 742, 2200, 5116, 1492, 2221, 4408, 5866, 769, 3685, 5143, 5872] : List ℕ) →
  ∃ m : ℕ, ((fun x : ℚ => ((n : ℚ)/3)*⌊x⌋)^[m] ((n : ℚ)/3)).den = 1
/-- Block 2: residues 790 … 6028 (mod 6561). -/
def H2 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 6561 ∈ ([790, 1519, 3706, 5164, 124, 1582, 3769, 4498, 922, 1651, 3109, 6025, 196, 2383, 3841, 6028] : List ℕ) →
  ∃ m : ℕ, ((fun x : ℚ => ((n : ℚ)/3)*⌊x⌋)^[m] ((n : ℚ)/3)).den = 1
/-- Block 3: residues 202 … 3919 (mod 6561). -/
def H3 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 6561 ∈ ([202, 1660, 2389, 3847, 976, 2434, 3163, 4621, 256, 985, 2443, 5359, 274, 1732, 2461, 3919] : List ℕ) →
  ∃ m : ℕ, ((fun x : ℚ => ((n : ℚ)/3)*⌊x⌋)^[m] ((n : ℚ)/3)).den = 1
/-- Block 4: residues 277 … 6169 (mod 6561). -/
def H4 : Prop := ∀ n : ℕ, 6 ≤ n →
  n % 6561 ∈ ([277, 2464, 3922, 6109, 1042, 3229, 3958, 6145, 1057, 3973, 5431, 6160, 1066, 3982, 5440, 6169] : List ℕ) →
  ∃ m : ℕ, ((fun x : ℚ => ((n : ℚ)/3)*⌊x⌋)^[m] ((n : ℚ)/3)).den = 1

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a087677_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 n hn hmem
  have hOr : n % 6561 = 4 ∨ n % 6561 = 733 ∨ n % 6561 = 2191 ∨ n % 6561 = 5107 ∨ n % 6561 = 13 ∨ n % 6561 = 742 ∨ n % 6561 = 2200 ∨ n % 6561 = 5116 ∨ n % 6561 = 1492 ∨ n % 6561 = 2221 ∨ n % 6561 = 4408 ∨ n % 6561 = 5866 ∨ n % 6561 = 769 ∨ n % 6561 = 3685 ∨ n % 6561 = 5143 ∨ n % 6561 = 5872 ∨ n % 6561 = 790 ∨ n % 6561 = 1519 ∨ n % 6561 = 3706 ∨ n % 6561 = 5164 ∨ n % 6561 = 124 ∨ n % 6561 = 1582 ∨ n % 6561 = 3769 ∨ n % 6561 = 4498 ∨ n % 6561 = 922 ∨ n % 6561 = 1651 ∨ n % 6561 = 3109 ∨ n % 6561 = 6025 ∨ n % 6561 = 196 ∨ n % 6561 = 2383 ∨ n % 6561 = 3841 ∨ n % 6561 = 6028 ∨ n % 6561 = 202 ∨ n % 6561 = 1660 ∨ n % 6561 = 2389 ∨ n % 6561 = 3847 ∨ n % 6561 = 976 ∨ n % 6561 = 2434 ∨ n % 6561 = 3163 ∨ n % 6561 = 4621 ∨ n % 6561 = 256 ∨ n % 6561 = 985 ∨ n % 6561 = 2443 ∨ n % 6561 = 5359 ∨ n % 6561 = 274 ∨ n % 6561 = 1732 ∨ n % 6561 = 2461 ∨ n % 6561 = 3919 ∨ n % 6561 = 277 ∨ n % 6561 = 2464 ∨ n % 6561 = 3922 ∨ n % 6561 = 6109 ∨ n % 6561 = 1042 ∨ n % 6561 = 3229 ∨ n % 6561 = 3958 ∨ n % 6561 = 6145 ∨ n % 6561 = 1057 ∨ n % 6561 = 3973 ∨ n % 6561 = 5431 ∨ n % 6561 = 6160 ∨ n % 6561 = 1066 ∨ n % 6561 = 3982 ∨ n % 6561 = 5440 ∨ n % 6561 = 6169 := by
    simpa [List.mem_cons, List.mem_singleton] using hmem
  rcases hOr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])
  · exact h4 n hn (by simp [h])

end OMA.R_oeis_a087677_R1_H1_R1_H1_R1
