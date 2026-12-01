import OMAReductions.R_oeis_a087666_R1
import Mathlib

/-!
Reduction of oeis-a087666.R1.H2: split the four residue classes mod 27.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a087666_R1_H2_R1

open OMA.S_oeis_a087666

/-- The class n ≡ 5 (mod 27). -/
def H1 : Prop := ∀ n : ℕ, 6 ≤ n → n % 27 = 5 → ∃ k : ℕ, (b n k).den = 1

/-- The class n ≡ 8 (mod 27). -/
def H2 : Prop := ∀ n : ℕ, 6 ≤ n → n % 27 = 8 → ∃ k : ℕ, (b n k).den = 1

/-- The class n ≡ 17 (mod 27). -/
def H3 : Prop := ∀ n : ℕ, 6 ≤ n → n % 27 = 17 → ∃ k : ℕ, (b n k).den = 1

/-- The class n ≡ 23 (mod 27). -/
def H4 : Prop := ∀ n : ℕ, 6 ≤ n → n % 27 = 23 → ∃ k : ℕ, (b n k).den = 1

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a087666_R1.H2 := by
  intro h1 h2 h3 h4 n hn hr
  rcases hr with h | h | h | h
  · exact h1 n hn h
  · exact h2 n hn h
  · exact h3 n hn h
  · exact h4 n hn h

end OMA.R_oeis_a087666_R1_H2_R1
