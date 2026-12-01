import OMAReductions.R_oeis_a377224_R1
import Mathlib

/-!
Reduction of oeis-a377224.R1.H3: split the two residue classes mod 9.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a377224_R1_H3_R1

/-- The class n ≡ 2 (mod 9). -/
def H1 : Prop := ∀ n : ℕ, n % 9 = 2 →
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2

/-- The class n ≡ 5 (mod 9). -/
def H2 : Prop := ∀ n : ℕ, n % 9 = 5 →
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2

theorem main : H1 → H2 → OMA.R_oeis_a377224_R1.H3 := by
  intro h1 h2 n hr
  rcases hr with h | h
  · exact h1 n h
  · exact h2 n h

end OMA.R_oeis_a377224_R1_H3_R1
