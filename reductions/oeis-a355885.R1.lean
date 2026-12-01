import OMAStatements.S_oeis_a355885

namespace OMA.R_oeis_a355885_R1
open OMA.S_oeis_a355885

/-- A single simultaneous witness is enough: the least witnesses then stabilize. -/
def H1 : Prop := (∃ k : ℕ, ∀ n : ℕ, Good n k) →
  ∃ K N : ℕ, ∀ n : ℕ, N ≤ n → a n = K

/-- An odd offset which works for every positive exponent. -/
def H2 : Prop := ∃ k : ℕ, Odd k ∧ ∀ m : ℕ, 1 ≤ m → IsDePolignac (k+2^m)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a355885.main := by
  intro h1 h2
  obtain ⟨k,hodd,hall⟩ := h2
  have hg (n : ℕ) : Good n k := ⟨hodd, fun m hm _ => hall m hm⟩
  exact ⟨fun n _ => ⟨k,hg n⟩, h1 ⟨k,hg⟩⟩

end OMA.R_oeis_a355885_R1
