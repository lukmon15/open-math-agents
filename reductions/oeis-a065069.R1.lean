import OMAStatements.S_oeis_a065069

namespace OMA.R_oeis_a065069_R1

/-- Squarefulness of the Fibonacci number at each of the proposed indices. -/
def H1 : Prop :=
  ∀ n ∈ ({6, 25, 56, 91, 110, 153, 406, 703, 752, 820,
      915, 979, 1431, 1892, 2147, 2701, 2943, 3029, 3422, 4378,
      4556, 4753, 4970, 5513, 6394, 7868, 8841, 9453, 10712, 12403,
      13508, 13546, 15051, 16256, 17030, 17267, 18023, 18721, 19503, 20827,
      21206} : Finset ℕ), ¬ Squarefree (Nat.fib n)

/-- Every proper divisor of a proposed index has squarefree Fibonacci number. -/
def H2 : Prop :=
  ∀ n ∈ ({6, 25, 56, 91, 110, 153, 406, 703, 752, 820,
      915, 979, 1431, 1892, 2147, 2701, 2943, 3029, 3422, 4378,
      4556, 4753, 4970, 5513, 6394, 7868, 8841, 9453, 10712, 12403,
      13508, 13546, 15051, 16256, 17030, 17267, 18023, 18721, 19503, 20827,
      21206} : Finset ℕ),
    ∀ k : ℕ, k ∣ n → k ≠ n → Squarefree (Nat.fib k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a065069.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, h2 n hn⟩

end OMA.R_oeis_a065069_R1
