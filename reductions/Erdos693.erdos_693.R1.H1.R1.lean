import OMAReductions.R_Erdos693_erdos_693_R1

namespace OMA.R_Erdos693_erdos_693_R1_H1_R1

open Filter

/-- Every relevant block in the product grid contains a product from the designated rectangle. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∃ B : ℕ,
    3 ≤ B ∧ B ≤ (Nat.log 3 n) ^ C ∧
    ∀ t : ℕ, (B+1)*(n+1) ≤ B*t → B*t + B ≤ n^2 - 1 →
      ∃ q d : ℕ, 0 < q ∧ q < n ∧ n < d ∧ d ≤ 2*n - 1 ∧ B*t < q*d ∧ q*d ≤ B*t+B

/-- Grid incidence supplies the quotient crossing and yields the real-log width guarantee. -/
def H1 : Prop :=
  (∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∃ B : ℕ,
    3 ≤ B ∧ B ≤ (Nat.log 3 n) ^ C ∧
    ∀ t : ℕ, (B+1)*(n+1) ≤ B*t → B*t + B ≤ n^2 - 1 →
      ∃ q d : ℕ, 0 < q ∧ q < n ∧ n < d ∧ d ≤ 2*n - 1 ∧ B*t < q*d ∧ q*d ≤ B*t+B) →
  ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∃ B : ℕ,
    3 ≤ B ∧ (B : ℝ) ≤ (Real.log n) ^ C ∧
    ∀ m : ℕ, B ∣ m → B < m / (n + 1) → m + B ≤ n^2 - 1 →
      ∃ q : ℕ, 0 < q ∧ q < n ∧
        max n (m / q) < min (2*n - 1) ((m+B)/q)

theorem main : H1 → H2 → OMA.R_Erdos693_erdos_693_R1.H1 := fun h1 h2 => h1 h2

end OMA.R_Erdos693_erdos_693_R1_H1_R1
