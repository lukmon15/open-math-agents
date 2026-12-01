import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R2

/- One interval graph excludes all sufficiently high pure binary levels.
The reduction does not split prime and composite Fermat seeds.
The finite graph hypothesis is identical to the previously checked universal
interval exclusion, while H1 packages the accepted component normalization. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R2_H3_R2
open scoped BigOperators

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 → 2 ^ 40 ∣ padicValNat 2 n →
    2 ^ 127 < padicValNat 2 n →
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ q ∈ P,
        c ∣ p + 1 → c ∣ q + 1 → p = q) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
      (¬ 3 ^ 5 ∣ ∏ p ∈ P, (p + 1)) ∧
      ((243 / 128 : ℚ) / (1 + 1 / (2 : ℚ) ^ 128) ≤
        ∏ p ∈ P, (1 + 1 / (p : ℚ))) ∧
      (∏ p ∈ P, (1 + 1 / (p : ℚ))) < 243 / 128

def H2 : Prop :=
  ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) →
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ q ∈ P,
      c ∣ p + 1 → c ∣ q + 1 → p = q) →
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1) →
    (¬ 3 ^ 5 ∣ ∏ p ∈ P, (p + 1)) →
    (243 / 128 : ℚ) / (1 + 1 / (2 : ℚ) ^ 128) ≤
      (∏ p ∈ P, (1 + 1 / (p : ℚ))) →
    (∏ p ∈ P, (1 + 1 / (p : ℚ))) < 243 / 128 → False

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R2.H3 := by
  intro normalize exclude
  refine ⟨2 ^ 127, ?_⟩
  intro n hn hsole hseven hdiv
  by_contra! hlarge
  obtain ⟨P, hP, s1, s3, s6, led, lower, upper⟩ :=
    normalize n hn hsole hseven hdiv hlarge
  exact exclude P hP s1 s3 s6 led lower upper

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R2_H3_R2
