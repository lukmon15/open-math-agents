import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R3

/-! Cover the primes congruent to one modulo three by increasing divisibility chains. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R3_H1_R2

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      4 ∣ a →
      ((2 ^ a + 1).primeFactors.filter (fun p => p % 3 = 2)).Nonempty →
      ((2 ^ a + 1).primeFactors.filter (fun p => p % 3 = 2)).card ≤
        c.primeFactors.card + c.factorization 3 + 1 →
      let U := S.filter (fun p => p % 3 = 1)
      (U.filter (fun p => ∀ r ∈ U, ¬ r ∣ p + 1)).card ≤ K

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      4 ∣ a →
      ((2 ^ a + 1).primeFactors.filter (fun p => p % 3 = 2)).Nonempty →
      ((2 ^ a + 1).primeFactors.filter (fun p => p % 3 = 2)).card ≤
        c.primeFactors.card + c.factorization 3 + 1 →
      let U := S.filter (fun p => p % 3 = 1)
      ∀ L : List ℕ, (∀ p ∈ L, p ∈ U) →
        L.IsChain (fun r p => r < p ∧ r ∣ p + 1) → L.length ≤ K

/- Select one smaller divisor at each vertex that has one. The product identity
makes each selected divisor available to at most one successor. -/
def H3 : Prop :=
  ∀ (b u : ℕ) (S U : Finset ℕ), 0 < b → U ⊆ S →
    (∀ p ∈ S, 3 ≤ p ∧ p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
    let roots := U.filter (fun p => ∀ r ∈ U, ¬ r ∣ p + 1)
    ∃ paths : ℕ → List ℕ,
      U ⊆ roots.biUnion (fun r => (paths r).toFinset) ∧
      ∀ r ∈ roots, (∀ p ∈ paths r, p ∈ U) ∧
        (paths r).IsChain (fun q p => q < p ∧ q ∣ p + 1)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R3.H1 := by
  intro rootsBound lengthBound cover c hc hpow
  obtain ⟨B, hB⟩ := rootsBound c hc hpow
  obtain ⟨D, hD⟩ := lengthBound c hc hpow
  refine ⟨B * D, ?_⟩
  intro a S b u ha hs hsub hp E hfour hne hseed
  let U := S.filter (fun p => p % 3 = 1)
  let roots := U.filter (fun p => ∀ r ∈ U, ¬ r ∣ p + 1)
  have bound : roots.card ≤ B := hB a S ha hs hsub hp E hfour hne hseed
  have hb : 0 < b := Nat.mul_pos (pow_pos (by decide) _) hc.pos
  obtain ⟨paths, hcover, hpaths⟩ := cover b u S U hb (Finset.filter_subset _ _)
    (fun p h => ⟨(Finset.mem_Icc.mp (hsub h)).1, hp p h⟩) E
  calc
    U.card ≤ _ := Finset.card_le_card hcover
    _ ≤ ∑ r ∈ roots, (paths r).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ roots, D := by
      apply Finset.sum_le_sum
      intro r hr
      exact (List.toFinset_card_le _).trans
        (hD a S ha hs hsub hp E hfour hne hseed (paths r) (hpaths r hr).1 (hpaths r hr).2)
    _ = roots.card * D := by simp
    _ ≤ B * D := Nat.mul_le_mul_right _ bound

end OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R3_H1_R2
