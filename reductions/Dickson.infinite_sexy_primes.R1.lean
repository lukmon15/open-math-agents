import FormalConjectures.Wikipedia.Dickson

-- Reduction of the fixed difference six problem. Credit: @Ed721.
-- The cutoff z = (2X+6)^(2/9) makes five surviving factors impossible.
-- Factor counts include multiplicity. All three bounds use the same dyadic interval.
namespace OMA.R_Dickson_infinite_sexy_primes_R1

-- Lower bound for the ordinary sifted count.
def H1 : Prop :=
  ∃ B : ℕ, ∀ X : ℕ, B ≤ X →
    let pool := (Finset.Ioc X (2 * X)).filter fun p =>
      p.Prime ∧ (2 * X + 6) ^ 2 < (p + 6).minFac ^ 9 ∧ (p + 6).primeFactorsList.length ≤ 4
    let scale := (X : ℝ) / (Real.log (X : ℝ)) ^ 2
    9 * scale < 4 * (pool.card : ℝ)

-- Upper bound for the sum of Liouville signs on the sifted set.
def H2 : Prop :=
  ∃ B : ℕ, ∀ X : ℕ, B ≤ X →
    let pool := (Finset.Ioc X (2 * X)).filter fun p =>
      p.Prime ∧ (2 * X + 6) ^ 2 < (p + 6).minFac ^ 9 ∧ (p + 6).primeFactorsList.length ≤ 4
    let scale := (X : ℝ) / (Real.log (X : ℝ)) ^ 2
    let oddFactors := pool.filter fun p => (p + 6).primeFactorsList.length % 2 = 1
    4 * ((pool.card : ℝ) - 2 * (oddFactors.card : ℝ)) ≤ scale

-- Upper bound for shifted products of three rough primes.
def H3 : Prop :=
  ∃ B : ℕ, ∀ X : ℕ, B ≤ X →
    let pool := (Finset.Ioc X (2 * X)).filter fun p =>
      p.Prime ∧ (2 * X + 6) ^ 2 < (p + 6).minFac ^ 9 ∧ (p + 6).primeFactorsList.length ≤ 4
    let scale := (X : ℝ) / (Real.log (X : ℝ)) ^ 2
    let triples := pool.filter fun p => (p + 6).primeFactorsList.length = 3
    (triples.card : ℝ) ≤ scale

lemma prime_of_one_factor {n : ℕ} (hn : n ≠ 0) (h : n.primeFactorsList.length = 1) :
    n.Prime := by
  obtain ⟨q, hq⟩ := List.length_eq_one_iff.mp h
  have hp : q.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by simp [hq])
  have heq : q = n := by simpa [hq] using (Nat.prod_primeFactorsList hn)
  exact heq ▸ hp

theorem main : H1 → H2 → H3 → type_of% @Dickson.infinite_sexy_primes := by
  rintro ⟨b₁, h₁⟩ ⟨b₂, h₂⟩ ⟨b₃, h₃⟩
  apply Set.infinite_coe_iff.mpr
  apply Set.infinite_iff_exists_gt.mpr
  intro bound
  let X := bound + b₁ + b₂ + b₃
  let pool := (Finset.Ioc X (2 * X)).filter fun p =>
      p.Prime ∧ (2 * X + 6) ^ 2 < (p + 6).minFac ^ 9 ∧ (p + 6).primeFactorsList.length ≤ 4
  let scale := (X : ℝ) / (Real.log (X : ℝ)) ^ 2
  let oddFactors := pool.filter fun p => (p + 6).primeFactorsList.length % 2 = 1
  let triples := pool.filter fun p => (p + 6).primeFactorsList.length = 3
  have htotal : 9 * scale < 4 * (pool.card : ℝ) := h₁ X (by dsimp [X]; omega)
  have hsign : 4 * ((pool.card : ℝ) - 2 * (oddFactors.card : ℝ)) ≤ scale :=
    h₂ X (by dsimp [X]; omega)
  have hthree : (triples.card : ℝ) ≤ scale := h₃ X (by dsimp [X]; omega)
  by_contra hnone
  have hsub : oddFactors ⊆ triples := by
    intro p hp
    obtain ⟨hpool, hodd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hI, hprime, _, hlen⟩ := Finset.mem_filter.mp hpool
    have hgt : bound < p := lt_of_le_of_lt (by dsimp [X]; omega : bound ≤ X)
      (Finset.mem_Ioc.mp hI).1
    have hnot : (p + 6).primeFactorsList.length ≠ 1 := by
      intro hone
      exact hnone ⟨p, ⟨Nat.prime_iff.mp hprime,
        Nat.prime_iff.mp (prime_of_one_factor (by omega) hone)⟩, hgt⟩
    exact Finset.mem_filter.mpr ⟨hpool, by omega⟩
  have hcard : (oddFactors.card : ℝ) ≤ (triples.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  linarith

end OMA.R_Dickson_infinite_sexy_primes_R1
