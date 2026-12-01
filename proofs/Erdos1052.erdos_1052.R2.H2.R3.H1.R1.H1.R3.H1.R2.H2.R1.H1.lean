import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R2_H2_R1

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R2_H2_R1.H1 := by
  intro c a hc ha S b u primes balance q hq odd outside divides
  have hu : u = (1+2^a) * (∏ r ∈ c.primeFactors, (1+r^c.factorization r)) := by
    simpa only [add_comm] using
      OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times ha hc
  rw [← hu] at divides
  have total := dvd_mul_of_dvd_left divides (∏ p ∈ S, (1+p))
  rw [balance] at total
  have two : ¬ q ∣ 2 := fun h => by
    have e := (Nat.dvd_prime Nat.prime_two).mp h
    rcases e with one | eq
    · exact hq.ne_one one
    · obtain ⟨k, hk⟩ := odd
      omega
  have ext : ¬ q ∣ 2*b := by
    intro h
    rcases hq.dvd_mul.mp h with h | h
    · exact two h
    · rcases hq.dvd_mul.mp h with h | h
      · exact two (hq.dvd_of_dvd_pow h)
      · exact outside h
  have sq : Squarefree (∏ p ∈ S, p) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp r hr ne => ?_)
      (fun p hp => (primes p hp).1.squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (primes p hp).1 (primes r hr).1).mpr ne)
  have part := (hq.coprime_pow_of_not_dvd (m := 2) ext).symm.dvd_of_dvd_mul_left total
  exact hq.not_isUnit (sq q (by simpa only [pow_two] using part))
