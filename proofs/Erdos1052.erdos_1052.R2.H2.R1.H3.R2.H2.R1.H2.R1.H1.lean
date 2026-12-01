import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R1_H2_R1
import Mathlib
-- Step Erdos1052.erdos_1052.R2.H2.R1.H3.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R2.H2.R1.H2.R1
-- Credit: @weed1231

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R1_H2_R1.H1 := by
  intro c a S hc ha hS hbal
  have hu0 : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q _ => by positivity
  generalize (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) = u at hbal hu0 ⊢
  have hc0 : c ≠ 0 := by rcases hc with ⟨k, rfl⟩; omega
  have hcodd : ¬ 2 ∣ c := by rcases hc with ⟨k, rfl⟩; omega
  have hb0 : 2 ^ a * c ≠ 0 := mul_ne_zero (pow_ne_zero _ two_ne_zero) hc0
  have hP1 : (∏ p ∈ S, (1 + p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
  have hP : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero
  have hodd : ¬ 2 ∣ ∏ p ∈ S, p := by
    intro h
    obtain ⟨p, hp, h2p⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).1 h
    have e : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hS p hp).1).1 h2p
    subst e
    exact (hS 2 hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
  have hS1 : (∏ p ∈ S, (1 + p)).factorization 2 = ∑ p ∈ S, (1 + p).factorization 2 := by
    rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply]
  have hv := congrArg (fun x => x.factorization 2) hbal
  rw [Nat.factorization_mul hu0 hP1, Nat.factorization_mul (mul_ne_zero two_ne_zero hb0) hP,
    Nat.factorization_mul two_ne_zero hb0, Nat.factorization_mul (pow_ne_zero _ two_ne_zero) hc0] at hv
  simp only [Finsupp.add_apply] at hv
  rw [hS1] at hv
  simp only [Nat.factorization_pow, Finsupp.smul_apply, Nat.prime_two.factorization_self,
    smul_eq_mul, mul_one, Nat.factorization_eq_zero_of_not_dvd hcodd,
    Nat.factorization_eq_zero_of_not_dvd hodd] at hv
  omega
