import OMAStatements.S_oeis_a331564

namespace OMA.R_oeis_a331564_R1

open OMA.S_oeis_a331564
open scoped Classical

-- First find a twin candidate for which both product neighbours survive trial
-- division up to half the centre.
def H1 : Prop := ∀ m : ℕ, 6 ≤ m → IsTwinAverage m → m ≠ 108 →
  ∃ p < m, IsTwinPrime p ∧ m / 2 < (m * p - 1).minFac ∧ m / 2 < (m * p + 1).minFac

-- A uniform bound on losses to products of two primes in a short range.
-- It also applies when the sieve is empty, in which case both counts vanish.
def H2 : Prop := ∃ K : ℕ, ∀ m : ℕ, 6 ≤ m → IsTwinAverage m → m ≠ 108 →
  let sifted := (Finset.range m).filter fun p =>
    IsTwinPrime p ∧ m / 2 < (m * p - 1).minFac ∧ m / 2 < (m * p + 1).minFac
  let losses := sifted.filter fun p => ∃ q r : ℕ,
    q.Prime ∧ r.Prime ∧ m / 2 < q ∧ q ≤ r ∧ r < 2 * m ∧
    (m * p - 1 = q * r ∨ m * p + 1 = q * r)
  (K + 1) * losses.card ≤ K * sifted.card

lemma rough_composite_factors {m n : ℕ} (hm : 6 ≤ m) (hn : 2 ≤ n)
    (hmax : n ≤ m * m) (hcomp : ¬ n.Prime)
    (hrough : ∀ q, q.Prime → q ∣ n → m / 2 < q) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ m / 2 < q ∧ q ≤ r ∧ r < 2 * m ∧ n = q * r := by
  let q := n.minFac
  let r := n / q
  have hq : q.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have hd : q ∣ n := Nat.minFac_dvd n
  have hqr : q ≤ r := Nat.minFac_le_div (by omega) hcomp
  have hprod : n = q * r := (Nat.mul_div_cancel' hd).symm
  have hhalf := hrough q hq hd
  have hdouble : m < 2 * q := by omega
  have hlt : r < 2 * m := by
    by_contra! bad
    have hl := Nat.mul_le_mul_left q bad
    have hh := Nat.mul_lt_mul_of_pos_right hdouble (by omega : 0 < m)
    nlinarith
  have hr : r.Prime := by
    by_contra hnprime
    have hq2 := hq.two_le
    have hrd : r ∣ n := ⟨q, by rw [hprod, Nat.mul_comm q r]⟩
    have hrf := Nat.minFac_prime (by omega : r ≠ 1)
    have hra := hrough r.minFac hrf ((Nat.minFac_dvd r).trans hrd)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < r) hnprime
    have hrDouble : m < 2 * r.minFac := by omega
    have h4 : 4 ≤ r.minFac := by omega
    have hp := Nat.mul_le_mul_right r.minFac h4
    nlinarith
  exact ⟨q, r, hq, hr, hhalf, hqr, hlt, hprod⟩

lemma twin_product_size {m p n : ℕ} (hp : 2 ≤ p) (hlt : p < m)
    (hn : n = m * p - 1 ∨ n = m * p + 1) :
    2 ≤ n ∧ n ≤ m * m := by
  have hlow := Nat.mul_le_mul_left m hp
  have hhigh := Nat.mul_le_mul_left m (show p + 1 ≤ m by omega)
  rw [Nat.mul_add, Nat.mul_one] at hhigh
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a331564.main := by
  classical
  intro hsieve hbound m hcenter h108
  by_cases hm : 6 ≤ m
  · let sifted := (Finset.range m).filter fun p =>
      IsTwinPrime p ∧ m / 2 < (m * p - 1).minFac ∧ m / 2 < (m * p + 1).minFac
    let losses := sifted.filter fun p => ∃ q r : ℕ,
      q.Prime ∧ r.Prime ∧ m / 2 < q ∧ q ≤ r ∧ r < 2 * m ∧
      (m * p - 1 = q * r ∨ m * p + 1 = q * r)
    obtain ⟨K, hK⟩ := hbound
    have hcount : (K + 1) * losses.card ≤ K * sifted.card := hK m hm hcenter h108
    obtain ⟨p, hpm, ht, hminus, hplus⟩ := hsieve m hm hcenter h108
    have hmem : p ∈ sifted := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hpm, ht, hminus, hplus⟩
    have hpos := Finset.card_pos.mpr (show sifted.Nonempty from ⟨p, hmem⟩)
    by_contra none
    have hsub : sifted ⊆ losses := by
      intro t ht
      obtain ⟨htm, htw, hlo, hhi⟩ := Finset.mem_filter.mp ht
      have hlt : t < m := Finset.mem_range.mp htm
      have htwo := htw.1.two_le
      have fail : ¬ ((m * t - 1).Prime ∧ (m * t + 1).Prime) := by
        intro both
        exact none ⟨t, htw, hlt, by simpa only [IsTwinAverage, Nat.mul_comm t m] using both⟩
      apply Finset.mem_filter.mpr
      refine ⟨ht, ?_⟩
      by_cases left : (m * t - 1).Prime
      · have right : ¬ (m * t + 1).Prime := fun hr => fail ⟨left, hr⟩
        obtain ⟨lb, ub⟩ := twin_product_size htwo hlt (Or.inr rfl : m * t + 1 = m * t - 1 ∨ _)
        obtain ⟨q, r, hq, hr, small, leqr, large, eq⟩ :=
          rough_composite_factors hm lb ub right
            (fun d hd hdv => hhi.trans_le (Nat.minFac_le_of_dvd hd.two_le hdv))
        exact ⟨q, r, hq, hr, small, leqr, large, Or.inr eq⟩
      · obtain ⟨lb, ub⟩ := twin_product_size htwo hlt (Or.inl rfl : m * t - 1 = m * t - 1 ∨ _)
        obtain ⟨q, r, hq, hr, small, leqr, large, eq⟩ :=
          rough_composite_factors hm lb ub left
            (fun d hd hdv => hlo.trans_le (Nat.minFac_le_of_dvd hd.two_le hdv))
        exact ⟨q, r, hq, hr, small, leqr, large, Or.inl eq⟩
    have contra := (Nat.mul_le_mul_left (K + 1) (Finset.card_le_card hsub)).trans hcount
    rw [Nat.add_mul, Nat.one_mul] at contra
    omega
  · have h4 : m = 4 := by
      unfold IsTwinAverage at hcenter
      interval_cases m <;> norm_num at *
    subst m
    exact ⟨3, by norm_num [IsTwinPrime, IsTwinAverage]⟩

end OMA.R_oeis_a331564_R1
