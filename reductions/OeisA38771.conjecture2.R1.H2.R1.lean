import OMAReductions.R_OeisA38771_conjecture2_R1

/-! Below the cube of the next prime, a composite shift giving a prime
after the primorial must have exactly two prime factors. Compare the
number of prime translates with the number having a prime shift. -/

namespace OMA.R_OeisA38771_conjecture2_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 133 < n →
  let p := Nat.nth Nat.Prime n
  let Q := ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i
  3*p^2 < 4*((Finset.Ico (p^2) (p^3)).filter (fun c => (Q+c).Prime)).card

def H2 : Prop := ∀ n : ℕ, 133 < n →
  let p := Nat.nth Nat.Prime n
  let Q := ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i
  4*((Finset.Ico (p^2) (p^3)).filter (fun c => (Q+c).Prime ∧ c.Prime)).card ≤ 3*p^2

lemma rough_shift {n c q : ℕ} (hc0 : 0<c) (hq : q.Prime) (hd : q ∣ c)
    (hs : ((∏ i ∈ Finset.range n, Nat.nth Nat.Prime i)+c).Prime) :
    Nat.nth Nat.Prime n ≤ q := by
  let Q := ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i
  have hQ : 0 < Q := Finset.prod_pos fun i _ => (Nat.prime_nth_prime i).pos
  change (Q+c).Prime at hs
  by_contra! h
  obtain ⟨j,hj⟩ := Nat.subset_range_nth (p := Nat.Prime) hq
  have hjn : j < n := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp (hj.symm ▸ h)
  have hqQ : q ∣ Q := hj ▸ Finset.dvd_prod_of_mem (Nat.nth Nat.Prime)
    (Finset.mem_range.mpr hjn)
  have hdiv := dvd_add hqQ hd
  have eq := (Nat.dvd_prime hs).mp hdiv
  have hq1 := hq.one_lt
  have hle := Nat.le_of_dvd hQ hqQ
  omega

lemma semiprime_of_rough {c p : ℕ} (hc : 1<c) (hcomp : ¬ c.Prime) (hlt : c < p^3)
    (hr : ∀ q, q.Prime → q ∣ c → p ≤ q) : c.IsSemiprime := by
  let r := c.minFac
  have hrp : r.Prime := Nat.minFac_prime (by omega)
  obtain ⟨d,hd⟩ := Nat.minFac_dvd c
  change c=r*d at hd
  have hrd : r ∣ c := ⟨d,hd⟩
  have hdd : d ∣ c := hd ▸ dvd_mul_left d r
  have hpr := hr r hrp hrd
  have hd2 : 1 < d := by
    by_contra! h
    interval_cases d <;> simp_all
  have hpD : d.Prime := by
    by_contra hnd
    have hs := Nat.minFac_prime (show d ≠ 1 by omega)
    have hps := hr _ hs (dvd_trans (Nat.minFac_dvd d) hdd)
    have hs2 := Nat.minFac_sq_le_self (by omega : 0 < d) hnd
    have low : p^3 ≤ r*d := by
      calc p^3 = p * p^2 := by ring
           _ ≤ r*d := Nat.mul_le_mul hpr ((Nat.pow_le_pow_left hps 2).trans hs2)
    omega
  exact hd ▸ hrp.mul_isAlmostPrime_two hpD

theorem main : H1 → H2 → OMA.R_OeisA38771_conjecture2_R1.H2 := by
  intro lower upper n hn
  let p := Nat.nth Nat.Prime n
  let Q := ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i
  let I := Finset.Ico (p^2) (p^3)
  let S := I.filter (fun c => (Q+c).Prime)
  let T := I.filter (fun c => (Q+c).Prime ∧ c.Prime)
  have hl : 3*p^2 < 4*S.card := lower n hn
  have hu : 4*T.card ≤ 3*p^2 := upper n hn
  obtain ⟨c,hc,ht⟩ := Finset.not_subset.mp
    (show ¬ S ⊆ T from fun h => by have := Finset.card_le_card h; omega)
  obtain ⟨hi,hprime⟩ := Finset.mem_filter.mp hc
  have hc' : ¬ c.Prime := fun h => ht (Finset.mem_filter.mpr ⟨hi,hprime,h⟩)
  obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hi
  have hp : 2 ≤ p := (Nat.prime_nth_prime n).two_le
  let D : Set ℕ := {x | (1<x ∧ ¬ x.Prime) ∧ (Q+x).Prime}
  have hm : c ∈ D := ⟨⟨by nlinarith,hc'⟩,hprime⟩
  have hd := Nat.sInf_mem (show D.Nonempty from ⟨c,hm⟩)
  have hbound := Nat.sInf_le hm
  change (sInf D).IsSemiprime
  exact semiprime_of_rough hd.1.1 hd.1.2 (lt_of_le_of_lt hbound hhi)
    (fun q hq hdiv => rough_shift (lt_trans Nat.zero_lt_one hd.1.1) hq hdiv hd.2)

end OMA.R_OeisA38771_conjecture2_R1_H2_R1
