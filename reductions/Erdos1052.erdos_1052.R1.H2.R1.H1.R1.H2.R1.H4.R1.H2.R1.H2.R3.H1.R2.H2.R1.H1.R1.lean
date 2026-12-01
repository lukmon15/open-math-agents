import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2_H2_R1

/-!
# Primitive prime labels for the binary successor

For every positive prime power `q^j` in half of the binary exponent, the
binary successor has a simple prime divisor whose order for `-4` is exactly
`q^j`. Distinct orders force distinct primes. The parent's exclusions for
simple primes and the square root of `-1` force the prime to be one modulo
`12*q^j`. The first step constructs each primitive prime in its own layer;
the second retains these labels in the original exponent-bound question.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2_H2_R1_H1_R1
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
private theorem from_order {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11) (ha : padicValNat 2 n % 4=2) (no13 : ¬13∣n)
    (hq : q.Prime) (qbig : 131≤q) (i : ℕ) (divides : q^(i+1) ∣ padicValNat 2 n / 2)
    {p : ℕ} (hp : p.Prime) (smallSeed : p ∣ 4^(q^(i+1))+1) (exactOrder : orderOf (-4:ZMod p)=q^(i+1)) :
    p ∣ 2^padicValNat 2 n + 1 ∧ p∣n ∧ n.factorization p=1 ∧ 12*q^(i+1) ∣ p-1 := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  have qodd := hq.odd_of_ne_two (by omega)
  have qp : 0 < q^(i+1) := pow_pos hq.pos _
  have nonzero : (-4:ZMod p)≠0 := by
    intro h
    have eq := pow_orderOf_eq_one (-4:ZMod p)
    rw [exactOrder,h,zero_pow qp.ne'] at eq
    exact zero_ne_one eq
  have orderD := ZMod.orderOf_dvd_card_sub_one nonzero
  rw [exactOrder] at orderD
  have baseP := hp.two_le
  have limit := Nat.le_of_dvd (by omega : 0<p-1) orderD
  have source : q ≤ q^(i+1) := by simpa using Nat.pow_le_pow_right hq.pos (show 1 ≤ i+1 by omega)
  have p2 : p≠2 := by omega
  have p11 : p≠11 := by omega
  obtain ⟨m,hm⟩ := divides
  have mOdd : Odd m := by
    have oddAll : Odd (q^(i+1)*m) := by rw [←hm]; exact Nat.odd_iff.mpr (by omega)
    exact (Nat.odd_mul.mp oddAll).2
  have smallD : 4^(q^(i+1))+1 ∣ 2^padicValNat 2 n + 1 := by
    have ax : padicValNat 2 n=2*(q^(i+1)*m) := by omega
    have z := mOdd.nat_add_dvd_pow_add_pow (4^(q^(i+1))) 1
    simpa [ax,pow_mul] using z
  have seed := smallSeed.trans smallD
  obtain ⟨P,hP,_,h3,_,_,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2_H2_R1.closed_of hn hu ha no13 smallD
  have inP := hP p hp p2 p11 smallSeed
  have mod3ne : p%3≠0 := by
    intro zero
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero zero)
    omega
  have mod3 : p%3=1 := by have := h3 p inP; omega
  have z := (ZMod.natCast_eq_zero_iff _ p).mpr smallSeed
  push_cast at z
  have square : ((2:ZMod p)^(q^(i+1)))^2 = -1 := by
    rw [←pow_mul,Nat.mul_comm,pow_mul,show (2:ZMod p)^2=4 by norm_num]
    linear_combination z
  have mod4 := ZMod.mod_four_ne_three_of_sq_eq_neg_one square
  have oddP := Nat.odd_iff.mp (hp.odd_of_ne_two p2)
  have twelve : 12∣p-1 := by omega
  have cq : Nat.Coprime 12 q := (hq.coprime_iff_not_dvd.mpr (fun h =>
    (Nat.not_le_of_gt (show 12<q by omega)) (Nat.le_of_dvd (by decide) h))).symm
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have component : 1+2^n.factorization 2 ∣ 2*n := by
    rw [←prod_eq_two_mul hn]
    exact dvd_prod_of_mem _ h2mem
  rw [Nat.factorization_def n Nat.prime_two,add_comm] at component
  have pn : p∣n := (hp.dvd_mul.mp (seed.trans component)).resolve_left (fun h => p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  have simple := (simple_of_unique_repeated hn.2.ne' hu).2 p (Nat.mem_primeFactors.mpr ⟨hp,pn,hn.2.ne'⟩) p2 p11
  exact ⟨seed,pn,simple,(cq.pow_right _).mul_dvd_of_dvd_of_dvd twelve orderD⟩

def H1 : Prop := ∀ q : ℕ, q.Prime → 5<q → ∀ i : ℕ,
    ∃ p : ℕ, p.Prime ∧ p ∣ 4^(q^(i+1))+1 ∧ orderOf (-4:ZMod p)=q^(i+1)

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    12 ≤ padicValNat 2 n → 127 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ 127∣p+1 ∧ 77977≤p) →
    223 ∣ n →
    padicValNat 2 n % 16 = 6 →
    2 ^ padicValNat 2 n ≡ 64 [MOD 257] →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ padicValNat 2 n → 131 ≤ q ∧ (q % 8 = 1 ∨ q % 8 = 3)) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ padicValNat 2 n → q % 8 = 3) →
    (∀ q i : ℕ, q.Prime → q≠2 → q^(i+1) ∣ padicValNat 2 n / 2 →
      ∃ p : ℕ, p.Prime ∧ p ∣ 2^padicValNat 2 n+1 ∧ p∣n ∧ n.factorization p=1 ∧
        orderOf (-4:ZMod p)=q^(i+1) ∧ 12*q^(i+1) ∣ p-1) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2_H2_R1.H1 := by
  rintro layers ⟨A,rem⟩
  refine ⟨A,?_⟩
  intro n hn hu h6 h11 hm h20 h28 h7 h13 h12 h127 supplier h223 h16 h257 hall sameClass
  apply rem n hn hu h6 h11 hm h20 h28 h7 h13 h12 h127 supplier h223 h16 h257 hall sameClass
  intro q i hq q2 dv
  have dh : q ∣ padicValNat 2 n / 2 := (dvd_pow_self q (Nat.succ_ne_zero _)).trans dv
  have twice : padicValNat 2 n=(padicValNat 2 n/2)*2 := by omega
  have dh' : q ∣ padicValNat 2 n := dh.trans ⟨2,twice⟩
  have lb := (hall q hq q2 dh').1
  obtain ⟨p,hp,factor,order⟩ := layers q hq (by omega) i
  obtain ⟨seed,pn,simple,congruence⟩ := from_order hn hu hm h13 hq lb i dv hp factor order
  exact ⟨p,hp,seed,pn,simple,order,congruence⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2_H2_R1_H1_R1
