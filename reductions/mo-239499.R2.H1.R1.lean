import OMAReductions.R_mo_239499_R2
import Mathlib

/-! # A finite divisor search at each half-gcd for MO 239499

For odd primes p,q put k=gcd((p-1)/2,(q-1)/2). A passing semiprime
forces *both* primes to divide 2^k+1: their orders divide 2k, but neither
order divides k since k divides the exponent of the -1 test. Thus at each
k one need only enumerate the prime divisors of a single integer, testing
pairs for an odd square at distance four. The first six k are impossible.
Source: https://mathoverflow.net/questions/239499 . Credit: @AndrewG179.
-/
namespace OMA.R_mo_239499_R2_H1_R1

private theorem factor_test {p q a b : ℕ} (hp : p.Prime) (hbig : 2<p)
    (ep : p=2*a+1) (eq : q=2*b+1) (hcross : p ∣ 2^q-2)
    (hneg : p ∣ 2^((p*q-1)/2)+1) : p ∣ 2^(Nat.gcd a b)+1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hn : (2 : ZMod p) ≠ 0 := by
    change ((2:ℕ) : ZMod p) ≠ 0
    exact fun h => (Nat.not_dvd_of_pos_of_lt (by decide) hbig) ((ZMod.natCast_eq_zero_iff ..).mp h)
  have h₁ := ZMod.pow_card_sub_one_eq_one hn
  rw [show p-1=2*a by omega] at h₁
  have h₂ : (2:ZMod p)^(2*b)=1 := by
    have hh := (ZMod.natCast_eq_zero_iff _ p).mpr hcross
    have hb : 2 ≤ (2:ℕ)^q := by rw [eq,pow_succ]; have := Nat.two_pow_pos (2*b); omega
    rw [Nat.cast_sub hb] at hh
    push_cast at hh
    rw [eq,pow_succ] at hh
    apply mul_right_cancel₀ hn
    rw [one_mul]; exact sub_eq_zero.mp hh
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h₁) (orderOf_dvd_of_pow_eq_one h₂)
  rw [Nat.gcd_mul_left] at hd
  obtain ⟨u,hu⟩ := hd
  have htwo : ((2:ZMod p)^Nat.gcd a b)^2=1 := by
    rw [← pow_mul,Nat.mul_comm (Nat.gcd a b) 2,hu,pow_mul,pow_orderOf_eq_one,one_pow]
  have hv := (ZMod.natCast_eq_zero_iff _ p).mpr hneg
  push_cast at hv
  have hExp : (p*q-1)/2 = a*q+b := by rw [ep,eq]; ring_nf; omega
  obtain ⟨i,hi⟩ := Nat.gcd_dvd_left a b
  obtain ⟨j,hj⟩ := Nat.gcd_dvd_right a b
  have he : (p*q-1)/2 = Nat.gcd a b*(i*q+j) := by rw [hExp]; linear_combination hi*q + hj
  have hne1 : (2 : ZMod p)^Nat.gcd a b ≠ 1 := by
    intro h
    rw [he,pow_mul,h,one_pow] at hv
    exact hn (by norm_num at hv ⊢; simpa [one_add_one_eq_two] using hv)
  have hh := (sq_eq_one_iff.mp htwo).resolve_left hne1
  apply (ZMod.natCast_eq_zero_iff _ p).mp
  push_cast
  rw [hh,neg_add_cancel]

/-- Odd-square exclusion inside the finite prime divisors of the single number `2^k+1`.
At fixed k a finite check suffices, in contrast to an a priori unbounded search in n. -/
def H1 : Prop := ∀ k : ℕ, 6 < k → k ≤ 214 → ∀ p ∈ (2^k+1 : ℕ).primeFactors, ∀ q ∈ (2^k+1 : ℕ).primeFactors,
  73 < p → p ≤ q → Nat.gcd ((p-1)/2) ((q-1)/2) = k →
  ∀ n : ℕ, n % 2 = 1 → p*q ≠ 4+n^2

/-- Remaining half-gcd values. Each single k is still a finite divisor search. -/
def H2 : Prop := ∀ k : ℕ, 214 < k → ∀ p ∈ (2^k+1 : ℕ).primeFactors, ∀ q ∈ (2^k+1 : ℕ).primeFactors,
  73 < p → p ≤ q → Nat.gcd ((p-1)/2) ((q-1)/2) = k →
  ∀ n : ℕ, n % 2 = 1 → p*q ≠ 4+n^2

theorem main : H1 → H2 → OMA.R_mo_239499_R2.H1 := by
  intro hs ht n p q hn hp hq hb hle he hqtest hptest hpass
  let a := (p-1)/2; let b := (q-1)/2
  have hpodd := hp.eq_two_or_odd; have hqodd := hq.eq_two_or_odd
  have ep : p = 2*a+1 := by dsimp [a]; omega
  have eq : q = 2*b+1 := by dsimp [b]; omega
  let k := Nat.gcd a b
  have dp : p ∣ 2^k+1 := factor_test hp (by omega) ep eq hptest ((dvd_mul_right p q).trans hpass)
  have dq : q ∣ 2^k+1 := by
    dsimp [k]; rw [Nat.gcd_comm]
    apply factor_test hq (by omega) eq ep hqtest
    rw [mul_comm q p]; exact (dvd_mul_left q p).trans hpass
  have hk : 6 < k := by
    by_contra! hsmall
    have hpow := Nat.pow_le_pow_right (by decide : 0<2) hsmall
    have hd := Nat.le_of_dvd (by positivity : 0<2^k+1) dp
    norm_num at hpow; omega
  have mp := Nat.mem_primeFactors.mpr ⟨hp,dp,by positivity⟩
  have mq := Nat.mem_primeFactors.mpr ⟨hq,dq,by positivity⟩
  rcases le_or_gt k 214 with small | large
  · exact hs k hk small p mp q mq hb hle rfl n hn he.symm
  · exact ht k large p mp q mq hb hle rfl n hn he.symm

end OMA.R_mo_239499_R2_H1_R1
