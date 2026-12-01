import OMAReductions.R_oeis_a281312_R1

namespace FermatMersenne

/-- Every safe prime congruent to seven modulo eight divides its associated Mersenne number. -/
theorem safe_dvd {q : ℕ} (hq : q%4=3) (hp : (2*q+1).Prime) :
    2*q+1 ∣ 2^q-1 := by
  let p := 2*q+1
  have h8 : p%8=7 := by dsimp [p]; omega
  let : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by decide : 0<4)
  let S := z-z^3
  have hS : S^2 = 2 := by
    calc
      _ = z^2-2*z^4+z^4*z^2 := by dsimp [S]; ring
      _ = 2 := by rw [hz]; ring
  have two : (2 : K) ≠ 0 := by
    intro zero
    have dv := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using zero)
    have le := Nat.le_of_dvd (by decide : 0<2) dv
    omega
  have sn : S ≠ 0 := by
    intro zero
    exact two (by simpa [zero] using hS.symm)
  have hpow : z^8=1 := by
    calc
      z^8=(z^4)^2 := by ring
      _=1 := by rw [hz]; ring
  have red (n : ℕ) : z^n=z^(n%8) := by
    calc
      z^n = z^(n%8+8*(n/8)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,hpow,one_pow,mul_one]
  have fix : S^p=S := by
    change (frobenius K p) (z-z^3) = z-z^3
    rw [map_sub]
    change z^p-(z^3)^p=z-z^3
    rw [←pow_mul,red p,red (3*p),h8,Nat.mul_mod,h8]
    norm_num
    calc
      z^7-z^5=z^4*(z^3-z) := by ring
      _ = z-z^3 := by rw [hz]; ring
  have one : (2:K)^q=1 := by
    apply mul_right_cancel₀ sn
    rw [←hS,←pow_mul,one_mul,←pow_succ]
    exact fix
  have zcast : ((2^q-1 : ℕ) : K)=0 := by
    rw [Nat.cast_sub (by exact Nat.one_le_two_pow),Nat.cast_pow,Nat.cast_two,Nat.cast_one,one,sub_self]
  exact (CharP.cast_eq_zero_iff K p _).mp zcast

theorem exponent_prime {q : ℕ} (hq : 2≤q) (hp : (2^q-1).Prime) : q.Prime := by
  refine Nat.prime_def.mpr ⟨hq, fun d hd ↦ ?_⟩
  have hinj : ∀ a b : ℕ, 2^a-1=2^b-1 → a=b := by
    intro a b e
    apply Nat.pow_right_injective (by decide : 2≤2)
    exact Nat.sub_one_cancel (by positivity) (by positivity) e
  have dvd := Nat.sub_dvd_pow_sub_pow (2^d) 1 (q/d)
  rw [one_pow,←pow_mul,Nat.mul_div_cancel' hd] at dvd
  exact (hp.eq_one_or_self_of_dvd (2^d-1) dvd).imp (hinj d 1) (hinj d q)

theorem safe_composite {q : ℕ} (large : 4≤q) (qr : q%4=3) (h : (2^q-1).Prime) :
    ¬ (2*q+1).Prime := by
  intro hp
  have bigger : ∀ n : ℕ, 4≤n → 2*n+2<2^n := by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ]; omega
  have dvd := safe_dvd qr hp
  have dlt := bigger q large
  exact (Nat.not_prime_of_dvd_of_lt dvd (by omega) (by omega)) h

end FermatMersenne
namespace FermatMersenne

theorem factor {p b m a t : ℕ} (size : p<2^b+3) (bt : b≤t) (hp : 1<p)
    (hm : 2^m ≡ 1 [MOD p]) (ha : (2^a+3)%p=0) (ht : t%m=a) : ¬(2^t+3).Prime := by
  have per : 2^t ≡ 2^(t%m) [MOD p] := by
    calc
      2^t = 2^(t%m+m*(t/m)) := by rw [Nat.mod_add_div]
      _ ≡ 2^(t%m)*1^(t/m) [MOD p] := by
        rw [pow_add,pow_mul]
        exact (Nat.ModEq.refl _).mul (hm.pow _)
      _ = _ := by simp
  rw [ht] at per
  have dvd := Nat.dvd_of_mod_eq_zero (Eq.trans (per.add_right 3) ha)
  have pw := Nat.pow_le_pow_right (by decide : 0<2) bt
  exact Nat.not_prime_of_dvd_of_lt dvd hp (by omega)

theorem sieve {t : ℕ} (h5 : 5≤t) (hb : (t % 3 = 2 ∨ t % 4 = 1 ∨ t % 12 = 10 ∨ t % 10 = 3 ∨ t % 18 = 4 ∨ t % 28 = 19 ∨ t % 60 = 36 ∨ t % 210 = 148 ∨ t % 1260 = 1180)) : ¬(2^t+3).Prime := by
  rcases hb with h|h|h|h|h|h|h|h|h
  · exact factor (p:=7) (b:=5) (by decide) (by omega) (by decide) (by decide +kernel) (by decide +kernel) h
  · exact factor (p:=5) (b:=5) (by decide) (by omega) (by decide) (by decide +kernel) (by decide +kernel) h
  · exact factor (p:=13) (b:=5) (by decide) (by omega) (by decide) (by decide +kernel) (by decide +kernel) h
  · exact factor (p:=11) (b:=5) (by decide) (by omega) (by decide) (by decide +kernel) (by decide +kernel) h
  · exact factor (p:=19) (b:=5) (by decide) (by omega) (by decide) (by decide +kernel) (by decide +kernel) h
  · exact factor (p:=29) (b:=5) (by decide) (by omega) (by decide) (by decide +kernel) (by decide +kernel) h
  · exact factor (p:=61) (b:=6) (by decide) (by omega) (by decide) (by decide +kernel) (by decide +kernel) h
  · exact factor (p:=211) (b:=8) (by decide) (by omega) (by decide) (by decide +kernel) (by decide +kernel) h
  · exact factor (p:=2521) (b:=12) (by decide) (by omega) (by decide) (by decide +kernel) (by decide +kernel) h

theorem barred_period (t : ℕ) : ((t % 2520) % 3 = 2 ∨ (t % 2520) % 4 = 1 ∨ (t % 2520) % 12 = 10 ∨ (t % 2520) % 10 = 3 ∨ (t % 2520) % 18 = 4 ∨ (t % 2520) % 28 = 19 ∨ (t % 2520) % 60 = 36 ∨ (t % 2520) % 210 = 148 ∨ (t % 2520) % 1260 = 1180) ↔ (t % 3 = 2 ∨ t % 4 = 1 ∨ t % 12 = 10 ∨ t % 10 = 3 ∨ t % 18 = 4 ∨ t % 28 = 19 ∨ t % 60 = 36 ∨ t % 210 = 148 ∨ t % 1260 = 1180) := by
  simp only [Nat.mod_mod_of_dvd _ (by decide : 3∣2520), Nat.mod_mod_of_dvd _ (by decide : 4∣2520), Nat.mod_mod_of_dvd _ (by decide : 12∣2520), Nat.mod_mod_of_dvd _ (by decide : 10∣2520), Nat.mod_mod_of_dvd _ (by decide : 18∣2520), Nat.mod_mod_of_dvd _ (by decide : 28∣2520), Nat.mod_mod_of_dvd _ (by decide : 60∣2520), Nat.mod_mod_of_dvd _ (by decide : 210∣2520), Nat.mod_mod_of_dvd _ (by decide : 1260∣2520)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem surviving_count :
    ((List.range 2520).filter (fun t => decide (¬(t % 3 = 2 ∨ t % 4 = 1 ∨ t % 12 = 10 ∨ t % 10 = 3 ∨ t % 18 = 4 ∨ t % 28 = 19 ∨ t % 60 = 36 ∨ t % 210 = 148 ∨ t % 1260 = 1180)))).length=800 := by decide +kernel

/-- Joint primality demands a surviving index, a prime Mersenne exponent,
and a composite safe-prime candidate. -/
theorem necessary {t : ℕ} (ht : 5≤t) (hp : (2^(2^t+3)-1).Prime) :
    ¬(t % 3 = 2 ∨ t % 4 = 1 ∨ t % 12 = 10 ∨ t % 10 = 3 ∨ t % 18 = 4 ∨ t % 28 = 19 ∨ t % 60 = 36 ∨ t % 210 = 148 ∨ t % 1260 = 1180) ∧ (2^t+3).Prime ∧ ¬(2*(2^t+3)+1).Prime := by
  have hq := exponent_prime (q:=2^t+3) (Nat.le_add_left_of_le (by decide : 2≤3)) hp
  have hpow : 4 ∣ 2^t := by
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show 2≤t by omega)
    exact ⟨2^u,by rw [hu,pow_add]; rfl⟩
  have enough := Nat.one_le_two_pow (n:=t)
  exact ⟨fun hb => sieve ht hb hq, hq, safe_composite (by omega) (by omega) hp⟩

end FermatMersenne

namespace OMA.R_oeis_a281312_R1_H1_R1

/-- Finite range. Four indices below 1024 survive the verified certificates. -/
def H1 : Prop := ∀ t : ℕ, 5≤t → t<1024 →
  ((2^2^t+1).Prime ∧ (2^(2^t+3)-1).Prime) →
  t=67 ∨ t=84 ∨ t=390 ∨ t=784

/-- Remaining possible indices after the finite range, exponent wheel, and safe-prime test. -/
def H2 : Prop := ∀ t : ℕ, (t=67 ∨ t=84 ∨ t=390 ∨ t=784 ∨ 1024≤t) →
  ¬(t % 3 = 2 ∨ t % 4 = 1 ∨ t % 12 = 10 ∨ t % 10 = 3 ∨ t % 18 = 4 ∨ t % 28 = 19 ∨ t % 60 = 36 ∨ t % 210 = 148 ∨ t % 1260 = 1180) → (2^t+3).Prime → ¬(2*(2^t+3)+1).Prime →
  ¬((2^2^t+1).Prime ∧ (2^(2^t+3)-1).Prime)

theorem main : H1 → H2 → OMA.R_oeis_a281312_R1.H1 := by
  intro finite rest t ht pair
  obtain ⟨wheel,prime,safe⟩ := FermatMersenne.necessary ht pair.2
  apply rest t _ wheel prime safe pair
  by_cases bound : 1024≤t
  · exact Or.inr (Or.inr (Or.inr (Or.inr bound)))
  · have narrow := finite t ht (by omega) pair
    tauto

end OMA.R_oeis_a281312_R1_H1_R1
