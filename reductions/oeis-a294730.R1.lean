import OMAStatements.S_oeis_a294730

/-!
The midpoint of twin primes above 3 is divisible by 6.
A divisor count twice a prime restricts its two possible shapes.
For prime index 5 modulo 6, the reversed shape has a neighbor
divisible by 7. Only indices 1 modulo 6 require a transfer between
the two shapes. The indices 2 and 3 are certified directly.
-/

namespace OMA.R_oeis_a294730_R1

open OMA.S_oeis_a294730

def H1 : Prop := ∀ m n : ℕ, 0 < m → 6 ∣ m → n.Prime →
    m.divisors.card = 2*n → m = 3*2^(n-1) ∨ m = 2*3^(n-1)

def H2 : Prop := ∀ n : ℕ, n.Prime → n%6=1 →
    twavg (2*3^(n-1)) → twavg (3*2^(n-1))

lemma six_mid (m : ℕ) (hm : 6 ≤ m) (h : twavg m) : 6 ∣ m := by
  obtain ⟨hlo,hhi⟩ := h
  have od := Nat.odd_iff.mp (hhi.odd_of_ne_two (by omega))
  have lo3 : ¬ 3 ∣ m-1 := fun hd =>
    (by omega : m-1 ≠ 3) (((Nat.dvd_prime hlo).mp hd).resolve_left (by decide)).symm
  have hi3 : ¬ 3 ∣ m+1 := fun hd =>
    (by omega : m+1 ≠ 3) (((Nat.dvd_prime hhi).mp hd).resolve_left (by decide)).symm
  have h2 : 2 ∣ m := by omega
  have h3 : 3 ∣ m := by
    by_contra bad
    have r : m%3=1 ∨ m%3=2 := by omega
    rcases r with r | r
    · exact lo3 ⟨m/3,by omega⟩
    · exact hi3 ⟨m/3+1,by omega⟩
  exact (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3

lemma seven_divides (t : ℕ) : 7 ∣ 2*3^(6*t+4)-1 := by
  apply Nat.modEq_zero_iff_dvd.mp
  have periodic : (3:ℕ)^(6*t+4) ≡ 4 [MOD 7] := by
    rw [pow_add,pow_mul]
    exact ((show (3:ℕ)^6 ≡ 1 [MOD 7] by decide).pow t).mul
      (show (3:ℕ)^4 ≡ 4 [MOD 7] by decide) |>.trans (by simp [Nat.ModEq])
  change 3^(6*t+4)%7=4 at periodic
  change (2*3^(6*t+4)-1)%7 = 0
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a294730.main := by
  intro shape transfer n hn witness
  obtain ⟨m,hm,htwin,hcount⟩ := witness
  rcases shape m n (by omega) (six_mid m hm htwin) hn hcount with he | he
  · exact ⟨n-1,by have := hn.two_le; omega,he ▸ htwin⟩
  · by_cases e2 : n=2
    · subst n; exact ⟨1, rfl, by decide, by decide⟩
    by_cases e3 : n=3
    · subst n; exact ⟨2, rfl, by decide, by decide⟩
    have oddn := Nat.odd_iff.mp (hn.odd_of_ne_two e2)
    have nd3 : ¬ 3 ∣ n := fun hd => e3 (((Nat.dvd_prime hn).mp hd).resolve_left (by decide)).symm
    by_cases hclass : n%6=1
    · exact ⟨n-1, by have := hn.two_le; omega, transfer n hn hclass (he ▸ htwin)⟩
    · have m2 := Nat.mod_mod_of_dvd n (by decide : 2 ∣ 6)
      have m3 := Nat.mod_mod_of_dvd n (by decide : 3 ∣ 6)
      have rem : n%6=5 := by
        have hr := Nat.mod_lt n (by decide : 0<6)
        generalize n%6=r at m2 m3 hr hclass ⊢
        interval_cases r <;> norm_num at * <;> omega
      have expn : n-1=6*(n/6)+4 := by omega
      have hd : 7 ∣ m-1 := by rw [he, expn]; apply seven_divides
      have big := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 4 ≤ n-1)
      have h7 : m-1 ≠ 7 := by rw [he]; norm_num at big; omega
      exact (h7 (((Nat.dvd_prime htwin.1).mp hd).resolve_left (by decide)).symm).elim

end OMA.R_oeis_a294730_R1
