import OMAStatements.S_oeis_a214794

-- Reduction of Art DuPre's Fibonacci first-hit conjecture (OEIS A214794).
-- At odd n the negative-index reflection F_(-r)=F_r makes a short Pisano
-- period a certificate of nonminimality. At even n Cassini forces 849 to
-- be a square modulo n, eliminating every modulus failing that local test.
namespace OMA.R_oeis_a214794_R1

open OMA.S_oeis_a214794

/-- Bound a Pisano return time for an odd composite endpoint hit. -/
def H1 : Prop := ∀ n : ℕ, 13 < n → Odd n → ¬ n.Prime → n ∣ Nat.fib (n-6) + 13 →
    ∃ P : ℕ, 0 < P ∧ P < 2*(n-6) ∧ (Int.fib (P : ℤ) : ZMod n) = 0 ∧
      (Int.fib ((P : ℤ)-1) : ZMod n) = 1

/-- Earlier-hit problem for even moduli that pass the quadratic residue test. -/
def H2 : Prop := ∀ n : ℕ, 13 < n → Even n → n ≠ 28 →
    (∃ b : ZMod n, b^2 = 849) → n ∣ Nat.fib (n-6) + 13 →
      ∃ i : ℕ, 0 < i ∧ i < n-6 ∧ n ∣ Nat.fib i + 13

lemma cassini_aux (r : ℕ) : (Nat.fib (r+1) : ℤ)^2 - Nat.fib r * Nat.fib (r+1) - (Nat.fib r : ℤ)^2 = (-1)^r := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [show r + 1 + 1 = r + 2 by omega, Nat.fib_add_two, pow_succ (-1 : ℤ) r]
    push_cast
    linear_combination -ih

lemma even_local {n r : ℕ} (hr : Even r) (hd : n ∣ Nat.fib r + 13) : ∃ b : ZMod n, b^2 = 849 := by
  have cc := cassini_aux r
  rw [hr.neg_one_pow] at cc
  have eq := congrArg (fun z : ℤ => (z : ZMod n)) cc
  push_cast at eq
  have hz := (ZMod.natCast_eq_zero_iff (Nat.fib r + 13) n).mpr hd
  push_cast at hz
  have he : (Nat.fib r : ZMod n) = -13 := by linear_combination hz
  rw [he] at eq
  refine ⟨2*(Nat.fib (r+1) : ZMod n) - Nat.fib r, ?_⟩
  rw [he]
  linear_combination 4*eq

lemma return_shift {n P : ℕ} (h0 : (Int.fib (P : ℤ) : ZMod n) = 0)
    (h1 : (Int.fib ((P : ℤ)-1) : ZMod n) = 1) (j : ℤ) :
    (Int.fib ((P : ℤ)+j) : ZMod n) = (Int.fib j : ZMod n) := by
  rw [Int.fib_add]
  push_cast
  rw [h0, h1]; ring

lemma reflected_hit {n r P : ℕ} (hn : 13 < n) (hr : Odd r) (hp : 0 < P) (hb : P < 2*r)
    (h0 : (Int.fib (P : ℤ) : ZMod n) = 0) (h1 : (Int.fib ((P : ℤ)-1) : ZMod n) = 1)
    (hd : n ∣ Nat.fib r + 13) : ∃ i : ℕ, 0 < i ∧ i < r ∧ n ∣ Nat.fib i + 13 := by
  have liftHit (j : ℕ) (hj : (Int.fib (j : ℤ) : ZMod n) = (Int.fib (r : ℤ) : ZMod n)) : n ∣ Nat.fib j + 13 := by
    have eq : (Nat.fib j : ZMod n) = Nat.fib r := by simpa using hj
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast; rw [eq]
    simpa using (ZMod.natCast_eq_zero_iff (Nat.fib r+13) n).mpr hd
  rcases lt_trichotomy P r with h|h|h
  · refine ⟨r-P, by omega, by omega, liftHit _ ?_⟩
    have sh := return_shift h0 h1 ((r-P : ℕ) : ℤ)
    rw [show (P : ℤ) + ((r-P : ℕ) : ℤ) = r by omega] at sh
    exact sh.symm
  · subst P
    have z : (Nat.fib r : ZMod n) = 0 := by simpa using h0
    have e := (ZMod.natCast_eq_zero_iff (Nat.fib r+13) n).mpr hd
    push_cast at e; rw [z, zero_add] at e
    have d := (ZMod.natCast_eq_zero_iff 13 n).mp (by simpa using e)
    have := Nat.le_of_dvd (by decide : 0 < 13) d
    omega
  · refine ⟨P-r, by omega, by omega, liftHit _ ?_⟩
    have sh := return_shift h0 h1 (-(r : ℤ))
    rw [show (P : ℤ) + -(r : ℤ) = ((P-r : ℕ) : ℤ) by omega, Int.fib_neg_natCast] at sh
    have ev : Even (r+1) := by obtain ⟨t,ht⟩ := hr; exact ⟨t+1,by omega⟩
    simpa [ev.neg_one_pow] using sh

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a214794.main := by
  intro ho he n hn hl ne
  have hh := hl.1.2
  have hd : n ∣ Nat.fib (n-6)+13 := by simpa only [show n-5-1=n-6 by omega] using hh
  by_cases sm : n ≤ 13
  · interval_cases n <;> norm_num [Nat.fib] at *
  by_contra hc
  have big : 13 < n := by omega
  have earlier : ∃ j : ℕ, 0 < j ∧ j < n-6 ∧ n ∣ Nat.fib j+13 := by
    rcases Nat.even_or_odd n with ev|od
    · apply he n big ev ne _ hd
      apply even_local _ hd
      obtain ⟨u,hu⟩ := ev; exact ⟨u-3,by omega⟩
    · obtain ⟨P,pp,pb,p0,p1⟩ := ho n big od hc hd
      apply reflected_hit big _ pp pb p0 p1 hd
      obtain ⟨u,hu⟩ := od; exact ⟨u-3,by omega⟩
  obtain ⟨j,pos,low,d⟩ := earlier
  have least := hl.2 (show j+1 ∈ {i : ℕ | 2 ≤ i ∧ n ∣ Nat.fib (i-1)+13} from ⟨by omega,by simpa using d⟩)
  omega

end OMA.R_oeis_a214794_R1
