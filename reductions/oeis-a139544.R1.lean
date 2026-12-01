import OMAStatements.S_oeis_a139544

/-!
The problem is to exclude pairs of forms with the same prime values when `m`
is not a difference of two positive squares.  The hard residue class is
`m = 2 (mod 4)`.  We restrict one form to a finite-index sublattice: for
`n` even use `(u,u+4v)` in the diagonal form, and for `n` odd use `(u,4u+8v)`
in the other form.  Only existence of a prime value on each restricted
family is needed; the two prime-value obligations involve disjoint parameters.

The first family `[1+m,8m,16m]` is primitive positive definite (discriminant
`-64m`).  The second `[17+4n,8n+64,64]` is primitive of discriminant
`64(n²−4)`, nonsquare for positive odd n.  Both are thus concrete instances
of the Dirichlet theorem for binary quadratic forms.  For a class-field
reference including indefinite and nonfundamental discriminants, see
F. Halter-Koch, *Representation of prime powers in arithmetical progressions
by binary quadratic forms*, J. Théor. Nombres Bordeaux 15 (2003), pp.141,143,
https://doi.org/10.5802/jtnb.393 (prime representation via Frobenius, then
Chebotarev). The prime-value inputs are not assumed as Lean library results.
-/
namespace OMA.R_oeis_a139544_R1

open OMA.S_oeis_a139544 hiding main


-- Modular obstruction for the even-n case.
private lemma evenTable (x y t u k : ZMod 4) :
    2*k+1 ≠ x^2+(2*t)*x*y+y^2 ∨ 2*k+1 ≠ u^2+2*u^2 := by
  decide +revert

private lemma even_not (n m p : ℕ) (hn : n%2=0) (hm : m%4=2)
    (hp : p.Prime) (hbig : 2<p) (u v x y : ℤ)
    (hP : (p:ℤ)=u^2+m*(u+4*v)^2)
    (hQ : (p:ℤ)=x^2+n*x*y+y^2) : False := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 2*t := ⟨n/2, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, m = 4*j+2 := ⟨m/4, by omega⟩
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega : p ≠ 2)
  rw [hk] at hP hQ
  have ep := congrArg (fun z : ℤ => (z : ZMod 4)) hP
  have eq := congrArg (fun z : ℤ => (z : ZMod 4)) hQ
  push_cast at ep eq
  have z4 : (4 : ZMod 4) = 0 := by decide
  simp only [z4, zero_mul, add_zero, zero_add] at ep
  exact (evenTable x y t u k).elim (fun h => h eq) (fun h => h ep)



set_option maxRecDepth 10000 in
private theorem q5 (a b t : ZMod 8)
    (h : 2*t+1 = a^2+(2*b+1)*a*(4*a)+(4*a)^2) : 2*t+1 = 5 := by
  decide +revert +kernel

set_option maxRecDepth 10000 in
private theorem pnot5 (a b c : ZMod 8) : a^2+(4*c+2)*b^2 ≠ 5 := by
  decide +revert +kernel

theorem odd_not (n m p : ℕ) (hn : n%2=1) (hm : m%4=2) (hp : p.Prime) (hbig : 2<p)
    (u v x y : ℤ) (hQ : (p:ℤ)=u^2+n*u*(4*u+8*v)+(4*u+8*v)^2)
    (hP : (p:ℤ)=x^2+m*y^2) : False := by
  have en : n = 2*(n/2)+1 := by omega
  have em : m = 4*(m/4)+2 := by omega
  obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
  have hq := congrArg (fun z : ℤ => (z : ZMod 8)) hQ
  have hpp := congrArg (fun z : ℤ => (z : ZMod 8)) hP
  simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at hq hpp
  have en' : (n : ZMod 8) = 2*(↑(n/2) : ZMod 8)+1 := by simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using congrArg (fun a : ℕ => (a : ZMod 8)) en
  have em' : (m : ZMod 8) = 4*(↑(m/4) : ZMod 8)+2 := by simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using congrArg (fun a : ℕ => (a : ZMod 8)) em
  have et' : (p : ZMod 8) = 2*(t : ZMod 8)+1 := by simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using congrArg (fun a : ℕ => (a : ZMod 8)) ht
  rw [en', et'] at hq
  simp only [show (8 : ZMod 8) = 0 by decide, zero_mul, add_zero] at hq
  rw [em', et'] at hpp
  exact pnot5 x y (m/4 : ℕ) (hpp.symm.trans (q5 u (n/2 : ℕ) t hq))




private theorem nonneg_sq_ne_five {a : ℤ} (ha : 0 ≤ a) : a^2 ≠ 5 := by
  intro h
  by_cases hh : a ≤ 2
  · interval_cases a <;> norm_num at h
  · have h3 : 0 ≤ a-3 := by omega
    nlinarith [mul_nonneg h3 (show 0 ≤ a+3 by omega)]

private theorem no_plus {n a b : ℤ} (hn : 4 ≤ n) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : (5:ℤ) = a^2+n*a*b+b^2) : False := by
  rcases ha.eq_or_lt with hl|hpa
  · rw [← hl] at h; norm_num at h; exact nonneg_sq_ne_five hb h.symm
  rcases hb.eq_or_lt with hl|hpb
  · rw [← hl] at h; norm_num at h; exact nonneg_sq_ne_five ha h.symm
  have ha1 : (1:ℤ) ≤ a := by omega
  have hb1 : (1:ℤ) ≤ b := by omega
  have hn1 : 4 ≤ n*a := by nlinarith [mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ a-1 by omega)]
  nlinarith [mul_nonneg (show 0 ≤ n*a by omega) (show 0 ≤ b-1 by omega),
    mul_nonneg (show 0 ≤ a-1 by omega) (show 0 ≤ a+1 by omega),
    mul_nonneg (show 0 ≤ b-1 by omega) (show 0 ≤ b+1 by omega)]

private theorem no_minus {n : ℤ} (hn : 4 ≤ n) :
    ∀ (M : ℕ) (a b : ℤ), a.toNat = M → 0 ≤ b → b ≤ a →
      (5:ℤ) = a^2-n*a*b+b^2 → False := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro a b hM hb hba he
    have ha : 0 ≤ a := by omega
    by_cases hab : a = b
    · subst a
      have hn' : 0 ≤ (n-2)*(b*b) := mul_nonneg (by omega) (mul_self_nonneg b)
      nlinarith
    let c := n*b-a
    have hc : a*c = b^2-5 := by dsimp [c]; nlinarith
    have he' : (5:ℤ) = b^2-n*b*c+c^2 := by dsimp [c]; nlinarith only [he]
    by_cases hc0 : c ≤ 0
    · apply no_plus hn hb (show 0 ≤ -c by omega)
      nlinarith only [he']
    · have hcb : c ≤ b := by
        by_contra! lt
        nlinarith only [hc, mul_le_mul_of_nonneg_left (le_of_lt lt) ha,
          mul_le_mul_of_nonneg_right hba hb]
      exact ih b.toNat (by omega) b c rfl (by omega) hcb he'

private theorem no_mixed {n a b : ℤ} (hn : 4 ≤ n) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : (5:ℤ) = a^2-n*a*b+b^2) : False := by
  rcases le_total b a with h|h
  · exact no_minus hn a.toNat a b rfl hb h he
  · apply no_minus hn b.toNat b a rfl ha h
    nlinarith only [he]

/-- Vieta descent for the exceptional prime 5. -/
theorem five_bound (n : ℕ) (_hn : 1 ≤ n) (x y : ℤ)
    (h : (5:ℤ) = x^2+(n:ℤ)*x*y+y^2) : n ≤ 3 := by
  by_contra! hbad
  have hn : (4:ℤ) ≤ n := by omega
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · exact no_plus hn hx hy h
  · apply no_mixed hn hx (show 0 ≤ -y by omega); nlinarith only [h]
  · apply no_mixed hn (show 0 ≤ -x by omega) hy; nlinarith only [h]
  · apply no_plus hn (show 0 ≤ -x by omega) (show 0 ≤ -y by omega); nlinarith only [h]




/-- Witness formulas recorded by T. D. Noe in OEIS A139544, 2009-04-27. -/
private theorem construct_diff (m : ℕ) (hm : 1 ≤ m) (h1 : m ≠ 1) (h4 : m ≠ 4)
    (h2 : m % 4 ≠ 2) : IsDiffSq m := by
  by_cases h : m % 4 = 0
  · have hm4 : 4 ≤ m := by omega
    obtain ⟨k, hk⟩ : ∃ k : ℕ, m = 4 * (k + 2) := by
      refine ⟨m / 4 - 2, ?_⟩
      omega
    rw [hk]
    refine ⟨k + 3, k + 1, by omega, by omega, ?_⟩
    push_cast
    ring
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, m = 2 * (k + 1) + 1 := by
      refine ⟨m / 2 - 1, ?_⟩
      omega
    rw [hk]
    refine ⟨k + 2, k + 1, by omega, by omega, ?_⟩
    push_cast
    ring

private lemma exceptional (fiveB : ∀ n : ℕ, 1 ≤ n → ∀ x y : ℤ,
    (5 : ℤ) = x^2+(n:ℤ)*x*y+y^2 → n ≤ 3)
    (n m : ℕ) (hn : 1 ≤ n) (hm : m=1 ∨ m=4) : ¬ SamePrimes n m := by
  intro h
  have h5 : ∃ x y : ℤ, (5:ℤ) = x^2+(m:ℤ)*y^2 := by
    rcases hm with rfl|rfl
    · exact ⟨1,2,by norm_num⟩
    · exact ⟨1,1,by norm_num⟩
  obtain ⟨x,y,hxy⟩ := (h 5 (by decide)).2 h5
  have b := fiveB n hn x y hxy
  have hx := congrArg (fun z : ℤ => (z : ZMod 3)) hxy
  push_cast at hx
  rcases (show n=1 ∨ n=2 ∨ n=3 by omega) with rfl|rfl|rfl
  · exact (show ∀ a b : ZMod 3, (5:ZMod 3) ≠ a^2+(1:ZMod 3)*a*b+b^2 by decide) x y hx
  · exact (show ∀ a b : ZMod 3, (5:ZMod 3) ≠ a^2+(2:ZMod 3)*a*b+b^2 by decide) x y hx
  · obtain ⟨u,v,huv⟩ := (h 11 (by decide)).1 ⟨1,2,by norm_num⟩
    have he := congrArg (fun z : ℤ => (z : ZMod 4)) huv
    push_cast at he
    rcases hm with rfl|rfl
    · exact (show ∀ a b : ZMod 4, (11:ZMod 4) ≠ a^2+(1:ZMod 4)*b^2 by decide) u v he
    · exact (show ∀ a b : ZMod 4, (11:ZMod 4) ≠ a^2+(4:ZMod 4)*b^2 by decide) u v he

def H1 : Prop := ∀ m : ℕ, m % 4 = 2 → ∃ (p : ℕ) (u v : ℤ),
    p.Prime ∧ 2 < p ∧ (p:ℤ) = u^2 + m*(u+4*v)^2

def H2 : Prop := ∀ n : ℕ, n % 2 = 1 → ∃ (p : ℕ) (u v : ℤ),
    p.Prime ∧ 2 < p ∧ (p:ℤ) = u^2 + n*u*(4*u+8*v) + (4*u+8*v)^2


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a139544.main := by
  intro h₁ h₂ n m hn hm hs
  by_cases he : m=1 ∨ m=4
  · exact False.elim (exceptional five_bound n m hn he hs)
  by_cases h : m % 4 = 2
  · exfalso
    by_cases e : n % 2 = 0
    · obtain ⟨p, u, v, hp, hb, hP⟩ := h₁ m h
      obtain ⟨x, y, hQ⟩ := (hs p hp).2 ⟨u, u+4*v, hP⟩
      exact even_not n m p e h hp hb u v x y hP hQ
    · have o : n % 2 = 1 := by omega
      obtain ⟨p, u, v, hp, hb, hQ⟩ := h₂ n o
      obtain ⟨x, y, hP⟩ := (hs p hp).1 ⟨u, 4*u+8*v, hQ⟩
      exact odd_not n m p o h hp hb u v x y hQ hP
  · exact construct_diff m hm (fun h => he (Or.inl h)) (fun h => he (Or.inr h)) h

end OMA.R_oeis_a139544_R1
