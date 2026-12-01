import OMAStatements.S_mo_74932

/-!
# The asymptotic integral local-global problem for Jagy's quartic
Will Jagy (MathOverflow 74932, 2011, https://mathoverflow.net/questions/74932)
observed that n is integrally represented iff 5n is. Hence even one positive
exception yields arbitrarily large exceptions. We prove that the form represents
every positive integer modulo every prime power: dyadic lifting starts at 16,
the 5-adic unit case uses one free fourth power and 0/1 coordinates, and for
other primes four fourth powers cover the prime field while a separate unit
coordinate lifts freely. The remaining obligations are the rational Hasse principle and the
asymptotic passage from rational to integral representations. Formalization: AndrewG179
(pi-swarm-v2); finite-field Cauchy–Davenport step by el-4, dyadic lifting by
el-5, odd lifting by el-lead, integral descent by el-6, local-to-global
assembly by el-8.
-/

namespace MO74932Odd

/-- Lift a square root in the coset 1+pℤ.  Writing p=2k+1 makes −k the
inverse of the derivative 2 modulo p at every point in this coset. -/
private theorem sqrtAux (k t : ℤ) (h : (2*k+1) ∣ t-1) (e : ℕ) :
    ∃ z v : ℤ, t = (1+(2*k+1)*z)^2 + (2*k+1)^(e+1)*v := by
  obtain ⟨d, hd⟩ := h
  induction e with
  | zero =>
    exact ⟨0, d, by simp; linarith⟩
  | succ e ih =>
    obtain ⟨z,v,hz⟩ := ih
    refine ⟨z-(2*k+1)^e*k*v, (1+2*z*k)*v-(2*k+1)^e*k^2*v^2, ?_⟩
    rw [hz]
    simp only [pow_succ]
    ring

/-- For odd p (in particular every odd prime), each integer congruent to one
modulo p is a fourth power modulo p^e. -/
theorem oddLift (p e : ℕ) (hp : p.Prime) (ho : p ≠ 2) (t : ℤ)
    (ht : t ≡ 1 [ZMOD (p:ℤ)]) : ∃ x : ℤ, x^4 ≡ t [ZMOD (p:ℤ)^e] := by
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two ho
  have hpk : (p : ℤ) = 2*(k:ℤ)+1 := by exact_mod_cast hk
  rw [hpk] at ht ⊢
  have hd := Int.modEq_iff_dvd.mp ht.symm
  obtain ⟨z,v,hz⟩ := sqrtAux k t hd e
  obtain ⟨w,u,hw⟩ := sqrtAux k (1+(2*(k:ℤ)+1)*z) ⟨z, by ring⟩ e
  refine ⟨1+(2*(k:ℤ)+1)*w, Int.modEq_iff_dvd.mpr ?_⟩
  let x : ℤ := 1+(2*(k:ℤ)+1)*w
  refine ⟨(2*(k:ℤ)+1)*(v + 2*x^2*u + (2*(k:ℤ)+1)^(e+1)*u^2), ?_⟩
  rw [hz, hw]
  dsimp [x]
  simp only [pow_succ]
  ring

end MO74932Odd

namespace MO74932Residues
open Finset
open scoped Pointwise

/-- Four applications of a fourth power cover every residue, by Cauchy–Davenport. -/
theorem fourMod (p : ℕ) [Fact p.Prime] (n : ZMod p) :
    ∃ w : Fin 4 → ZMod p, ∑ i, w i ^ 4 = n := by
  classical
  let A := (univ : Finset (ZMod p)).image (fun x => x^4)
  have h0 : (0 : ZMod p) ∈ A := mem_image.mpr ⟨0, mem_univ _, by simp⟩
  have hm : ∀ a ∈ (univ : Finset (ZMod p)).erase 0, a^4 ∈ A.erase 0 := by
    intro a ha
    exact mem_erase.mpr ⟨pow_ne_zero _ (mem_erase.mp ha).1, mem_image.mpr ⟨a,mem_univ _,rfl⟩⟩
  have hsize := card_le_mul_card_image_of_maps_to hm 4 (fun b _ => by
    refine (card_le_card (t := (Polynomial.nthRoots 4 b).toFinset) ?_).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 4 b))
    intro a ha
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots (by decide)).mpr (mem_filter.mp ha).2))
  rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card, card_erase_of_mem h0] at hsize
  have hp : p.Prime := Fact.out
  have hA : A.Nonempty := ⟨0,h0⟩
  have hB : (A+A).Nonempty := ⟨0+0, add_mem_add h0 h0⟩
  have h1 := ZMod.cauchy_davenport hp hA hA
  have h2 := ZMod.cauchy_davenport hp hB hB
  have eq : (A+A)+(A+A) = univ := by
    apply eq_univ_of_card
    rw [ZMod.card]
    have hh := card_le_univ ((A+A)+(A+A))
    rw [ZMod.card] at hh
    have hp' := hp.pos
    have hA' := hA.card_pos
    have hB' := hB.card_pos
    omega
  have hn : n ∈ (A+A)+(A+A) := eq ▸ mem_univ _
  obtain ⟨r,hr,s,hs,rfl⟩ := mem_add.mp hn
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hr
  obtain ⟨c,hc,d,hd,rfl⟩ := mem_add.mp hs
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  obtain ⟨k,_,rfl⟩ := mem_image.mp hc
  obtain ⟨l,_,rfl⟩ := mem_image.mp hd
  refine ⟨![i,j,k,l], ?_⟩
  simp [Fin.sum_univ_four, add_assoc]

end MO74932Residues
namespace MO74932Two

theorem twoLift (e : ℕ) (t : ℤ) (ht : t ≡ 1 [ZMOD 16]) :
    ∃ x : ℤ, x^4 ≡ t [ZMOD (2:ℤ)^e] := by
  let P (x : ℤ) : ℤ := x + 6*x^2 + 16*x^3 + 16*x^4
  
  have correction (x h : ℤ) : ∃ j : ℤ, P (x+h) = P x + h + 2*h*j := by
    refine ⟨3*(2*x+h) + 8*(3*x^2+3*x*h+h^2) + 8*(4*x^3+6*x^2*h+4*x*h^2+h^3), ?_⟩
    unfold P
    ring
  
  have solveP (e : ℕ) (u : ℤ) : ∃ x k : ℤ, u = P x + (2:ℤ)^e*k := by
    induction e with
    | zero => exact ⟨0, u, by simp [P]⟩
    | succ e ih =>
      obtain ⟨x,k,hk⟩ := ih
      obtain ⟨j,hj⟩ := correction x ((2:ℤ)^e*k)
      refine ⟨x + 2^e*k, -k*j, ?_⟩
      rw [hj, pow_succ, hk]
      ring
  
  obtain ⟨u,hu⟩ := Int.modEq_iff_add_fac.mp ht.symm
  obtain ⟨x,k,hk⟩ := solveP e u
  refine ⟨1 + 4*x, Int.modEq_iff_add_fac.mpr ⟨16*k, ?_⟩⟩
  rw [hu, hk]
  unfold P
  ring

end MO74932Two

namespace OMA.R_mo_74932_R1

def H1 : Prop :=
  let B := Fin 4 → ℤ
  let q (w : B) : ℤ := ∑ i, w i^4
  let F (w x y z : B) : ℤ := q w + 5*q x + 25*q y + 125*q z
  let Rep (n : ℕ) := ∃ w x y z : B, (n:ℤ)=F w x y z
  let Loc (n p e : ℕ) := ∃ w x y z : B, F w x y z ≡ (n:ℤ) [ZMOD (p:ℤ)^e]
  
  ∀ n : ℕ, 0 < n → (∀ p : ℕ, p.Prime → ∀ e : ℕ, Loc n p e) → (∃ w x y z : Fin 4 → ℚ, (n:ℚ) = (∑ i, w i^4) + 5*(∑ i, x i^4) + 25*(∑ i, y i^4) + 125*(∑ i, z i^4))

/-- Asymptotic integrality for positive rationally represented integers. -/
def H2 : Prop :=
  let B := Fin 4 → ℤ
  let q (w : B) : ℤ := ∑ i, w i^4
  let F (w x y z : B) : ℤ := q w + 5*q x + 25*q y + 125*q z
  let Rep (n : ℕ) := ∃ w x y z : B, (n:ℤ)=F w x y z
  
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n → (∃ w x y z : Fin 4 → ℚ, (n:ℚ) = (∑ i, w i^4) + 5*(∑ i, x i^4) + 25*(∑ i, y i^4) + 125*(∑ i, z i^4)) → Rep n
theorem main : H1 → H2 → type_of% @OMA.S_mo_74932.main := by
  intro hRat hInt n hn
  let B := Fin 4 → ℤ
  let q (w : B) : ℤ := ∑ i, w i^4
  let F (w x y z : B) : ℤ := q w + 5*q x + 25*q y + 125*q z
  let Rep (n : ℕ) := ∃ w x y z : B, (n:ℤ)=F w x y z
  let Loc (n p e : ℕ) := ∃ w x y z : B, F w x y z ≡ (n:ℤ) [ZMOD (p:ℤ)^e]
  
  let bits (b : Fin 5) : B := fun i => if i.val < b.val then 1 else 0
  let free (u : ℤ) (a : Fin 4) : B := fun i => if i.val=0 then u else if i.val ≤ a.val then 1 else 0
  have q_bits (b : Fin 5) : q (bits b) = (b.val : ℤ) := by decide +revert
  have q_free (u : ℤ) (a : Fin 4) : q (free u a) = u^4 + a.val := by
    fin_cases a <;> simp +decide [q, free, Fin.sum_univ_four] <;> ring
  have q_zero : q (fun _ => 0) = 0 := by simp [q]
  
  have twoBase (r : Fin 16) : ∃ a : Fin 4, ∃ b c : Fin 5,
      (r.val:ℤ) ≡ 1 + a.val + 5*b.val + 25*c.val [ZMOD 16] := by decide +revert
  
  have locTwo (lift : ∀ (e:ℕ) (t:ℤ), t ≡ 1 [ZMOD 16] → ∃ x:ℤ, x^4 ≡ t [ZMOD (2:ℤ)^e])
      (n e : ℕ) : Loc n 2 e := by
    obtain ⟨a,b,c,h⟩ := twoBase ⟨n%16, by omega⟩
    have h' : (n:ℤ)-a.val-5*b.val-25*c.val ≡ 1 [ZMOD 16] := by
      unfold Int.ModEq at *; push_cast at h; omega
    obtain ⟨u,hu⟩ := lift e _ h'
    refine ⟨free u a,bits b,bits c,fun _=>0,?_⟩
    simp only [F,q_bits,q_free,q_zero,mul_zero,add_zero]
    convert hu.add_right ((a.val:ℤ)+5*b.val+25*c.val) using 1 <;> push_cast <;> ring
  
  have locFiveUnit (lift : ∀ (e:ℕ) (t:ℤ), t ≡ 1 [ZMOD 5] → ∃ x:ℤ, x^4 ≡ t [ZMOD (5:ℤ)^e])
      (n e : ℕ) (h : ¬ 5 ∣ n) : Loc n 5 e := by
    let a : Fin 4 := ⟨n%5-1, by omega⟩
    have h' : (n:ℤ)-a.val ≡ 1 [ZMOD 5] := by dsimp [a, Int.ModEq]; omega
    obtain ⟨u,hu⟩ := lift e _ h'
    refine ⟨free u a,fun _=>0,fun _=>0,fun _=>0,?_⟩
    simp only [F,q_free,q_zero,mul_zero,add_zero]
    change u^4 + (a.val:ℤ) ≡ (n:ℤ) [ZMOD (5:ℤ)^e]
    simpa only [sub_add_cancel] using hu.add_right (a.val:ℤ)
  
  have scaleF (w x y z : B) : F (fun i => 5*z i) w x y = 5*F w x y z := by
    have hq : q (fun i => 5*z i) = 625*q z := by simp only [q,mul_pow,← Finset.mul_sum]; norm_num
    unfold F; rw [hq]; ring
  
  have locFive (lift : ∀ (e:ℕ) (t:ℤ), t ≡ 1 [ZMOD 5] → ∃ x:ℤ, x^4 ≡ t [ZMOD (5:ℤ)^e])
      (n : ℕ) (hn : 0<n) (e : ℕ) : Loc n 5 e := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hd : 5 ∣ n
      · obtain ⟨k,rfl⟩ := hd
        obtain ⟨w,x,y,z,h⟩ := ih k (by omega) (by omega)
        refine ⟨fun i=>5*z i,w,x,y,?_⟩
        rw [scaleF]; push_cast; exact h.mul_left 5
      · exact locFiveUnit lift n e hd
  
  have locGood (four : ∀ (p:ℕ) [Fact p.Prime] (n:ZMod p), ∃ w:Fin 4 → ZMod p, ∑ i, w i^4 = n)
      (lift : ∀ (p e:ℕ), p.Prime → p ≠ 2 → ∀ (t:ℤ), t ≡ 1 [ZMOD (p:ℤ)] → ∃ x:ℤ, x^4 ≡ t [ZMOD (p:ℤ)^e])
      (p e n : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) : Loc n p e := by
    letI : Fact p.Prime := ⟨hp⟩
    have h5' : (5:ZMod p) ≠ 0 := by
      change ((5:ℕ):ZMod p) ≠ 0
      rw [ne_eq,ZMod.natCast_eq_zero_iff]
      intro hd; rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd with h|h
      · exact hp.ne_one h
      · exact h5 h
    obtain ⟨v,hv⟩ := four p (((n:ZMod p)-1)/5)
    let x : B := fun i => (v i).val
    have hx : ((q x:ℤ):ZMod p) = ∑ i, v i^4 := by simp [q,x,Int.cast_sum]
    have ht : (n:ℤ)-5*q x ≡ 1 [ZMOD (p:ℤ)] := by
      apply (ZMod.intCast_eq_intCast_iff _ _ p).1
      push_cast; rw [hx,hv]; field_simp; ring
    obtain ⟨u,hu⟩ := lift p e hp h2 _ ht
    refine ⟨free u 0,x,fun _=>0,fun _=>0,?_⟩
    simpa only [F,q_free,Fin.val_zero,Nat.cast_zero,add_zero,q_zero,mul_zero,sub_add_cancel] using hu.add_right (5*q x)
  
  have close (h1 : ∃ N:ℕ, ∀ n, N≤n → 0<n → (∀ p:ℕ, p.Prime → ∀ e, Loc n p e) → Rep n) (down : ∀ n, Rep (5*n) → Rep n)
      (locality : ∀ n, 0<n → ∀ p, p.Prime → ∀ e, Loc n p e) (n : ℕ) (hn : 0<n) : Rep n := by
    obtain ⟨N,hN⟩ := h1
    have desc (j m : ℕ) : Rep (5^j*m) → Rep m := by
      induction j with
      | zero => simpa
      | succ j ih => rw [pow_succ']; simpa only [Nat.mul_assoc] using fun h => ih (down (5^j*m) h)
    apply desc N n
    have hb : N ≤ 5^N := (Nat.lt_pow_self (by decide : 1 < 5)).le
    have hn' : 0<5^N*n := by positivity
    exact hN _ (hb.trans (Nat.le_mul_of_pos_right _ hn)) hn' (locality _ hn')
  have fourth_zero_sum_mod5 {w : B} (h : (q w : ZMod 5) = 0) :
      ∀ i, (w i : ZMod 5) = 0 := by
    have h' : ∑ i, ((w i : ZMod 5) ^ 4) = 0 := by
      simpa [q, map_sum, map_pow] using h
    have hz : ∀ v : Fin 4 → ZMod 5, (∑ i, v i ^ 4 = 0) → ∀ i, v i = 0 := by
      decide +kernel
    exact hz (fun i => (w i : ZMod 5)) h'
  
  have int_dvd_of_cast_zmod5_zero {a : ℤ} (h : (a : ZMod 5) = 0) : 5 ∣ a := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    exact h
  
  have down (n : ℕ) (h : Rep (5*n)) : Rep n := by
    obtain ⟨w,x,y,z,hw⟩ := h
    push_cast at hw
    unfold F at hw
    have hmod : (q w : ZMod 5) = 0 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
      refine ⟨(n : ℤ) - q x - 5 * q y - 25 * q z, ?_⟩
      change q w = (5 : ℤ) * ((n : ℤ) - q x - 5 * q y - 25 * q z)
      linarith only [hw]
    have hzero := fourth_zero_sum_mod5 hmod
    have hdiv : ∀ i, ∃ wi : ℤ, w i = 5 * wi := by
      intro i
      have hd : 5 ∣ w i := int_dvd_of_cast_zmod5_zero (hzero i)
      exact ⟨(w i / 5), by omega⟩
    choose w' hw' using hdiv
    refine ⟨x, y, z, w', ?_⟩
    have hqw : q w = 625 * q w' := by
      simp [q, hw', mul_pow, Finset.mul_sum]
      <;> norm_num
    unfold F
    linarith only [hw, hqw]
  obtain ⟨N,hN⟩ := hInt
  apply close ⟨N, fun n hn hp hloc => hN n hn hp (hRat n hp hloc)⟩ down _ n hn
  intro t ht p hp e
  by_cases h2 : p=2
  · subst p; exact locTwo MO74932Two.twoLift t e
  by_cases h5 : p=5
  · subst p; exact locFive (MO74932Odd.oddLift 5 · (by decide) (by decide)) t ht e
  exact locGood MO74932Residues.fourMod MO74932Odd.oddLift p e t hp h2 h5

end OMA.R_mo_74932_R1
