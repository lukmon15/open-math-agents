import OMAStatements.S_oeis_a398745

/-!
Igor Zhuk, OEIS A398745. The fixed-point argument and exceptional cubic are
from the OEIS entry. The order-three-unit argument below adds a two-cycle in
two residue classes, and explicit four-cycles handle the first prime hypotenuses.
Formalization by KoaOkano.
-/
namespace CollapsePrime
open OMA.S_oeis_a398745 Function


theorem fixed_prime {n c p : ℕ} (hn : 3<n) (hc : c^2=n^2+(n+1)^2) (hg : Good n p) :
    p=c := by
  obtain ⟨hp,hp5,hnp,horb⟩ := hg
  let _ : Fact p.Prime := ⟨hp⟩
  have hn0 : (n:ZMod p) ≠ 0 := by
    intro h; have := Nat.le_of_dvd (by omega : 0<n) ((ZMod.natCast_eq_zero_iff _ _).mp h); omega
  have hn1 : ((n:ZMod p)+1) ≠ 0 := by
    intro h
    have hz : ((n+1:ℕ):ZMod p)=0 := by simpa using h
    have := Nat.le_of_dvd (by omega : 0<n+1) ((ZMod.natCast_eq_zero_iff _ _).mp hz)
    omega
  have htwo : (2:ZMod p)≠0 := by
    intro h
    have hd : p∣2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0<2) hd; omega
  have he : (c:ZMod p)^2 = (n:ZMod p)^2+((n:ZMod p)+1)^2 := by
    simpa using congrArg (fun t : ℕ => (t:ZMod p)) hc
  have hfix : IsFixedPt (K n p) (c:ZMod p) := by
    dsimp [IsFixedPt,K]
    push_cast
    field_simp [hn0,hn1]
    linear_combination (c:ZMod p)*he
  obtain ⟨j,hj⟩ := horb c
  rw [hfix.iterate j] at hj
  have hbad : (c:ZMod p)^2 ≠ 1 := by
    intro hx
    have hz : 2*(n:ZMod p)*((n:ZMod p)+1)=0 := by linear_combination hx - he
    exact (mul_ne_zero (mul_ne_zero htwo hn0) hn1) hz
  have hc0 : (c:ZMod p)=0 := by
    rcases hj with h | h | h
    · exact (hbad (by rw [h]; ring)).elim
    · exact h
    · exact (hbad (by rw [h]; ring)).elim
  have hd := (ZMod.natCast_eq_zero_iff c p).mp hc0
  have hsmall : c < 2*p := by
    by_contra! h
    have hsq := Nat.pow_le_pow_left h 2
    have hsq' := Nat.pow_le_pow_left (show n+1 ≤ p by omega) 2
    nlinarith
  obtain ⟨d,hd⟩ := hd
  have hcpos : 0<c := by
    by_contra! h
    have hzero : c=0 := by omega
    rw [hzero] at hc
    nlinarith
  have h1 : d=1 := by
    by_contra h
    rcases (show d=0 ∨ 2≤d by omega) with hz | h2
    · simp [hz] at hd; omega
    · have := Nat.mul_le_mul_left p h2; omega
  simpa [h1] using hd.symm

theorem exceptional_map {n p : ℕ} [Fact p.Prime] (hp : p^2=n^2+(n+1)^2) : K n p = (fun u : ZMod p => u * (1 - 2 * u ^ 2)) := by
  have e := congrArg (fun a : ℕ => (a:ZMod p)) hp
  push_cast at e
  rw [ZMod.natCast_self] at e
  have hb : (n:ZMod p)*((n:ZMod p)+1)*(-2)=1 := by linear_combination e
  have hinv : ((n:ZMod p)*((n:ZMod p)+1))⁻¹ = -2 := by
    exact inv_eq_of_mul_eq_one_right hb
  funext x
  dsimp [K]
  push_cast
  rw [hinv]
  linear_combination -x*e

theorem noncollapse_cycle {p d : ℕ} {x : ZMod p} (hd : 0<d)
    (hper : ((fun u : ZMod p => u * (1 - 2 * u ^ 2)))^[d] x=x) (hx : ¬(fun y : ZMod p => y = -1 ∨ y = 0 ∨ y = 1) x) : ¬(∀ x : ZMod p, ∃ j : ℕ,
      let y := (fun u : ZMod p => u * (1 - 2 * u ^ 2))^[j] x
      y = -1 ∨ y = 0 ∨ y = 1) := by
  intro h
  obtain ⟨j,hj⟩ := h x
  have preserved (k : ℕ) {y : ZMod p} (hy : (fun y : ZMod p => y = -1 ∨ y = 0 ∨ y = 1) y) : (fun y : ZMod p => y = -1 ∨ y = 0 ∨ y = 1) (((fun u : ZMod p => u * (1 - 2 * u ^ 2)))^[k] y) := by
    induction k with
    | zero => exact hy
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with he | he | he
      · exact Or.inr (Or.inr (by rw [he]; ring))
      · exact Or.inr (Or.inl (by rw [he]; ring))
      · exact Or.inl (by rw [he]; ring)
  have hh : (fun y : ZMod p => y = -1 ∨ y = 0 ∨ y = 1) (((fun u : ZMod p => u * (1 - 2 * u ^ 2)))^[d*j] x) := by
    have hle : j ≤ d*j := by simpa using Nat.mul_le_mul_right j hd
    have ht := preserved (d*j-j) hj
    rwa [← Function.iterate_add_apply,Nat.sub_add_cancel hle] at ht
  have hrep : ((fun u : ZMod p => u * (1 - 2 * u ^ 2)))^[d*j] x=x := by
    rw [Function.iterate_mul]; exact (show IsFixedPt (((fun u : ZMod p => u * (1 - 2 * u ^ 2)))^[d]) x from hper).iterate j
  exact hx (hrep ▸ hh)

theorem unit_cycle {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (h3 : p%3=1)
    (h8 : p%8=1 ∨ p%8=3) : ¬(∀ x : ZMod p, ∃ j : ℕ,
      let y := (fun u : ZMod p => u * (1 - 2 * u ^ 2))^[j] x
      y = -1 ∨ y = 0 ∨ y = 1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hd : 3 ∣ Fintype.card (ZMod p)ˣ := by rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]; omega
  obtain ⟨w,hw⟩ := exists_prime_orderOf_dvd_card 3 hd
  let z : ZMod p := w
  have hz : z^3=1 := by
    change (w:ZMod p)^3=1
    have hw3 : w^3=1 := by rw [←hw]; exact pow_orderOf_eq_one w
    simpa using congrArg (fun t : (ZMod p)ˣ => (t : ZMod p)) hw3
  have hz1 : z≠1 := by
    intro he
    have hh : w=1 := Units.ext he
    simp [hh] at hw
  have hz0 : z≠0 := w.ne_zero
  have hroot : z^2+z+1=0 := by
    have hprod : (z-1)*(z^2+z+1)=0 := by linear_combination hz
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hz1)
  obtain ⟨s,hs⟩ := (ZMod.exists_sq_eq_neg_two_iff (p:=p) (by omega)).mpr h8
  have ht : (2:ZMod p) ≠ 0 := by
    intro h; have hd2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0<2) hd2; omega
  have hs0 : s≠0 := by intro h; rw [h,mul_zero] at hs; exact ht (neg_eq_zero.mp hs)
  let x := z/s
  have hx0 : x≠0 := div_ne_zero hz0 hs0
  have hx : 2*x^2 = -z^2 := by
    dsimp [x]; field_simp [hs0]; linear_combination -hs
  have hfx : (fun u : ZMod p => u * (1 - 2 * u ^ 2)) x = -z*x := by
    change x * (1 - 2 * x ^ 2) = _
    rw [hx]; linear_combination x*hroot
  have hy : 2*(-z*x)^2 = -z := by
    linear_combination z^2*hx - z*hz
  have hfy : (fun u : ZMod p => u * (1 - 2 * u ^ 2)) (-z*x) = x := by
    change (-z*x) * (1 - 2 * (-z*x) ^ 2) = _
    rw [hy]
    linear_combination -x*hroot
  apply noncollapse_cycle (d:=2) (x:=x) (by decide)
  · change (fun u : ZMod p => u * (1 - 2 * u ^ 2)) ((fun u : ZMod p => u * (1 - 2 * u ^ 2)) x)=x; rw [hfx,hfy]
  · intro htiny
    have hneg : (fun u : ZMod p => u * (1 - 2 * u ^ 2)) x = -x := by rcases htiny with h|h|h <;> rw [h] <;> ring
    have he : (z-1)*x=0 := by linear_combination hfx - hneg
    exact (mul_ne_zero (sub_ne_zero.mpr hz1) hx0) he


private theorem not29 : ¬(∀ x : ZMod 29, ∃ j : ℕ,
      let y := (fun u : ZMod 29 => u * (1 - 2 * u ^ 2))^[j] x
      y = -1 ∨ y = 0 ∨ y = 1) :=
  noncollapse_cycle (d:=4) (x:=(7 : ZMod 29)) (by decide) (by decide +kernel) (by decide)
private theorem not5741 : ¬(∀ x : ZMod 5741, ∃ j : ℕ,
      let y := (fun u : ZMod 5741 => u * (1 - 2 * u ^ 2))^[j] x
      y = -1 ∨ y = 0 ∨ y = 1) :=
  noncollapse_cycle (d:=4) (x:=(1762 : ZMod 5741)) (by decide) (by decide +kernel) (by decide)
private theorem not33461 : ¬(∀ x : ZMod 33461, ∃ j : ℕ,
      let y := (fun u : ZMod 33461 => u * (1 - 2 * u ^ 2))^[j] x
      y = -1 ∨ y = 0 ∨ y = 1) :=
  noncollapse_cycle (d:=4) (x:=(5178 : ZMod 33461)) (by decide) (by decide +kernel) (by decide)

/- All square hypotenuses for 4 ≤ n ≤ 23660; the extra entries 169 and
985 are composite. Blocks keep the finite kernel calculation shallow. -/
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem small_table : ∀ i : Fin 237, ∀ j : Fin 100,
    let n := i.val*100+j.val
    let D := n^2+(n+1)^2
    3<n → D.sqrt^2=D →
      D.sqrt=29 ∨ D.sqrt=169 ∨ D.sqrt=985 ∨ D.sqrt=5741 ∨ D.sqrt=33461 := by decide +kernel

theorem noncollapse_small {n p : ℕ} (hn : 3<n) (hN : n≤23660) (hp : p.Prime)
    (hs : p^2=n^2+(n+1)^2) : ¬(∀ x : ZMod p, ∃ j : ℕ,
      let y := (fun u : ZMod p => u * (1 - 2 * u ^ 2))^[j] x
      y = -1 ∨ y = 0 ∨ y = 1) := by
  have decomp : n/100*100+n%100=n := by omega
  have ht := small_table ⟨n/100,by omega⟩ ⟨n%100,by omega⟩
  dsimp only at ht
  rw [decomp,←hs,Nat.sqrt_eq'] at ht
  rcases ht hn rfl with e|e|e|e|e <;> subst p
  · exact not29
  · norm_num at hp
  · norm_num at hp
  · exact not5741
  · exact not33461

end CollapsePrime

namespace OMA.R_oeis_a398745_R1
open CollapsePrime OMA.S_oeis_a398745

/-- In this residue class the order-three unit construction does not apply. -/
def H1 : Prop := ∀ n p : ℕ, 23660 < n → p.Prime → p^2=n^2+(n+1)^2 →
  p%3≠1 → ¬(∀ x : ZMod p, ∃ j : ℕ,
      let y := (fun u : ZMod p => u * (1 - 2 * u ^ 2))^[j] x
      y = -1 ∨ y = 0 ∨ y = 1)

/-- For p equal to 1 modulo 3 the only remaining cases have -2 a nonsquare. -/
def H2 : Prop := ∀ n p : ℕ, 23660 < n → p.Prime → p^2=n^2+(n+1)^2 →
  p%3=1 → (p%8=5 ∨ p%8=7) → ¬(∀ x : ZMod p, ∃ j : ℕ,
      let y := (fun u : ZMod p => u * (1 - 2 * u ^ 2))^[j] x
      y = -1 ∨ y = 0 ∨ y = 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a398745.main := by
  intro h1 h2 n hn hs
  obtain ⟨c,hc⟩ := hs
  have he : c^2=n^2+(n+1)^2 := by simpa [sq] using hc.symm
  classical
  unfold a
  split_ifs with h
  · exfalso
    obtain ⟨p,hg⟩ := h
    have hp := hg.1
    have hp5 := hg.2.1
    have eq := fixed_prime hn he hg
    subst c
    let _ : Fact p.Prime := ⟨hp⟩
    have hcub : (∀ x : ZMod p, ∃ j : ℕ,
      let y := (fun u : ZMod p => u * (1 - 2 * u ^ 2))^[j] x
      y = -1 ∨ y = 0 ∨ y = 1) := by
      have hh := hg.2.2.2
      rw [exceptional_map he] at hh
      exact hh
    by_cases hN : n≤23660
    · exact noncollapse_small hn hN hp he hcub
    by_cases h3 : p%3=1
    · by_cases h8 : p%8=1 ∨ p%8=3
      · exact unit_cycle hp hp5 h3 h8 hcub
      · have ho := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr (by omega)
        exact h2 n p (by omega) hp he h3 (by omega) hcub
    · exact h1 n p (by omega) hp he h3 hcub
  · rfl

end OMA.R_oeis_a398745_R1

