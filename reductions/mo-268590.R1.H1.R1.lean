import OMAReductions.R_mo_268590_R1
import Mathlib.Data.Nat.ModEq

/-!
# Consecutive equal-length palindromes

For length 2k+1, expand the two exterior reciprocal digit polynomials about
−1 and +1 modulo the square of each interior base. The resulting carry
conditions leave three possible leading digits for each index j, and at most
2k+1 options for the next digit. The two pairs specify one CRT progression.
Beyond the displayed base bound the same index works in both interior bases.
The adjacent-power estimates and leading-digit formulas used in the solved
structural step are from @PanoramicaSystems (mo-268590.R2); @wtho704 provided
the constant-length reduction (PR #20687). The general case remains open.
-/

namespace OMA.R_mo_268590_R1_H1_R1
open OMA.S_mo_268590

/-- A candidate is on one of the explicit CRT progressions, with both
high digit pairs prescribed and, for large bases, a common index. -/
def H1 : Prop := ∀ N b k : ℕ, 2≤b → 2≤k →
  (∀ i<4, (Nat.digits (b+i) N).length=2*k+1) →
  (∀ i<4, NontrivPalindrome (b+i) N) →
  let B := b+1
  let C := B+1
  let x (q j e : ℕ) := (q*j+k)/(2*k)-e
  let y (q j e t : ℕ) := (k*x q j e+t)%q
  let low (q j e t : ℕ) := x q j e+q*y q j e t
  let top (q j e t : ℕ) := q*x q j e+y q j e t
  let co : (B^2).Coprime (C^2) := ((Nat.coprime_self_add_right.mpr (Nat.coprime_one_right B)).pow_left 2).pow_right 2
  let num (j J e E t T z : ℕ) :=
    (Nat.chineseRemainder co (low B j e t) (low C J E T)).val+B^2*C^2*z
  ∃ j J e E t T z : ℕ, 0<j ∧ B*j≤2*k*B+k ∧ 0<J ∧ C*J≤2*k*C+k ∧
    e≤2 ∧ E≤2 ∧ t≤2*k ∧ T≤2*k ∧ (B≤6*k*(k+1) ∨ j=J) ∧
    N=num j J e E t T z ∧ N/B^(2*k-1)=top B j e t ∧ N/C^(2*k-1)=top C J E T

/-- For each length, the bases and all parameters in this search are bounded. -/
def H2 : Prop := ∀ b k j J e E t T z : ℕ, 2≤b → 2≤k →
  let B := b+1
  let C := B+1
  let x (q j e : ℕ) := (q*j+k)/(2*k)-e
  let y (q j e t : ℕ) := (k*x q j e+t)%q
  let low (q j e t : ℕ) := x q j e+q*y q j e t
  let top (q j e t : ℕ) := q*x q j e+y q j e t
  let co : (B^2).Coprime (C^2) := ((Nat.coprime_self_add_right.mpr (Nat.coprime_one_right B)).pow_left 2).pow_right 2
  let num (j J e E t T z : ℕ) :=
    (Nat.chineseRemainder co (low B j e t) (low C J E T)).val+B^2*C^2*z
  B≤6*k*(k+1) → 0<j → B*j≤2*k*B+k → 0<J → C*J≤2*k*C+k →
  e≤2 → E≤2 → t≤2*k → T≤2*k →
  let N := num j J e E t T z
  (b+3)^(2*k)≤N → N<b^(2*k+1) →
  N/B^(2*k-1)=top B j e t → N/C^(2*k-1)=top C J E T →
  ¬ (∀ i<4, NontrivPalindrome (b+i) N)

/-- On the unbounded bases there is a single common index for the two prefixes. -/
def H3 : Prop := ∀ b k j e E t T z : ℕ, 2≤b → 2≤k →
  let B := b+1
  let C := B+1
  let x (q j e : ℕ) := (q*j+k)/(2*k)-e
  let y (q j e t : ℕ) := (k*x q j e+t)%q
  let low (q j e t : ℕ) := x q j e+q*y q j e t
  let top (q j e t : ℕ) := q*x q j e+y q j e t
  let co : (B^2).Coprime (C^2) := ((Nat.coprime_self_add_right.mpr (Nat.coprime_one_right B)).pow_left 2).pow_right 2
  let num (j J e E t T z : ℕ) :=
    (Nat.chineseRemainder co (low B j e t) (low C J E T)).val+B^2*C^2*z
  6*k*(k+1)<B → 0<j → B*j≤2*k*B+k → C*j≤2*k*C+k →
  e≤2 → E≤2 → t≤2*k → T≤2*k →
  let N := num j j e E t T z
  (b+3)^(2*k)≤N → N<b^(2*k+1) →
  N/B^(2*k-1)=top B j e t → N/C^(2*k-1)=top C j E T →
  ¬ (∀ i<4, NontrivPalindrome (b+i) N)

theorem main : H1 → H2 → H3 → OMA.R_mo_268590_R1.H1 := by
  intro structureStep small large N b hb h5 odd lengths pals
  obtain ⟨k,keq⟩:=odd
  have degree : (b.digits N).length=2*k+1 := by omega
  have hk : 2≤k := by omega
  have lens (i:ℕ) (hi:i<4) := (lengths i hi).trans degree
  obtain ⟨j,J,e,E,t,T,z,j0,jc,J0,Jc,e2,E2,tk,Tk,split,eq,top,Top⟩ :=
    structureStep N b k hb hk lens pals
  have lower : (b+3)^(2*k)≤N := (Nat.lt_digits_length_iff (by omega : 1<b+3) N).mp (by have := lens 3 (by decide); omega)
  have upper : N<b^(2*k+1) := (Nat.digits_length_le_iff (by omega : 1<b) N).mp degree.le
  rcases le_or_gt (b+1) (6*k*(k+1)) with h|h
  · exact small b k j J e E t T z hb hk h j0 jc J0 Jc e2 E2 tk Tk
      (eq ▸ lower) (eq ▸ upper) (eq ▸ top) (eq ▸ Top) (eq ▸ pals)
  · obtain rfl := split.resolve_left (by omega)
    exact large b k j e E t T z hb hk h j0 jc Jc e2 E2 tk Tk
      (eq ▸ lower) (eq ▸ upper) (eq ▸ top) (eq ▸ Top) (eq ▸ pals)

theorem window {N b k : ℕ} (hb : 2≤b) (hk : 2≤k)
    (lo : (b+3)^(2*k)≤N) (hi : N<b^(2*k+1)) (h : OMA.R_mo_268590_R1.H1) :
    ¬ (∀ i<4, NontrivPalindrome (b+i) N) := by
  have lens (i:ℕ) (ii:i<4) : ((b+i).digits N).length=2*k+1 := by
    have p : (b+i)^(2*k)≤N := (Nat.pow_le_pow_left (by omega : b+i≤b+3) _).trans lo
    have q : N<(b+i)^(2*k+1) := hi.trans_le (Nat.pow_le_pow_left (by omega : b≤b+i) _)
    have l := (Nat.lt_digits_length_iff (by omega : 1<b+i) N).mpr p
    have u := (Nat.digits_length_le_iff (by omega : 1<b+i) N).mpr q
    omega
  have base : (b.digits N).length=2*k+1 := by simpa using lens 0 (by decide)
  exact h N b hb (by omega) ⟨k,by omega⟩ (fun i hi => (lens i hi).trans base.symm)

theorem converse (h : OMA.R_mo_268590_R1.H1) : H2 ∧ H3 := by
  constructor
  · intro b k j J e E t T z hb hk
    dsimp only
    intro _ _ _ _ _ _ _ _ _ lo hi _ _
    exact window hb hk lo hi h
  · intro b k j e E t T z hb hk
    dsimp only
    intro _ _ _ _ _ _ _ _ lo hi _ _
    exact window hb hk lo hi h

end OMA.R_mo_268590_R1_H1_R1
