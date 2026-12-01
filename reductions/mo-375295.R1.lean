import OMAStatements.S_mo_375295

/-!
# Four Pythagorean representations and symmetric pairs of squares

The offsets from the central square are x, y, x+y, and x+2y.
A pair of squares on opposite sides of the center reconstructs a couple
with twice the central hypotenuse. Normalizing modulo a prime gives a
finite obstruction to the remaining two-offset search.
-/

namespace OMA.R_mo_375295_R1

open OMA.S_mo_375295 (IsCouple)

private abbrev pairAt (c d : ℕ) : Prop :=
  ∃ u v : ℕ, 0 < v ∧ u^2 = c^2+d ∧ v^2+d = c^2

theorem reconstruct_pair {c d : ℕ} (hd : 0 < d) (h : pairAt c d) :
    ∃ a b, IsCouple (2*c) a b ∧ a*b=2*d := by
  obtain ⟨u,v,hv,hu,hl⟩ := h
  have hvu : v < u := by
    by_contra! h'
    have := Nat.pow_le_pow_left h' 2
    omega
  refine ⟨u-v,u+v,⟨by omega,by omega,?_⟩,?_⟩ <;>
    have hsub := Nat.sub_add_cancel hvu.le <;> nlinarith [congrArg (fun n : ℕ => n^2) hsub,
      congrArg (fun n : ℕ => n*v) hsub, congrArg (fun n : ℕ => n*(u-v)) hsub]

theorem offsets_of_couple {c a b : ℕ} (h : IsCouple c a b) : pairAt c (2*(a*b)) := by
  obtain ⟨_,hlt,hs⟩ := h
  have t := Nat.sub_add_cancel hlt.le
  refine ⟨a+b,b-a,by omega,by nlinarith,?_⟩
  nlinarith [congrArg (fun n : ℕ => n^2) t,congrArg (fun n : ℕ => n*a) t]

/-- Symmetric squares reconstruct a couple at the very same hypotenuse. -/
theorem reconstruct_same {c d : ℕ} (hd : 0 < d) (h : pairAt c d) :
    ∃ a b, IsCouple c a b ∧ 2*(a*b)=d := by
  obtain ⟨A,B,⟨hA,hAB,hyp⟩,area⟩ := reconstruct_pair hd h
  have eq4 : (A : ZMod 4)^2 + (B : ZMod 4)^2 = 0 := by
    have eq := congrArg (fun n : ℕ => (n : ZMod 4)) hyp
    push_cast at eq
    rw [eq, mul_pow, show (2 : ZMod 4)^2 = 0 by decide, zero_mul]
  have table : ∀ i j : ZMod 4, i^2+j^2=0 → (i=0 ∨ i=2) ∧ (j=0 ∨ j=2) := by decide +kernel
  obtain ⟨ha,hb⟩ := table _ _ eq4
  have even_of {u : ℕ} (e : (u : ZMod 4)=0 ∨ (u : ZMod 4)=2) : u=2*(u/2) := by
    rcases e with e|e <;> have he := congrArg ZMod.val e <;>
      simp only [ZMod.val_natCast, ZMod.val_zero, show (2 : ZMod 4).val=2 by decide] at he <;> omega
  let a := A/2
  let b := B/2
  have ha' : A=2*a := even_of ha
  have hb' : B=2*b := even_of hb
  rw [ha',hb'] at hyp area
  refine ⟨a,b,⟨by omega,by omega,?_⟩,?_⟩ <;> nlinarith

/-- Every offset in a symmetric pair at a square center is a multiple of 24. -/
theorem offset_multiple {c d : ℕ} (h : pairAt c d) : 24 ∣ d := by
  obtain ⟨u,v,_,hu,hv⟩ := h
  let squares : Finset (ZMod 48) := {0,1,4,9,16,25,33,36}
  have sq : ∀ z : ZMod 48, z^2 ∈ squares := by decide +kernel
  have table : ∀ a d : ZMod 48, a ∈ squares → a+d ∈ squares → a-d ∈ squares →
      d=0 ∨ d=24 := by decide +kernel
  have hu' : (u : ZMod 48)^2 = (c : ZMod 48)^2 + d := by simpa only [Nat.cast_pow, Nat.cast_add] using congrArg (fun n : ℕ => (n : ZMod 48)) hu
  have hv' : (v : ZMod 48)^2 + d = (c : ZMod 48)^2 := by simpa only [Nat.cast_pow, Nat.cast_add] using congrArg (fun n : ℕ => (n : ZMod 48)) hv
  have hh := table _ (d : ZMod 48) (sq c) (hu' ▸ sq u) (sub_eq_of_eq_add hv'.symm ▸ sq v)
  rcases hh with h|h <;> have he := congrArg ZMod.val h <;>
    simp only [ZMod.val_natCast, ZMod.val_zero, show (24 : ZMod 48).val=24 by decide] at he <;> omega

private theorem prod_inj {c a b j k : ℕ} (ha : IsCouple c a b) (hj : IsCouple c j k)
    (h : a*b=j*k) : (a,b)=(j,k) := by
  obtain ⟨_,ab,ac⟩ := ha
  obtain ⟨_,jk,jc⟩ := hj
  have eq : (a+b)^2=(j+k)^2 := by nlinarith
  have sum : a+b=j+k := (Nat.pow_left_inj (by decide : 2≠0)).mp eq
  have aux : (a : ℤ)*(b:ℤ)=(j:ℤ)*(k:ℤ) := by exact_mod_cast h
  have sum' : (a:ℤ)+(b:ℤ)=(j:ℤ)+(k:ℤ) := by exact_mod_cast sum
  have diff : ((a:ℤ)-j)*((a:ℤ)-k)=0 := by nlinarith [congrArg (fun z : ℤ => z*a) sum']
  rcases mul_eq_zero.mp diff with d | d <;> have := sub_eq_zero.mp d <;> congr 1 <;> omega

private abbrev residue {p : ℕ} (t : ZMod p) : Prop :=
  (∃ a : ZMod p, a^2=1+t) ∧ ∃ b : ZMod p, b^2=1-t

private theorem normalized {p : ℕ} [Fact p.Prime] {c d : ℕ} (hc : (c : ZMod p) ≠ 0)
    (h : pairAt c d) : residue ((d : ZMod p)/(c : ZMod p)^2) := by
  obtain ⟨u,v,_,hu,hv⟩ := h
  have ueq : (u : ZMod p)^2=(c : ZMod p)^2+d := by simpa only [Nat.cast_pow, Nat.cast_add] using congrArg (fun n : ℕ => (n : ZMod p)) hu
  have veq : (v : ZMod p)^2+(d : ZMod p)=(c : ZMod p)^2 := by simpa only [Nat.cast_pow, Nat.cast_add] using congrArg (fun n : ℕ => (n : ZMod p)) hv
  exact ⟨⟨(u : ZMod p)/c,by field_simp; linear_combination ueq⟩,
    ⟨(v : ZMod p)/c,by field_simp; linear_combination veq⟩⟩

private abbrev sieve (p : ℕ) : Prop :=
  ∀ x y : ZMod p, residue x → residue y → residue (x+y) → residue (x+2*y) → y=0 ∨ x+y=0

private theorem lift_sieve {p : ℕ} [Fact p.Prime] (s : sieve p) {c x y : ℕ}
    (a : pairAt c x) (b : pairAt c y) (d : pairAt c (x+y)) (e : pairAt c (x+2*y)) :
    p ∣ c*y*(x+y) := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  by_cases hc : (c : ZMod p)=0
  · simp [hc]
  have third := normalized hc d
  have fourth := normalized hc e
  push_cast at third fourth
  rw [add_div] at third fourth
  rw [mul_div_assoc] at fourth
  rcases s _ _ (normalized hc a) (normalized hc b) third fourth with h | h
  · simp [(div_eq_zero_iff.mp h).resolve_right (pow_ne_zero _ hc)]
  · rw [← add_div] at h
    simp [(div_eq_zero_iff.mp h).resolve_right (pow_ne_zero _ hc)]

private theorem sieve3 : sieve 3 := by
  let allowed : Finset (ZMod 3) := {0}
  have test : ∀ t : ZMod 3, residue t → t ∈ allowed := by decide +kernel
  have table : ∀ x y : ZMod 3, x ∈ allowed → y ∈ allowed → x+y ∈ allowed →
      x+2*y ∈ allowed → y=0 ∨ x+y=0 := by decide +kernel
  exact fun x y a b d e => table x y (test _ a) (test _ b) (test _ d) (test _ e)

private theorem sieve5 : sieve 5 := by
  let allowed : Finset (ZMod 5) := {0}
  have test : ∀ t : ZMod 5, residue t → t ∈ allowed := by decide +kernel
  have table : ∀ x y : ZMod 5, x ∈ allowed → y ∈ allowed → x+y ∈ allowed →
      x+2*y ∈ allowed → y=0 ∨ x+y=0 := by decide +kernel
  exact fun x y a b d e => table x y (test _ a) (test _ b) (test _ d) (test _ e)

private theorem sieve7 : sieve 7 := by
  let allowed : Finset (ZMod 7) := {0,1,6}
  have test : ∀ t : ZMod 7, residue t → t ∈ allowed := by decide +kernel
  have table : ∀ x y : ZMod 7, x ∈ allowed → y ∈ allowed → x+y ∈ allowed →
      x+2*y ∈ allowed → y=0 ∨ x+y=0 := by decide +kernel
  exact fun x y a b d e => table x y (test _ a) (test _ b) (test _ d) (test _ e)

private theorem sieve11 : sieve 11 := by
  let allowed : Finset (ZMod 11) := {0,3,8}
  have test : ∀ t : ZMod 11, residue t → t ∈ allowed := by decide +kernel
  have table : ∀ x y : ZMod 11, x ∈ allowed → y ∈ allowed → x+y ∈ allowed →
      x+2*y ∈ allowed → y=0 ∨ x+y=0 := by decide +kernel
  exact fun x y a b d e => table x y (test _ a) (test _ b) (test _ d) (test _ e)

private theorem sieve13 : sieve 13 := by
  let allowed : Finset (ZMod 13) := {0,2,11}
  have test : ∀ t : ZMod 13, residue t → t ∈ allowed := by decide +kernel
  have table : ∀ x y : ZMod 13, x ∈ allowed → y ∈ allowed → x+y ∈ allowed →
      x+2*y ∈ allowed → y=0 ∨ x+y=0 := by decide +kernel
  exact fun x y a b d e => table x y (test _ a) (test _ b) (test _ d) (test _ e)

private theorem sieve17 : sieve 17 := by
  let allowed : Finset (ZMod 17) := {0,1,3,14,16}
  have test : ∀ t : ZMod 17, residue t → t ∈ allowed := by decide +kernel
  have table : ∀ x y : ZMod 17, x ∈ allowed → y ∈ allowed → x+y ∈ allowed →
      x+2*y ∈ allowed → y=0 ∨ x+y=0 := by decide +kernel
  exact fun x y a b d e => table x y (test _ a) (test _ b) (test _ d) (test _ e)

private theorem sieve19 : sieve 19 := by
  let allowed : Finset (ZMod 19) := {0,3,4,15,16}
  have test : ∀ t : ZMod 19, residue t → t ∈ allowed := by decide +kernel
  have table : ∀ x y : ZMod 19, x ∈ allowed → y ∈ allowed → x+y ∈ allowed →
      x+2*y ∈ allowed → y=0 ∨ x+y=0 := by decide +kernel
  exact fun x y a b d e => table x y (test _ a) (test _ b) (test _ d) (test _ e)

private theorem sieve29 : sieve 29 := by
  let allowed : Finset (ZMod 29) := {0,5,6,8,21,23,24}
  have test : ∀ t : ZMod 29, residue t → t ∈ allowed := by decide +kernel
  have table : ∀ x y : ZMod 29, x ∈ allowed → y ∈ allowed → x+y ∈ allowed →
      x+2*y ∈ allowed → y=0 ∨ x+y=0 := by decide +kernel
  exact fun x y a b d e => table x y (test _ a) (test _ b) (test _ d) (test _ e)

private theorem sieve31 : sieve 31 := by
  let allowed : Finset (ZMod 31) := {0,1,4,7,13,18,24,27,30}
  have test : ∀ t : ZMod 31, residue t → t ∈ allowed := by decide +kernel
  have table : ∀ x y : ZMod 31, x ∈ allowed → y ∈ allowed → x+y ∈ allowed →
      x+2*y ∈ allowed → y=0 ∨ x+y=0 := by decide +kernel
  exact fun x y a b d e => table x y (test _ a) (test _ b) (test _ d) (test _ e)

private theorem sieve37 : sieve 37 := by
  let allowed : Finset (ZMod 37) := {0,2,8,10,11,26,27,29,35}
  have test : ∀ t : ZMod 37, residue t → t ∈ allowed := by decide +kernel
  have table : ∀ x y : ZMod 37, x ∈ allowed → y ∈ allowed → x+y ∈ allowed →
      x+2*y ∈ allowed → y=0 ∨ x+y=0 := by decide +kernel
  exact fun x y a b d e => table x y (test _ a) (test _ b) (test _ d) (test _ e)

private abbrev opposite {p : ℕ} (u : ZMod p) : Prop :=
  (∃ r : ZMod p, r^2=u) ∧ ∃ r : ZMod p, r^2 = -u

private theorem zero_pair {p c d : ℕ} (hc : (c : ZMod p)=0) (h : pairAt c d) :
    opposite (d : ZMod p) := by
  obtain ⟨u,v,_,hu,hv⟩ := h
  have he : (u : ZMod p)^2 = (c : ZMod p)^2 + d := by simpa only [Nat.cast_pow, Nat.cast_add] using congrArg (fun n : ℕ => (n : ZMod p)) hu
  have hf : (v : ZMod p)^2 + d = (c : ZMod p)^2 := by simpa only [Nat.cast_pow, Nat.cast_add] using congrArg (fun n : ℕ => (n : ZMod p)) hv
  rw [hc,zero_pow (by decide),zero_add] at he
  rw [hc,zero_pow (by decide)] at hf
  exact ⟨⟨u,he⟩,⟨v,by linear_combination hf⟩⟩

private abbrev atZero (p : ℕ) : Prop :=
  ∀ x y : ZMod p, opposite x → opposite y → opposite (x+y) → opposite (x+2*y) →
    y=0 ∨ x+y=0

private theorem absolute_sieve {p : ℕ} [hp : Fact p.Prime] (s : sieve p) (z : atZero p)
    {c x y : ℕ} (a : pairAt c x) (b : pairAt c y) (d : pairAt c (x+y)) (e : pairAt c (x+2*y)) :
    p ∣ y*(x+y) := by
  by_cases hit : p ∣ c
  · have hc := (ZMod.natCast_eq_zero_iff c p).mpr hit
    have h₃ := zero_pair hc d
    have h₄ := zero_pair hc e
    push_cast at h₃ h₄
    rcases z _ _ (zero_pair hc a) (zero_pair hc b) h₃ h₄ with h|h <;>
      rw [← ZMod.natCast_eq_zero_iff] <;> push_cast <;> simp [h]
  · exact (hp.out.dvd_mul.mp (by simpa only [Nat.mul_assoc] using lift_sieve s a b d e)).resolve_left hit

private theorem zero3 : atZero 3 := by
  let allowed : Finset (ZMod 3) := {0}
  have test : ∀ t : ZMod 3, opposite t → t ∈ allowed := by decide +kernel
  have table : ∀ x y : ZMod 3, x ∈ allowed → y ∈ allowed → x+y ∈ allowed →
      x+2*y ∈ allowed → y=0 ∨ x+y=0 := by decide +kernel
  exact fun x y a b d e => table x y (test _ a) (test _ b) (test _ d) (test _ e)

private theorem zero5 : atZero 5 := by
  let allowed : Finset (ZMod 5) := {0,1,4}
  have test : ∀ t : ZMod 5, opposite t → t ∈ allowed := by decide +kernel
  have table : ∀ x y : ZMod 5, x ∈ allowed → y ∈ allowed → x+y ∈ allowed →
      x+2*y ∈ allowed → y=0 ∨ x+y=0 := by decide +kernel
  exact fun x y a b d e => table x y (test _ a) (test _ b) (test _ d) (test _ e)

private theorem zero7 : atZero 7 := by
  let allowed : Finset (ZMod 7) := {0}
  have test : ∀ t : ZMod 7, opposite t → t ∈ allowed := by decide +kernel
  have table : ∀ x y : ZMod 7, x ∈ allowed → y ∈ allowed → x+y ∈ allowed →
      x+2*y ∈ allowed → y=0 ∨ x+y=0 := by decide +kernel
  exact fun x y a b d e => table x y (test _ a) (test _ b) (test _ d) (test _ e)

private theorem zero11 : atZero 11 := by
  let allowed : Finset (ZMod 11) := {0}
  have test : ∀ t : ZMod 11, opposite t → t ∈ allowed := by decide +kernel
  have table : ∀ x y : ZMod 11, x ∈ allowed → y ∈ allowed → x+y ∈ allowed →
      x+2*y ∈ allowed → y=0 ∨ x+y=0 := by decide +kernel
  exact fun x y a b d e => table x y (test _ a) (test _ b) (test _ d) (test _ e)

private theorem zero13 : atZero 13 := by
  let allowed : Finset (ZMod 13) := {0,1,3,4,9,10,12}
  have test : ∀ t : ZMod 13, opposite t → t ∈ allowed := by decide +kernel
  have table : ∀ x y : ZMod 13, x ∈ allowed → y ∈ allowed → x+y ∈ allowed →
      x+2*y ∈ allowed → y=0 ∨ x+y=0 := by decide +kernel
  exact fun x y a b d e => table x y (test _ a) (test _ b) (test _ d) (test _ e)

private theorem zero19 : atZero 19 := by
  let allowed : Finset (ZMod 19) := {0}
  have test : ∀ t : ZMod 19, opposite t → t ∈ allowed := by decide +kernel
  have table : ∀ x y : ZMod 19, x ∈ allowed → y ∈ allowed → x+y ∈ allowed →
      x+2*y ∈ allowed → y=0 ∨ x+y=0 := by decide +kernel
  exact fun x y a b d e => table x y (test _ a) (test _ b) (test _ d) (test _ e)

private theorem zero31 : atZero 31 := by
  let allowed : Finset (ZMod 31) := {0}
  have test : ∀ t : ZMod 31, opposite t → t ∈ allowed := by decide +kernel
  have table : ∀ x y : ZMod 31, x ∈ allowed → y ∈ allowed → x+y ∈ allowed →
      x+2*y ∈ allowed → y=0 ∨ x+y=0 := by decide +kernel
  exact fun x y a b d e => table x y (test _ a) (test _ b) (test _ d) (test _ e)

/-- Seven of the modular obstructions hold even when the center vanishes modulo the prime. -/
theorem offset_product_divisor {c x y : ℕ} (a : pairAt c x) (b : pairAt c y)
    (d : pairAt c (x+y)) (e : pairAt c (x+2*y)) : 8843835 ∣ y*(x+y) := by
  have d3 := @absolute_sieve 3 ⟨by decide⟩ sieve3 zero3 _ _ _ a b d e
  have d5 := @absolute_sieve 5 ⟨by decide⟩ sieve5 zero5 _ _ _ a b d e
  have d7 := @absolute_sieve 7 ⟨by decide⟩ sieve7 zero7 _ _ _ a b d e
  have d11 := @absolute_sieve 11 ⟨by decide⟩ sieve11 zero11 _ _ _ a b d e
  have d13 := @absolute_sieve 13 ⟨by decide⟩ sieve13 zero13 _ _ _ a b d e
  have d19 := @absolute_sieve 19 ⟨by decide⟩ sieve19 zero19 _ _ _ a b d e
  have d31 := @absolute_sieve 31 ⟨by decide⟩ sieve31 zero31 _ _ _ a b d e
  have d15 : 15 ∣ y*(x+y) := (show Nat.Coprime 3 5 by decide).mul_dvd_of_dvd_of_dvd d3 d5
  have d105 : 105 ∣ y*(x+y) := (show Nat.Coprime 15 7 by decide).mul_dvd_of_dvd_of_dvd d15 d7
  have d1155 : 1155 ∣ y*(x+y) := (show Nat.Coprime 105 11 by decide).mul_dvd_of_dvd_of_dvd d105 d11
  have d15015 : 15015 ∣ y*(x+y) := (show Nat.Coprime 1155 13 by decide).mul_dvd_of_dvd_of_dvd d1155 d13
  have d285285 : 285285 ∣ y*(x+y) := (show Nat.Coprime 15015 19 by decide).mul_dvd_of_dvd_of_dvd d15015 d19
  have d8843835 : 8843835 ∣ y*(x+y) := (show Nat.Coprime 285285 31 by decide).mul_dvd_of_dvd_of_dvd d285285 d31
  exact d8843835

private theorem tuple_offsets {c a b j k m n r t : ℕ}
    (ab : IsCouple c a b) (jk : IsCouple c j k) (mn : IsCouple c m n) (rt : IsCouple c r t)
    (nd : [(a,b),(j,k),(m,n),(r,t)].Nodup) (le₁ : a*b ≤ j*k)
    (sum : a*b+j*k=m*n) (last : r*t=m*n+j*k) :
    ∃ x y, 0<x ∧ x<y ∧ pairAt c x ∧ pairAt c y ∧ pairAt c (x+y) ∧ pairAt c (x+2*y) := by
  have neq : (a,b) ≠ (j,k) := by
    intro h
    exact (List.nodup_cons.mp nd).1 (by simp [h])
  have strict : a*b < j*k := lt_of_le_of_ne le₁ (fun h => neq (prod_inj ab jk h))
  let x := 2*(a*b)
  let y := 2*(j*k)
  have h₁ : pairAt c x := offsets_of_couple ab
  have h₂ : pairAt c y := offsets_of_couple jk
  have h₃ : pairAt c (x+y) := by
    rw [show x+y=2*(m*n) by dsimp [x,y]; omega]
    exact offsets_of_couple mn
  have h₄ : pairAt c (x+2*y) := by
    rw [show x+2*y=2*(r*t) by dsimp [x,y]; omega]
    exact offsets_of_couple rt
  exact ⟨x,y,by have ha := ab.1; have hb := lt_trans ha ab.2.1; dsimp [x]; positivity,
    by dsimp [x,y]; omega,h₁,h₂,h₃,h₄⟩

/-- Each symmetric pair supplies a positive ascending couple of the doubled hypotenuse. -/
def H1 : Prop :=
  ∀ c d : ℕ, 0 < d → (∃ u v : ℕ, 0 < v ∧ u^2=c^2+d ∧ v^2+d=c^2) →
    ∃ a b, IsCouple c a b ∧ 2*(a*b)=d

theorem reconstruction : H1 := fun _ _ hd h => reconstruct_same hd h

/-- The remaining search uses two positive ordered offsets and a necessary residue constraint. -/
def H2 : Prop :=
  ∃ c x y : ℕ, 0<c ∧ 0<x ∧ x<y ∧ 24 ∣ x ∧ 24 ∣ y ∧ 8843835 ∣ y*(x+y) ∧ 161320394235 ∣ c*y*(x+y) ∧
    ∀ d ∈ ({x,y,x+y,x+2*y} : Finset ℕ), ∃ u v : ℕ, 0<v ∧ u^2=c^2+d ∧ v^2+d=c^2

/-- Every solution to the four-couple system passes the restricted offset search. -/
theorem necessary : (type_of% @OMA.S_mo_375295.main) → H2 := by
  rintro ⟨c,a,b,j,k,m,n,r,t,hc,ab,jk,mn,rt,nd,le₁,_,_,sum,last⟩
  obtain ⟨x,y,hx,xy,h₁,h₂,h₃,h₄⟩ := tuple_offsets ab jk mn rt nd le₁ sum last
  refine ⟨c,x,y,hc,hx,xy,offset_multiple h₁,offset_multiple h₂,offset_product_divisor h₁ h₂ h₃ h₄,?_,?_⟩
  · let n := c*y*(x+y)
    have d3 : 3 ∣ n := @lift_sieve 3 ⟨by decide⟩ sieve3 _ _ _ h₁ h₂ h₃ h₄
    have d5 : 5 ∣ n := @lift_sieve 5 ⟨by decide⟩ sieve5 _ _ _ h₁ h₂ h₃ h₄
    have d7 : 7 ∣ n := @lift_sieve 7 ⟨by decide⟩ sieve7 _ _ _ h₁ h₂ h₃ h₄
    have d11 : 11 ∣ n := @lift_sieve 11 ⟨by decide⟩ sieve11 _ _ _ h₁ h₂ h₃ h₄
    have d13 : 13 ∣ n := @lift_sieve 13 ⟨by decide⟩ sieve13 _ _ _ h₁ h₂ h₃ h₄
    have d17 : 17 ∣ n := @lift_sieve 17 ⟨by decide⟩ sieve17 _ _ _ h₁ h₂ h₃ h₄
    have d19 : 19 ∣ n := @lift_sieve 19 ⟨by decide⟩ sieve19 _ _ _ h₁ h₂ h₃ h₄
    have d29 : 29 ∣ n := @lift_sieve 29 ⟨by decide⟩ sieve29 _ _ _ h₁ h₂ h₃ h₄
    have d31 : 31 ∣ n := @lift_sieve 31 ⟨by decide⟩ sieve31 _ _ _ h₁ h₂ h₃ h₄
    have d37 : 37 ∣ n := @lift_sieve 37 ⟨by decide⟩ sieve37 _ _ _ h₁ h₂ h₃ h₄
    have h1 : 1 ∣ n := one_dvd _
    have h3 : 3 ∣ n := (show Nat.Coprime 1 3 by decide).mul_dvd_of_dvd_of_dvd h1 d3
    have h15 : 15 ∣ n := (show Nat.Coprime 3 5 by decide).mul_dvd_of_dvd_of_dvd h3 d5
    have h105 : 105 ∣ n := (show Nat.Coprime 15 7 by decide).mul_dvd_of_dvd_of_dvd h15 d7
    have h1155 : 1155 ∣ n := (show Nat.Coprime 105 11 by decide).mul_dvd_of_dvd_of_dvd h105 d11
    have h15015 : 15015 ∣ n := (show Nat.Coprime 1155 13 by decide).mul_dvd_of_dvd_of_dvd h1155 d13
    have h255255 : 255255 ∣ n := (show Nat.Coprime 15015 17 by decide).mul_dvd_of_dvd_of_dvd h15015 d17
    have h4849845 : 4849845 ∣ n := (show Nat.Coprime 255255 19 by decide).mul_dvd_of_dvd_of_dvd h255255 d19
    have h140645505 : 140645505 ∣ n := (show Nat.Coprime 4849845 29 by decide).mul_dvd_of_dvd_of_dvd h4849845 d29
    have h4360010655 : 4360010655 ∣ n := (show Nat.Coprime 140645505 31 by decide).mul_dvd_of_dvd_of_dvd h140645505 d31
    have h161320394235 : 161320394235 ∣ n := (show Nat.Coprime 4360010655 37 by decide).mul_dvd_of_dvd_of_dvd h4360010655 d37
    exact h161320394235
  · intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    exacts [h₁,h₂,h₃,h₄]


set_option maxHeartbeats 2400000 in
/-- In row order the nine entries form a magic square with the original
hypotenuse squared at the center. All entries are distinct positive squares. -/
theorem magic_at_hypotenuse {c a b j k m n r t : ℕ}
    (ab : IsCouple c a b) (jk : IsCouple c j k) (mn : IsCouple c m n) (rt : IsCouple c r t)
    (nd : [(a,b),(j,k),(m,n),(r,t)].Nodup) (le₁ : a*b ≤ j*k)
    (sum : a*b+j*k=m*n) (last : r*t=m*n+j*k) : ∃ A B D E F G H I : ℕ,
    (∀ v ∈ [A,B,D,E,c^2,F,G,H,I], 0<v ∧ IsSquare v) ∧
    [A,B,D,E,c^2,F,G,H,I].Nodup ∧
    A+B+D=3*c^2 ∧ E+c^2+F=3*c^2 ∧ G+H+I=3*c^2 ∧
    A+E+G=3*c^2 ∧ B+c^2+H=3*c^2 ∧ D+F+I=3*c^2 ∧
    A+c^2+I=3*c^2 ∧ D+c^2+G=3*c^2 := by
  obtain ⟨x,y,hx,xy,h₁,h₂,h₃,h₄⟩ := tuple_offsets ab jk mn rt nd le₁ sum last
  have both (d : ℕ) (hd : pairAt c d) :
      (0<c^2+d ∧ IsSquare (c^2+d)) ∧ (0<c^2-d ∧ IsSquare (c^2-d)) := by
    obtain ⟨u,v,pos,hi,lo⟩ := hd
    have posv : 0<v^2 := pow_pos pos _
    have pc : 0<c^2 := by omega
    refine ⟨⟨by omega,⟨u,by rw [← hi,pow_two]⟩⟩,⟨by omega,⟨v,?_⟩⟩⟩
    have : c^2-d=v^2 := by omega
    exact this.trans (pow_two v)
  obtain ⟨px,mx⟩ := both x h₁
  obtain ⟨py,my⟩ := both y h₂
  obtain ⟨ps,ms⟩ := both (x+y) h₃
  obtain ⟨pt,mt⟩ := both (x+2*y) h₄
  have room : x+2*y < c^2 := by have := mt.1; omega
  have center : 0<c^2 ∧ IsSquare (c^2) := ⟨by omega,c,by rw [pow_two]⟩
  refine ⟨c^2+(x+y),c^2-(x+2*y),c^2+y,c^2-x,c^2+x,c^2-y,c^2+(x+2*y),c^2-(x+y),?_,?_,?_⟩
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [ps,mt,py,mx,center,px,my,pt,ms]
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,or_false,
      not_or,not_false_eq_true,and_true]
    repeat' constructor <;> omega
  · repeat' constructor <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_375295.main := by
  rintro reconstruct ⟨c,x,y,hc,hx,xy,_,_,_,_,pairs⟩
  obtain ⟨a,b,ab,p₁⟩ := reconstruct c x hx (pairs _ (by simp))
  obtain ⟨j,k,jk,p₂⟩ := reconstruct c y (by omega) (pairs _ (by simp))
  obtain ⟨m,n,mn,p₃⟩ := reconstruct c (x+y) (by omega) (pairs _ (by simp))
  obtain ⟨r,t,rt,p₄⟩ := reconstruct c (x+2*y) (by omega) (pairs _ (by simp))
  refine ⟨c,a,b,j,k,m,n,r,t,hc,ab,jk,mn,rt,?_,by omega,by omega,by omega,by omega,by omega⟩
  have distinct {i j k l : ℕ} (h : i*j < k*l) : (i,j) ≠ (k,l) := by
    rintro ⟨⟩
    omega
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    List.nodup_nil, not_false_eq_true, and_self, and_true, not_or]
  exact ⟨⟨distinct (by omega),distinct (by omega),distinct (by omega)⟩,
    ⟨distinct (by omega),distinct (by omega)⟩,distinct (by omega)⟩

end OMA.R_mo_375295_R1
