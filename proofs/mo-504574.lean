import OMAStatements.S_mo_504574

/-!
A 40-variable polynomial parametrization of SL₂(ℤ). The power reduction follows
L. Vaserstein, Annals of Mathematics 171 (2010), section 1.
Following the two-lower-shear idea in the desk note by @Zouhair2507,
the prime preparation acts on both sides by lower triangular elementary matrices.
The fixed power-reduction word uses 20 parameters by sharing one scalar
between two shears at each of its two five-parameter blocks. Two such words
recover every matrix up to sign. One redundant shear is eliminated at their
junction, leaving 39 parameters, and a final polynomial curve supplies the sign.
-/

namespace M504574

abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R

def up {R : Type*} [CommRing R] (t : R) : Mat R := !![1,t;0,1]

def low {R : Type*} [CommRing R] (t : R) : Mat R := !![1,0;t,1]

def signCurve {R : Type*} [CommRing R] (t : R) : Mat R :=
  (up t * low (-t) * up t) ^ 2

theorem up_det {R : Type*} [CommRing R] (t : R) : (up t).det = 1 := by
  simp [up, Matrix.det_fin_two]

theorem low_det {R : Type*} [CommRing R] (t : R) : (low t).det = 1 := by
  simp [low, Matrix.det_fin_two]

theorem signCurve_det {R : Type*} [CommRing R] (t : R) : (signCurve t).det = 1 := by
  simp [signCurve, Matrix.det_pow, Matrix.det_mul, up_det, low_det]

theorem sign_zero : signCurve (0 : ℤ) = 1 := by decide
theorem sign_one : signCurve (1 : ℤ) = -1 := by decide

/-- A division-free form of Vaserstein’s five-parameter block. -/
def phi {R : Type*} [CommRing R] (a b c d e : R) : Mat R :=
  let x := 1+a*e
  let w := 1+d*e
  let t := a+d+e*(a*d-b*c)
  let k := -t*(2+e*t)
  let l := 1+e*k
  !![x*x+l*(b*e)^2, e^2*(x*c+l*b*w-k);
     x*c+l*b*w+k, (c*e)^2+l*w^2]

private theorem phi_basic {R : Type*} [CommRing R] (x b c w e k l : R)
    (hl : l = 1 + e*k) (hk : e*k = 1 - (x*w-b*c*e^2)^2) :
    (x*x+l*(b*e)^2)*((c*e)^2+l*w^2) -
    (e^2*(x*c+l*b*w-k))*(x*c+l*b*w+k) = 1 := by
  calc
    _ = l * (x*w-b*c*e^2)^2 + (e*k)^2 := by ring
    _ = 1 := by rw [hl, hk]; ring

theorem phi_det {R : Type*} [CommRing R] (a b c d e : R) : (phi a b c d e).det = 1 := by
  simp only [phi, Matrix.det_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.of_apply]
  apply phi_basic <;> ring

theorem phi_hit (a b c d e : ℤ) (h : a+d+e*(a*d-b*c) = 0) :
    phi a b c d e =
    !![1+a*e,b*e^2;c,1+d*e] * !![1+a*e,c*e^2;b,1+d*e] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phi, h, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

noncomputable def enlarge {n : ℕ} (p : MvPolynomial (Fin n) ℤ) : MvPolynomial (Fin (n+1)) ℤ :=
  MvPolynomial.rename Fin.castSucc p

/-- The curve takes the two central signs at 0 and 1 while having determinant
one at every input. Thus a family covering up to sign costs only one extra variable. -/
theorem absorb_sign {n : ℕ} (F : Mat (MvPolynomial (Fin n) ℤ))
    (hd : ∀ x, (F.map (MvPolynomial.eval x)).det = 1)
    (hc : ∀ A : Mat ℤ, A.det = 1 →
      ∃ x, F.map (MvPolynomial.eval x) = A ∨ F.map (MvPolynomial.eval x) = -A) :
    ∃ f, OMA.S_mo_504574.Parametrizes (n+1) f := by
  let S := signCurve (MvPolynomial.X (Fin.last n) : MvPolynomial (Fin (n+1)) ℤ)
  refine ⟨S * F.map enlarge, ?_⟩
  have ev (x : Fin (n+1) → ℤ) :
      (S * F.map enlarge).map (MvPolynomial.eval x) =
      signCurve (x (Fin.last n)) * F.map (MvPolynomial.eval (x ∘ Fin.castSucc)) := by
    rw [Matrix.map_mul]
    congr 1
    · change (signCurve _).map _ = _
      unfold signCurve
      rw [Matrix.map_pow, Matrix.map_mul, Matrix.map_mul]
      congr 2 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [up, low, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j
      simp [Matrix.map_apply, enlarge, MvPolynomial.eval_rename]
  change Set.range (fun x => (S * F.map enlarge).map (MvPolynomial.eval x)) = _
  ext A
  constructor
  · rintro ⟨x,rfl⟩
    simpa [ev, Matrix.det_mul, signCurve_det] using hd (x ∘ Fin.castSucc)
  · intro ha
    obtain ⟨x, hx | hx⟩ := hc A ha
    · refine ⟨Fin.snoc x 0, ?_⟩
      simpa [ev, Function.comp_def, Fin.snoc, sign_zero] using hx
    · refine ⟨Fin.snoc x 1, ?_⟩
      simp [ev, Function.comp_def, hx, sign_one]

private theorem primeAP (r q : ℤ) (hq : q ≠ 0) (h : IsCoprime r q) :
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ≡ r [ZMOD q] := by
  obtain ⟨p, -, hp, he⟩ := Nat.forall_exists_prime_gt_and_zmodEq 1
    (Int.natAbs_ne_zero.mpr hq) (h.of_isCoprime_of_dvd_right Int.natAbs_dvd_self)
  exact ⟨p, hp, Int.modEq_natAbs.mp he⟩

private theorem prime_three_for (c k : ℤ) (hk : k ≠ 0) (h : IsCoprime c k) :
    ∃ (p : ℕ) (u : ℤ), p.Prime ∧ p % 4 = 3 ∧
      ((p : ℤ) = c+u*k ∨ (p : ℤ) = -(c+u*k)) := by
  obtain ⟨u, hu⟩ : ∃ u : ℤ, (c+u*k)%2 = 1 := by
    by_cases ho : c%2=1
    · exact ⟨0, by simpa using ho⟩
    · have hok : k%2=1 := by
        by_contra hc
        obtain ⟨x,y,hxy⟩ := h
        have := congrArg (fun z : ℤ => z % 2) hxy
        change (x*c+y*k)%2 = 1%2 at this
        rw [Int.add_emod, Int.mul_emod x c, Int.mul_emod y k] at this
        rw [show c%2=0 by omega, show k%2=0 by omega] at this
        norm_num at this
      exact ⟨1, by simp; omega⟩
  let z := c+u*k
  have hz : IsCoprime z k := by
    obtain ⟨x,y,hxy⟩ := h
    exact ⟨x,y-x*u,by dsimp [z]; linear_combination hxy⟩
  have findPrime (r : ℤ) (hr : r%4=3) (hcop : IsCoprime r k) :
      ∃ p : ℕ, p.Prime ∧ p%4=3 ∧ (p : ℤ) ≡ r [ZMOD k] := by
    have hfour : IsCoprime r 4 := ⟨-1,(r+1)/4,by omega⟩
    obtain ⟨p,hp,he⟩ := primeAP r (4*k) (mul_ne_zero (by decide) hk) (hfour.mul_right hcop)
    have he4 := he.of_dvd (dvd_mul_right 4 k)
    change (p : ℤ)%4 = r%4 at he4
    exact ⟨p,hp,by omega,he.of_dvd (dvd_mul_left k 4)⟩
  by_cases hz4 : z%4=3
  · obtain ⟨p,hp,h4,hpk⟩ := findPrime z hz4 hz
    obtain ⟨t,ht⟩ := hpk.dvd
    exact ⟨p,u-t,hp,h4,Or.inl (by dsimp [z] at ht; linear_combination -ht)⟩
  · have hn : (-z)%4=3 := by change z%2=1 at hu; omega
    obtain ⟨p,hp,h4,hpk⟩ := findPrime (-z) hn hz.neg_left
    obtain ⟨t,ht⟩ := hpk.dvd
    exact ⟨p,u+t,hp,h4,Or.inr (by dsimp [z] at ht; linear_combination -ht)⟩

-- For p = 3 mod 4, raising to (p+1)/4 gives a square root up to sign.
private theorem square_or_neg_square (p : ℕ) [Fact p.Prime] (hp : p%4=3) (a : ZMod p) :
    ∃ r : ZMod p, a=r^2 ∨ a=-(r^2) := by
  by_cases ha : a=0
  · exact ⟨0, Or.inl (by simp [ha])⟩
  let r := a^(p/4+1)
  have hh : (r^2)^2 = a^2 := by
    calc
      (r^2)^2 = a^((p/4+1)*2*2) := by simp only [r,pow_mul]
      _ = a^((p-1)+2) := by congr 1; omega
      _ = a^2 := by rw [pow_add, ZMod.pow_card_sub_one_eq_one ha, one_mul]
  exact ⟨r, by rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h | h
               · exact Or.inl h.symm
               · exact Or.inr (by rw [h,neg_neg])⟩

theorem find_square (a c k : ℤ) (h : IsCoprime c k) :
    ∃ u v r s : ℤ, s^2=1 ∧ a+v*(c+u*k)=s*r^2 := by
  by_cases hk : k=0
  · subst k
    obtain ⟨x,y,hxy⟩ := h
    refine ⟨0,-a*x,0,1,by decide,?_⟩
    simp at hxy ⊢
    linear_combination -a*hxy
  obtain ⟨p,u,hp,h4,hpu⟩ := prime_three_for c k hk h
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ := square_or_neg_square p h4 (a : ZMod p)
  obtain ⟨z,hz⟩ := ZMod.intCast_surjective r
  obtain ⟨s,hs,hh⟩ : ∃ s : ℤ, s^2=1 ∧ (a : ZMod p)=((s*z^2 : ℤ) : ZMod p) := by
    rcases hr with hr|hr
    · exact ⟨1,by decide, by simpa [hz] using hr⟩
    · exact ⟨-1,by decide, by simpa [hz] using hr⟩
  obtain ⟨v,hv⟩ := (ZMod.intCast_eq_intCast_iff _ _ _).mp hh |>.symm.dvd
  rcases hpu with eq|eq
  · exact ⟨u,-v,z,s,hs,by rw [eq] at hv; linear_combination hv⟩
  · exact ⟨u,v,z,s,hs,by rw [eq] at hv; linear_combination hv⟩

abbrev G := Matrix.SpecialLinearGroup (Fin 2) ℤ

def upper (z : ℤ) : G := ⟨up z,up_det z⟩
def lower (z : ℤ) : G := ⟨low z,low_det z⟩
def block (x : Fin 5 → ℤ) : G := ⟨phi (x 0) (x 1) (x 2) (x 3) (x 4),phi_det ..⟩

theorem rightU0 (A : G) (z : ℤ) (i : Fin 2) : (A * upper z).1 i 0 = A.1 i 0 := by
  change (A.1 * up z) i 0 = _
  simp [up,Matrix.mul_apply,Fin.sum_univ_two]
theorem rightU1 (A : G) (z : ℤ) (i : Fin 2) : (A * upper z).1 i 1 = A.1 i 0*z+A.1 i 1 := by
  change (A.1 * up z) i 1 = _
  simp [up,Matrix.mul_apply,Fin.sum_univ_two]
theorem rightL0 (A : G) (z : ℤ) (i : Fin 2) : (A * lower z).1 i 0 = A.1 i 0+A.1 i 1*z := by
  change (A.1 * low z) i 0 = _
  simp [low,Matrix.mul_apply,Fin.sum_univ_two]
theorem rightL1 (A : G) (z : ℤ) (i : Fin 2) : (A * lower z).1 i 1 = A.1 i 1 := by
  change (A.1 * low z) i 1 = _
  simp [low,Matrix.mul_apply,Fin.sum_univ_two]

theorem lower_add (a b : ℤ) : lower a * lower b = lower (a+b) := by
  apply Subtype.ext
  change low a * low b = low (a+b)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [low, Matrix.mul_apply, Fin.sum_univ_two]

theorem upper_add (a b : ℤ) : upper a * upper b = upper (a+b) := by
  apply Subtype.ext
  change up a * up b = up (a+b)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [up, Matrix.mul_apply, Fin.sum_univ_two,add_comm]

private theorem block_transfer (B : G) (j s e h : ℤ)
    (h00 : B.1 0 0 = 1 + s*j*e)
    (h01 : B.1 0 1 = -h*e^2) :
    ∃ p : Fin 5 → ℤ, p 1=h ∧ (B*block p).1 1 0 = h ∧
      (B*block p).1 1 1 = 1+s*j*e := by
  let c := B.1 1 0
  let d := B.1 1 1
  have hdet := B.2
  change B.1.det = 1 at hdet
  rw [Matrix.det_fin_two, h00, h01] at hdet
  change (1+s*j*e)*d - -h*e^2*c = 1 at hdet
  let z := -s*j*d-h*e*c
  have hz : d = 1+z*e := by dsimp [z]; linear_combination hdet
  have hpar : z+s*j+e*(z*(s*j)-h*(-c))=0 := by
    dsimp [z]
    linear_combination -(s*j)*hdet
  refine ⟨![z,h,-c,s*j,e], rfl, ?_⟩
  have heval : (block ![z,h,-c,s*j,e]).1 =
      !![d,h*e^2;-c,1+s*j*e] * !![d,-c*e^2;h,1+s*j*e] := by
    change phi z h (-c) (s*j) e = _
    rw [phi_hit _ _ _ _ _ hpar, ← hz]
  have hinv : !![d,h*e^2;-c,1+s*j*e] = (B⁻¹).1 := by
    ext i j'
    fin_cases i <;> fin_cases j' <;>
      simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, c, d, h00, h01]
  change (B.1 * (block _).1) 1 0 = h ∧ (B.1 * (block _).1) 1 1 = _
  rw [heval,hinv,← mul_assoc,← Matrix.SpecialLinearGroup.coe_mul,mul_inv_cancel]
  simp

/-- Strip a factor e from a row (1+ae, ce). The two upper shears adjoining
the polynomial block use w=k·p₁ and y=k·v, so they share the parameter k. -/
theorem row_transfer (A : G) (a c e : ℤ)
    (h00 : A.1 0 0 = 1+a*e) (h01 : A.1 0 1 = c*e) :
    ∃ (u v w : ℤ) (p : Fin 5 → ℤ) (y z s : ℤ),
      s^2=1 ∧ (∃ k : ℤ, w=k*p 1 ∧ y=k*v) ∧
      let B := A*upper u*lower v*upper w*block p*upper y*lower z
      B.1 1 0 = s*c ∧ B.1 1 1 = 1+a*e := by
  have hd := A.2
  change A.1.det=1 at hd
  rw [Matrix.det_fin_two,h00,h01] at hd
  have hc : IsCoprime c (1+a*e) := ⟨-e*A.1 1 0,A.1 1 1,by linear_combination hd⟩
  obtain ⟨u,v,r,s,hs,hv⟩ := find_square a c (1+a*e) hc
  let t := c+u*(1+a*e)
  change a+v*t=s*r^2 at hv
  let B := A*upper (e*u)*lower v*upper (-t*e)
  have hB₀ : B.1 0 0 = 1+s*r*(r*e) := by
    simp only [B,rightU0,rightU1,rightL0,h00,h01]
    dsimp [t] at hv
    linear_combination e*hv
  have hB₁ : B.1 0 1 = -(s*t)*(r*e)^2 := by
    simp only [B,rightU0,rightU1,rightL0,rightL1,h00,h01]
    dsimp [t] at hv ⊢
    linear_combination -((c+u*(1+a*e))*e^2)*hv
  obtain ⟨p,hp1,hp,hq⟩ := block_transfer B r s (r*e) (s*t) hB₀ hB₁
  refine ⟨e*u,v,-t*e,p,-s*e*v,-s*u,s,hs,⟨-s*e,by rw [hp1]; linear_combination (t*e)*hs,rfl⟩,?_⟩
  change (((B*block p)*upper _)*lower _).1 1 0 = _ ∧ (((B*block p)*upper _)*lower _).1 1 1 = _
  have hf : 1+s*r*(r*e)+(s*t)*(-s*e*v) = 1+a*e := by
    linear_combination -e*hv - (t*e*v)*hs
  have hf' : s*t*(-s*e*v)+(1+s*r*(r*e))=1+a*e := by linarith only [hf]
  simp only [rightU0,rightU1,rightL0,rightL1,hp,hq,hf',and_true]
  dsimp [t]
  ring

private theorem primeLarge (r q : ℤ) (N : ℕ) (hq : q ≠ 0) (h : IsCoprime r q) :
    ∃ p : ℕ, p>N ∧ p.Prime ∧ (p : ℤ) ≡ r [ZMOD q] := by
  obtain ⟨p,hN,hp,he⟩ := Nat.forall_exists_prime_gt_and_zmodEq N
    (Int.natAbs_ne_zero.mpr hq) (h.of_isCoprime_of_dvd_right Int.natAbs_dvd_self)
  exact ⟨p,hN,hp,Int.modEq_natAbs.mp he⟩

/-- Choose p = a+bu prime and larger than 4φ(|b|). Choose the second prime q
congruent to c+du modulo p and to -1 modulo 4φ(|b|). With n=(q-1)/2,
Euler gives the first power congruence and Fermat gives the second up to sign. -/
theorem prepare (a b c d : ℤ) (hd : a*d-b*c=1) :
    ∃ (u v : ℤ) (n : ℕ),
      let x := a+b*u
      let y := c+d*u+v*x
      (x^(n+1) ≡ 1 [ZMOD b] ∨ x^(n+1) ≡ -1 [ZMOD b]) ∧
      (x^n ≡ 1 [ZMOD y] ∨ x^n ≡ -1 [ZMOD y]) := by
  by_cases hb : b=0
  · subst b
    simp at hd
    refine ⟨0,0,0,?_,Or.inl (by simp)⟩
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hd with h|h <;> simp [h.1]
  let m := b.natAbs.totient
  have hm : 0 < m := Nat.totient_pos.mpr (Int.natAbs_pos.mpr hb)
  have hab : IsCoprime a b := ⟨d,-c,by linear_combination hd⟩
  obtain ⟨p,hpm,hp,hpa⟩ := primeLarge a b (4*m) hb hab
  obtain ⟨u,hu⟩ := hpa.symm.dvd
  have heq : a+b*u=(p : ℤ) := by linarith
  have hcop : (4*m).Coprime p := (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega) hpm)).symm
  have hic : IsCoprime (4*(m : ℤ)) (p : ℤ) := by exact_mod_cast Nat.isCoprime_iff_coprime.mpr hcop
  obtain ⟨j,k,hjk⟩ := hic
  let z := c+d*u
  have hzd : (p : ℤ)*d-b*z=1 := by dsimp [z]; rw [← heq]; linear_combination hd
  let r := -1+(z+1)*j*(4*m)
  have hr : r = z - (z+1)*k*p := by dsimp [r]; linear_combination (z+1)*hjk
  have hrc : IsCoprime r (4*(m : ℤ)) := ⟨-1,(z+1)*j,by dsimp [r]; ring⟩
  have hrp : IsCoprime r p := ⟨-b,d-b*(z+1)*k,by rw [hr]; linear_combination hzd⟩
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp.pos
  obtain ⟨q,hqpos,hq,hqr⟩ := primeLarge r ((4*m)*(p : ℤ)) 3 (by positivity) (hrc.mul_right hrp)
  obtain ⟨t,ht⟩ := hqr.symm.dvd
  have hqform : (q : ℤ) = (4*m)*((z+1)*j+p*t)-1 := by dsimp [r] at ht; linear_combination ht
  have hqmod : q%4=3 := by
    have h4 : (q : ℤ) = 4*((m : ℤ)*((z+1)*j+p*t))-1 := by linear_combination hqform
    omega
  have hqform' : (q : ℤ) = z + ((4*m)*t-(z+1)*k)*p := by rw [hr] at ht; linear_combination ht
  let n := (q-1)/2
  have hn : 2*n=q-1 := by dsimp [n]; omega
  have hmdiv : m ∣ n+1 := by
    have h' : (m : ℤ) ∣ ((n+1 : ℕ) : ℤ) := by
      refine ⟨2*((z+1)*j+p*t),?_⟩
      have hqn : (2 : ℤ)*n = (q : ℤ)-1 := by omega
      push_cast
      linarith only [hqn,hqform,show 4*(m : ℤ)*((z+1)*j+p*t)=2*(m*(2*((z+1)*j+p*t))) by ring]
    exact_mod_cast h'
  have hpb : p.Coprime b.natAbs := by
    have h : IsCoprime (p : ℤ) b := ⟨d,-z,by linear_combination hzd⟩
    exact Nat.isCoprime_iff_coprime.mp (h.of_isCoprime_of_dvd_right Int.natAbs_dvd_self)
  have hpow : (p : ℤ)^m ≡ 1 [ZMOD b] := by
    apply Int.modEq_natAbs.mp
    exact_mod_cast (Nat.ModEq.pow_totient hpb)
  obtain ⟨l,hl⟩ := hmdiv
  have hpwr : (p : ℤ)^(n+1) ≡ 1 [ZMOD b] := by simpa [hl,pow_mul] using hpow.pow l
  have hqp : IsCoprime (p : ℤ) q := ⟨d+b*((4*m)*t-(z+1)*k),-b,by rw [hqform']; linear_combination hzd⟩
  let _ : Fact q.Prime := ⟨hq⟩
  have hf := Int.ModEq.pow_card_sub_one_eq_one hq hqp
  rw [← hn, mul_comm, pow_mul] at hf
  have hf' := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hf
  push_cast at hf'
  have hh : ((p : ZMod q)^n)^2 = (1 : ZMod q)^2 := by simpa using hf'
  refine ⟨u,(4*m)*t-(z+1)*k,n,?_⟩
  dsimp only
  rw [heq,← hqform']
  refine ⟨Or.inl hpwr,?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h|h
  · exact Or.inl ((ZMod.intCast_eq_intCast_iff _ _ _).mp (by simpa using h))
  · exact Or.inr ((ZMod.intCast_eq_intCast_iff _ _ _).mp (by simpa using h))

def swapM {R : Type*} (A : Mat R) : Mat R := !![A 1 1,A 1 0;A 0 1,A 0 0]

def flip (A : G) : G := ⟨swapM A.1,by
  have h := A.2
  rw [Matrix.det_fin_two] at h
  simpa [swapM,Matrix.det_fin_two,mul_comm] using h⟩

theorem flip_mul (A B : G) : flip (A*B) = flip A * flip B := by
  apply Subtype.ext
  change swapM (A.1*B.1) = swapM A.1 * swapM B.1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swapM,Matrix.mul_apply,Fin.sum_univ_two,add_comm]

theorem flip_upper (x : ℤ) : flip (upper x) = lower x := by rfl
theorem flip_lower (x : ℤ) : flip (lower x) = upper x := by rfl
theorem flip_flip (A : G) : flip (flip A) = A := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

-- Cayley–Hamilton in coordinates gives A^n = fI + gA.
theorem powers_data (A : G) (n : ℕ) : ∃ f g : ℤ,
    (A^n).1 0 0 = f+g*A.1 0 0 ∧ (A^n).1 0 1 = g*A.1 0 1 ∧
    (A^n).1 1 0 = g*A.1 1 0 ∧ (A^n).1 1 1 = f+g*A.1 1 1 := by
  induction n with
  | zero => exact ⟨1,0,by simp⟩
  | succ n ih =>
    obtain ⟨f,g,ha,hb,hc,hd⟩ := ih
    have hdet := A.2
    rw [Matrix.det_fin_two] at hdet
    refine ⟨-g,f+g*(A.1 0 0+A.1 1 1),?_⟩
    rw [pow_succ]
    change (A.1^(n : ℕ)*A.1) 0 0 = _ ∧ (A.1^n*A.1) 0 1 = _ ∧
      (A.1^n*A.1) 1 0 = _ ∧ (A.1^n*A.1) 1 1 = _
    change (A.1^n) 0 0 = _ at ha
    change (A.1^n) 0 1 = _ at hb
    change (A.1^n) 1 0 = _ at hc
    change (A.1^n) 1 1 = _ at hd
    simp only [Matrix.mul_apply,Fin.sum_univ_two,ha,hb,hc,hd]
    exact ⟨by linear_combination -g*hdet, by ring, by ring, by linear_combination -g*hdet⟩

theorem powers_mod (A : G) (n : ℕ) : (A^n).1 0 0 ≡ (A.1 0 0)^n [ZMOD A.1 0 1] := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih.dvd
    apply Int.modEq_of_dvd
    refine ⟨k*A.1 0 0-(A^n).1 1 0,?_⟩
    rw [pow_succ' A]
    change _ - (A.1*(A^n).1) 0 0 = _
    rw [Matrix.mul_apply,Fin.sum_univ_two,pow_succ]
    linear_combination (A.1 0 0)*hk

def word (x : Fin 20 → ℤ) : G :=
  upper (x 0)*lower (x 1)*upper (x 2*x 4)*block (fun i => x ⟨3+i.val,by omega⟩)*
  upper (x 2*x 1)*lower (x 8)*upper (x 9)*lower (x 10*x 12)*
  flip (block (fun i => x ⟨11+i.val,by omega⟩))*
  lower (x 10*x 9)*upper (x 16)*lower (x 17)*upper (x 18)*lower (x 19)

/-- When the top left entry raised to n is a unit sign modulo the top right
entry, a fixed 20-parameter word reduces the entire power A^n to a sign. -/
theorem power_word (A : G) (n : ℕ)
    (h : (A.1 0 0)^n ≡ 1 [ZMOD A.1 0 1] ∨ (A.1 0 0)^n ≡ -1 [ZMOD A.1 0 1]) :
    ∃ x : Fin 20 → ℤ, A^n * word x = 1 ∨ A^n * word x = -1 := by
  let M := A^n
  let z := M.1 0 0
  let b := A.1 0 1
  obtain ⟨f,g,ha,hb,hc,hd⟩ := powers_data A n
  have hdet := M.2
  rw [Matrix.det_fin_two] at hdet
  have hdiv : g ∣ (z-1)*(z+1) := by
    refine ⟨z*(A.1 0 0-A.1 1 1)+b*M.1 1 0,?_⟩
    change z=f+g*A.1 0 0 at ha
    change M.1 1 1 = f+g*A.1 1 1 at hd
    change M.1 0 1 = g*b at hb
    change z*M.1 1 1-M.1 0 1*M.1 1 0=1 at hdet
    rw [hd,hb] at hdet
    linear_combination hdet+z*ha
  -- Split the off-diagonal multiplier between z-1 and z+1.
  obtain ⟨e,E,⟨j,hj⟩,⟨k,hk⟩,hg⟩ := exists_dvd_and_dvd_of_dvd_mul hdiv
  obtain ⟨u,v,w,p,y,t,s,hs,⟨m,hmw,hmy⟩,ht₀,ht₁⟩ := row_transfer M j (E*b) e
    (by change z=_; linear_combination hj) (by rw [hb,hg]; dsimp [b]; ring)
  let B := M*upper u*lower v*upper w*block p*upper y*lower t
  change B.1 1 0 = s*(E*b) at ht₀
  change B.1 1 1 = 1+j*e at ht₁
  have hB : B.1 1 1=z := by linear_combination ht₁-hj
  let C := -(flip B)
  have hC₀ : C.1 0 0=1+(-k)*E := by change -(B.1 1 1)=_; rw [hB]; linear_combination -hk
  have hC₁ : C.1 0 1=(-s*b)*E := by change -(B.1 1 0)=_; rw [ht₀]; ring
  obtain ⟨U,V,W,P,Y,T,S,hS,⟨N,hNW,hNY⟩,hT₀,hT₁⟩ := row_transfer C (-k) (-s*b) E hC₀ hC₁
  let D := B*lower U*upper V*lower W*flip (block P)*lower Y*upper T
  have trans : C*upper U*lower V*upper W*block P*upper Y*lower T = -(flip D) := by
    simp only [D,C,flip_mul,flip_flip,flip_upper,flip_lower,neg_mul]
  rw [trans] at hT₀ hT₁
  change -(D.1 0 1) = S*(-s*b) at hT₀
  change -(D.1 0 0) = 1+-k*E at hT₁
  let sign := S*s
  have hsign : sign^2=1 := by simp [sign,mul_pow,hS,hs]
  have hD₀ : D.1 0 0=z := by linear_combination -hT₁-hk
  have hD₁ : D.1 0 1=sign*b := by dsimp [sign]; linear_combination -hT₀
  obtain ⟨o, ho, hmod⟩ : ∃ o : ℤ, (o=1 ∨ o= -1) ∧ z ≡ o [ZMOD b] := by
    rcases h with h|h
    · exact ⟨1,Or.inl rfl,(powers_mod A n).trans h⟩
    · exact ⟨-1,Or.inr rfl,(powers_mod A n).trans h⟩
  have ho2 : o^2=1 := by rcases ho with rfl|rfl <;> decide
  obtain ⟨l,hl⟩ := hmod.dvd
  let l₁ := sign*l
  let D₁ := D*lower l₁
  have h₁ : D₁.1 0 0=o := by
    simp only [D₁,rightL0,hD₀,hD₁,l₁]
    linear_combination (b*l)*hsign - hl
  let l₂ := -o*(sign*b)
  let D₂ := D₁*upper l₂
  have h₂ : D₂.1 0 0=o := by simpa only [D₂,rightU0] using h₁
  have h₃ : D₂.1 0 1=0 := by
    simp only [D₂,rightU1,h₁,D₁,rightL1,hD₁,l₂]
    linear_combination -(sign*b)*ho2
  have h₄ : D₂.1 1 1=o := by
    have det := D₂.2
    rw [Matrix.det_fin_two,h₂,h₃] at det
    linear_combination o*det-(D₂.1 1 1)*ho2
  let l₃ := -o*D₂.1 1 0
  have h₅ : (D₂*lower l₃).1 1 0=0 := by
    rw [rightL0,h₄]
    dsimp [l₃]
    linear_combination -(D₂.1 1 0)*ho2
  let x : Fin 20 → ℤ := ![u,v,m,p 0,p 1,p 2,p 3,p 4,t+U,V,N,
    P 0,P 1,P 2,P 3,P 4,T,l₁,l₂,l₃]
  have hpvec : (fun i : Fin 5 => x ⟨3+i.val,by omega⟩)=p := by funext i; fin_cases i <;> rfl
  have hPvec : (fun i : Fin 5 => x ⟨11+i.val,by omega⟩)=P := by funext i; fin_cases i <;> rfl
  have he : A^n*word x = D₂*lower l₃ := by
    unfold word
    rw [hpvec,hPvec]
    change M*(upper u*lower v*upper (m*p 1)*block p*upper (m*v)*lower (t+U)*upper V*
      lower (N*P 1)*flip (block P)*lower (N*V)*upper T*lower l₁*upper l₂*lower l₃) = _
    rw [← hmw,← hmy,← hNW,← hNY]
    simp only [D₂,D₁,D,B,← lower_add, mul_assoc]
  refine ⟨x,?_⟩
  rw [he]
  have diag : (D₂*lower l₃).1 = !![o,0;0,o] := by
    ext i j'
    fin_cases i <;> fin_cases j' <;> simp [h₅,rightL0,rightL1,h₂,h₃,h₄]
  rcases ho with rfl|rfl
  · exact Or.inl (Subtype.ext (diag.trans (by decide)))
  · exact Or.inr (Subtype.ext (diag.trans (by decide)))

def tweak (x : Fin 20 → ℤ) (h t : ℤ) (i : Fin 20) : ℤ :=
  if i=0 then h+x 0 else if i=19 then x 19+t else x i

theorem tweak_word (x : Fin 20 → ℤ) (h t : ℤ) :
    word (tweak x h t) = upper h * word x * lower t := by
  have b₁ : (fun i : Fin 5 => tweak x h t ⟨3+i.val,by omega⟩) =
      (fun i : Fin 5 => x ⟨3+i.val,by omega⟩) := by
    funext i; fin_cases i <;> rfl
  have b₂ : (fun i : Fin 5 => tweak x h t ⟨11+i.val,by omega⟩) =
      (fun i : Fin 5 => x ⟨11+i.val,by omega⟩) := by
    funext i; fin_cases i <;> rfl
  simp only [word,b₁,b₂]
  simp [tweak, ← upper_add, ← lower_add, mul_assoc]

def upTo (a b : G) : Prop := a=b ∨ a= -b

theorem upTo_inv {a b : G} (h : upTo a b) : upTo a⁻¹ b⁻¹ := by
  rcases h with rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr (by simp)

theorem upTo_transp {a b : G} (h : upTo a b) : upTo a.transpose b.transpose := by
  rcases h with rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem upTo_mul {a b c d : G} (h : upTo a b) (h' : upTo c d) : upTo (a*c) (b*d) := by
  rcases h with rfl|rfl <;> rcases h' with rfl|rfl <;> simp [upTo]

theorem inv_power_word (A : G) (n : ℕ) (first last : ℤ)
    (h : (A.1 0 0)^n ≡ 1 [ZMOD A.1 0 1] ∨ (A.1 0 0)^n ≡ -1 [ZMOD A.1 0 1]) :
    ∃ x : Fin 20 → ℤ, upTo (word x) (upper first * (A^n)⁻¹ * lower last) := by
  obtain ⟨x,hx⟩ := power_word A n h
  refine ⟨tweak x first last,?_⟩
  rw [tweak_word]
  apply upTo_mul _ (Or.inl rfl)
  apply upTo_mul (Or.inl rfl)
  rcases hx with hx|hx
  · exact Or.inl (by simpa using congrArg (fun g : G => (A^n)⁻¹*g) hx)
  · exact Or.inr (by simpa using congrArg (fun g : G => (A^n)⁻¹*g) hx)

theorem tr_mul (a b : G) : (a*b).transpose=b.transpose*a.transpose := by
  apply Subtype.ext
  exact Matrix.transpose_mul _ _

theorem tr_inv (a : G) : a⁻¹.transpose=a.transpose⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← tr_mul, mul_inv_cancel]
  decide

theorem tr_pow (a : G) (n : ℕ) : (a^n).transpose=a.transpose^n := by
  induction n with
  | zero => simp only [pow_zero]; decide
  | succ n ih => rw [pow_succ,tr_mul,ih,← pow_succ']

theorem tr_tr (a : G) : a.transpose.transpose=a := rfl

theorem lower_inv (z : ℤ) : (lower z)⁻¹=lower (-z) := by
  apply inv_eq_of_mul_eq_one_right
  rw [lower_add,add_neg_cancel]
  decide

-- Subtract consecutive exponents by multiplying A^(n+1) by the inverse of A^n.
theorem group_cover (A : G) : ∃ x y : Fin 20 → ℤ, upTo ((word x)⁻¹*(word y).transpose) A := by
  have hd := A.2
  rw [Matrix.det_fin_two] at hd
  obtain ⟨u,v,n,hb,hc⟩ := prepare _ _ _ _ hd
  let B := lower v*A*lower u
  have h₀ : B.1 0 0=A.1 0 0+A.1 0 1*u := by
    change ((low v * A.1) * low u) 0 0=_
    simp [low,Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecMul,dotProduct]
  have h₁ : B.1 0 1=A.1 0 1 := by
    change ((low v * A.1) * low u) 0 1=_
    simp [low,Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecMul,dotProduct]
  have h₂ : B.1 1 0=A.1 1 0+A.1 1 1*u+v*(A.1 0 0+A.1 0 1*u) := by
    change ((low v * A.1) * low u) 1 0=_
    simp [low,Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecMul,dotProduct]
    ring
  obtain ⟨x,hx⟩ := inv_power_word B (n+1) 0 v (by simpa only [h₀,h₁] using hb)
  obtain ⟨y,hy⟩ := inv_power_word B.transpose n (-u) 0 (by
    change B.1 0 0 ^ n ≡ 1 [ZMOD B.1 1 0] ∨ B.1 0 0 ^ n ≡ -1 [ZMOD B.1 1 0]
    simpa only [h₀,h₂] using hc)
  have h := upTo_mul (upTo_inv hx) (upTo_transp hy)
  have hu₀ : upper 0 = 1 := by decide
  have hl₀ : lower 0 = 1 := by decide
  have htr : (upper (-u)).transpose=lower (-u) := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> rfl
  simp only [hu₀,hl₀,one_mul,mul_one,mul_inv_rev,inv_inv,tr_mul,tr_inv,← tr_pow,tr_tr,htr] at h
  refine ⟨x,y,?_⟩
  convert h using 1
  rw [pow_succ', ← lower_inv u]
  dsimp [B]
  group

-- Cancel one repeated upper triangular factor where the two words meet.
theorem normalized_cover (A : G) :
    ∃ x y : Fin 20 → ℤ, x 0=0 ∧ upTo ((word x)⁻¹*(word y).transpose) A := by
  obtain ⟨x,y,h⟩ := group_cover A
  let k := -x 0
  refine ⟨tweak x k 0,tweak y 0 k,by simp [tweak,k],?_⟩
  have hu : upper 0 = 1 := by decide
  have hl : lower 0 = 1 := by decide
  have ht : (lower k).transpose=upper k := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [tweak_word,tweak_word,hu,hl,one_mul,mul_one,mul_inv_rev,tr_mul,ht]
  simpa only [mul_assoc,inv_mul_cancel_left] using h

def wordM {R : Type*} [CommRing R] (x : Fin 20 → R) : Mat R :=
  up (x 0)*low (x 1)*up (x 2*x 4)*phi (x 3) (x 4) (x 5) (x 6) (x 7)*
  up (x 2*x 1)*low (x 8)*up (x 9)*low (x 10*x 12)*
  swapM (phi (x 11) (x 12) (x 13) (x 14) (x 15))*
  low (x 10*x 9)*up (x 16)*low (x 17)*up (x 18)*low (x 19)

theorem word_val (x : Fin 20 → ℤ) : wordM x=(word x).1 := rfl

private theorem up_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (z : R) :
    (up z).map f = up (f z) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [up]
private theorem low_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (z : R) :
    (low z).map f = low (f z) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [low]
private theorem phi_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a b c d e : R) :
    (phi a b c d e).map f = phi (f a) (f b) (f c) (f d) (f e) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [phi, map_ofNat]
private theorem swap_map {R S : Type*} (f : R → S) (A : Mat R) :
    (swapM A).map f = swapM (A.map f) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem word_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : Fin 20 → R) :
    (wordM x).map f = wordM (f ∘ x) := by
  simp only [wordM, Matrix.map_mul, up_map, low_map, phi_map, swap_map, Function.comp_apply,map_mul]

noncomputable def baseMap : Mat (MvPolynomial (Fin 39) ℤ) :=
  (wordM (Fin.cons 0 (fun i : Fin 19 => MvPolynomial.X (Fin.castAdd 20 i)))).adjugate *
  (wordM (fun i => MvPolynomial.X (Fin.natAdd 19 i))).transpose

theorem eval_base (t : Fin 39 → ℤ) : baseMap.map (MvPolynomial.eval t) =
    ((word (Fin.cons 0 (t ∘ Fin.castAdd 20)))⁻¹ * (word (t ∘ Fin.natAdd 19)).transpose).1 := by
  unfold baseMap
  have adj (M : Mat (MvPolynomial (Fin 39) ℤ)) :
      M.adjugate.map (MvPolynomial.eval t) = (M.map (MvPolynomial.eval t)).adjugate :=
    (MvPolynomial.eval t).map_adjugate M
  rw [Matrix.map_mul, Matrix.transpose_map, adj, word_map, word_map]
  have hcons : (MvPolynomial.eval t ∘
      Fin.cons 0 (fun i : Fin 19 => MvPolynomial.X (Fin.castAdd 20 i))) =
      Fin.cons 0 (t ∘ Fin.castAdd 20) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [hcons]
  simp only [Function.comp_def,MvPolynomial.eval_X,word_val]
  rfl

theorem result : ∃ f, OMA.S_mo_504574.Parametrizes 40 f := by
  apply absorb_sign baseMap
  · intro x
    rw [eval_base]
    exact ( _ : G).2
  · intro A hA
    obtain ⟨x,y,h0,hxy⟩ := normalized_cover ⟨A,hA⟩
    refine ⟨Fin.append (Fin.tail x) y,?_⟩
    rw [eval_base]
    simp only [Function.comp_def,Fin.append_left,Fin.append_right]
    have hre : Fin.cons 0 (Fin.tail x) = x := by rw [← h0,Fin.cons_self_tail]
    rw [hre]
    rcases hxy with h|h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)

end M504574

theorem OMA.solution : type_of% @OMA.S_mo_504574.main := by
  obtain ⟨f,hf⟩ := M504574.result
  exact ⟨40,f,by decide,hf⟩
