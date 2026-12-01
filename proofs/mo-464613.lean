import OMAStatements.S_mo_464613

-- Credit: @samuelkahessay

/-!
Choose generators A and B by their determinants modulo eight. Their integral lifts can
also be prescribed modulo three, ensuring independence of the four matrices 1,A,B,AB.
Let s be the gcd of the traces of B and AB. In the lattice with basis 1,A,sB,sAB,
record the first two coordinates modulo four and the last two modulo two. Reading a word
in A and B while keeping a possible trailing B gives three integral transitions in this
finite quotient. A word of determinant one modulo sixteen cannot represent minus one
at sufficiently high precision. On the other hand, the full congruence layer lifts by
squaring, so the hypothesized subgroup gives exactly such a word.
-/

/- A surjection to the units modulo eight identifies the kernel with the Frattini subgroup. -/

namespace DanielsRouseFrattini

abbrev U8 := (ZMod 8)ˣ
abbrev C2 := Multiplicative (ZMod 2)

private def signChar : U8 →* C2 where
  toFun u := Multiplicative.ofAdd (if u.val.val % 4 = 1 then 0 else 1)
  map_one' := by decide
  map_mul' := by decide

private def fiveChar : U8 →* C2 where
  toFun u := Multiplicative.ofAdd (if u.val.val = 1 ∨ u.val.val = 7 then 0 else 1)
  map_one' := by decide
  map_mul' := by decide

private theorem frattini_c2 : frattini C2 = ⊥ := by
  letI : IsSimpleGroup C2 := isSimpleGroup_of_prime_card (p := 2)
    (by rw [Nat.card_eq_fintype_card]; decide)
  exact bot_unique (frattini_le_coatom (isSimpleOrder_iff_isCoatom_bot.mp inferInstance))

private theorem frattini_u8 : frattini U8 = ⊥ := by
  apply bot_unique
  intro x hx
  have h₁ := frattini_le_comap_frattini_of_surjective
    (φ := signChar) (by decide) hx
  have h₂ := frattini_le_comap_frattini_of_surjective
    (φ := fiveChar) (by decide) hx
  rw [frattini_c2] at h₁ h₂
  exact (show ∀ u : U8, signChar u = 1 → fiveChar u = 1 → u = 1 by decide) x h₁ h₂

theorem frattini_eq_ker_mod_eight {G : Type*} [Group G] [Finite G]
    (e : (G ⧸ frattini G) ≃* Multiplicative (Fin 2 → ZMod 2))
    (d : G →* U8) (hd : Function.Surjective d) : frattini G = d.ker := by
  have hf := frattini_le_comap_frattini_of_surjective hd
  rw [frattini_u8] at hf
  change frattini G ≤ d.ker at hf
  apply le_antisymm hf
  let f := QuotientGroup.lift (frattini G) d hf
  have hc : Nat.card (G ⧸ frattini G) = Nat.card U8 := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    decide
  have hi := ((Nat.bijective_iff_surjective_and_card f).mpr
    ⟨QuotientGroup.lift_surjective_of_surjective _ d hd hf, hc⟩).injective
  intro x hx
  apply (QuotientGroup.eq_one_iff x).mp
  apply hi
  simpa [f] using (show d x = 1 from hx)

end DanielsRouseFrattini

/- Preimages of minus one and five modulo eight generate the group by positive words. -/

namespace DanielsRouseSource

abbrev GLn (n : ℕ) := Matrix.GeneralLinearGroup (Fin 2) (ZMod (2^n))
abbrev U8 := (ZMod 8)ˣ

def ev {G : Type*} [Monoid G] (a b : G) : List Bool → G
  | [] => 1
  | x::l => ev a b l * (if x then b else a)

lemma ev_append {G : Type*} [Monoid G] (a b : G) (u v : List Bool) :
    ev a b (u++v) = ev a b v * ev a b u := by
  induction u with
  | nil => simp [ev]
  | cons x u ih => simp [ev,ih,mul_assoc]

def evs {G : Type*} [Monoid G] (a b : G) : Submonoid G where
  carrier := Set.range (ev a b)
  one_mem' := ⟨[],rfl⟩
  mul_mem' := by
    rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨v++u,ev_append ..⟩

def u5 : U8 := ⟨5,5,by decide,by decide⟩

theorem generate {G : Type*} [Group G] [Finite G]
    (e : (G ⧸ frattini G) ≃* Multiplicative (Fin 2 → ZMod 2))
    (d : G →* U8) (hd : Function.Surjective d) :
    ∃ a b : G, d a = -1 ∧ d b = u5 ∧ ∀ x : G, ∃ l, ev a b l = x := by
  classical
  obtain ⟨a,ha⟩ := hd (-1)
  obtain ⟨b,hb⟩ := hd u5
  refine ⟨a,b,ha,hb,?_⟩
  let K := Subgroup.closure ({a,b} : Set G)
  have haK : a ∈ K := Subgroup.subset_closure (by simp)
  have hbK : b ∈ K := Subgroup.subset_closure (by simp)
  have hm : K.map d = ⊤ := by
    apply top_unique
    intro x hx
    have h1 : -1 ∈ K.map d := ⟨a,haK,ha⟩
    have h5 : u5 ∈ K.map d := ⟨b,hbK,hb⟩
    rcases (show ∀ y : U8, y=1 ∨ y = -1 ∨ y=u5 ∨ y=(-1)*u5 by decide) x with h|h|h|h
    · exact h ▸ (K.map d).one_mem
    · exact h ▸ h1
    · exact h ▸ h5
    · exact h ▸ (K.map d).mul_mem h1 h5
  have hK : K = ⊤ := frattini_nongenerating (by
    rw [DanielsRouseFrattini.frattini_eq_ker_mod_eight e d hd, ← Subgroup.comap_map_eq,
      hm, Subgroup.comap_top])
  have hw : ∀ x : G, x ∈ evs a b := by
    have hle : Submonoid.closure ({a,b} : Set G) ≤ evs a b := by
      apply Submonoid.closure_le.mpr
      intro x hx
      rcases hx with h|h
      · exact ⟨[false],by simp [ev,h]⟩
      · change x=b at h
        exact ⟨[true],by simp [ev,h]⟩
    rw [← Subgroup.closure_toSubmonoid_of_finite] at hle
    change K.toSubmonoid ≤ _ at hle
    rw [hK] at hle
    exact fun x => hle (by trivial)
  exact hw

def toEight {n : ℕ} (hn : 3≤n) {H : Subgroup (GLn n)} : H →* U8 :=
  (ZMod.unitsMap (show 8 ∣ 2^n from pow_dvd_pow 2 hn)).comp
    (Matrix.GeneralLinearGroup.det.comp H.subtype)

lemma source_generators {n : ℕ} (hn : 3≤n) {H : Subgroup (GLn n)}
    (h : OMA.S_mo_464613.Good n H) :
    ∃ a b : H, toEight hn a = -1 ∧ toEight hn b = u5 ∧
      ∀ x : H, ∃ l, ev a b l = x := by
  obtain ⟨_,hd,⟨e⟩,_⟩ := h
  apply generate e
  apply (ZMod.unitsMap_surjective _).comp
  intro u
  obtain ⟨g,hg,he⟩ := hd u
  exact ⟨⟨g,hg⟩,he⟩

end DanielsRouseSource

/- The finite coordinate quotient and its three transitions. The indices count the occurrences of A, the conjugate of A by B, and B squared. -/

namespace DanielsRouseOrder

abbrev R := ZMod 4
abbrev F := ZMod 2

structure State where
  x : R
  y : R
  u : F
  v : F
  deriving DecidableEq

def red (z : R) : F := z.val

def one : State := ⟨1, 0, 0, 0⟩
def minusOne : State := ⟨3, 0, 0, 0⟩

def stepA (t : R) (z : State) : State :=
  ⟨z.y, z.x + t*z.y, z.v, z.u⟩

def stepC (t : R) (b c : F) (z : State) : State :=
  ⟨t*z.x - z.y, -z.x, z.v + c*red z.x + b*red z.y,
    z.u + b*red z.x + c*red z.y⟩

def stepBB (b : F) (z : State) : State :=
  ⟨-z.x, -z.y, z.u + b*red z.x, z.v + b*red z.y⟩

def form (t : R) (b c : F) (i j : Fin 4) (r : Fin 2) : State :=
  (stepBB b)^[r.val] ((stepC t b c)^[j.val] ((stepA t)^[i.val] one))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem finite_obstruction :
    ∀ t : R, red t = 0 → ∀ b c : F, b ≠ 0 ∨ c ≠ 0 →
      (∀ i j r, stepA t (form t b c i j r) = form t b c (i+1) j r) ∧
      (∀ i j r, stepC t b c (form t b c i j r) = form t b c i (j+1) r) ∧
      (∀ i j r, stepBB b (form t b c i j r) = form t b c i j (r+1)) ∧
      (∀ i j, form t b c i j 0 ≠ minusOne) := by
  decide

end DanielsRouseOrder

/- Integral coordinates for the lattice spanned by 1, A, sB, sAB. -/

namespace DanielsRouseOrder

abbrev M := Matrix (Fin 2) (Fin 2) ℤ
abbrev Co := Fin 4 → ℤ

lemma v2 (a b c d : ℤ) : (![a,b,c,d] : Co) 2 = c := rfl
lemma v3 (a b c d : ℤ) : (![a,b,c,d] : Co) 3 = d := rfl

def mat (A B : M) (s : ℤ) (z : Co) : M :=
  z 0 • (1:M) + z 1 • A + (s * z 2) • B + (s * z 3) • (A * B)

def actA (t d s b c : ℤ) (z : Co) : Co :=
  ![-d*z 1 + s^2*(c*z 2-b*(t*z 2+d*z 3)),
    z 0+t*z 1+s^2*(c*z 3+b*z 2), t*z 2+d*z 3, -z 2]

def actE (db s b : ℤ) (z : Co) : Co :=
  ![-s^2*db*z 2, -s^2*db*z 3, z 0+s^2*b*z 2, z 1+s^2*b*z 3]

def prodCo (t d db s b c : ℤ) (z w : Co) : Co :=
  w 0 • z + w 1 • actA t d s b c z + w 2 • actE db s b z +
  w 3 • actE db s b (actA t d s b c z)

def coeffA : Co := ![0,1,0,0]
def coeffBB (db b : ℤ) : Co := ![-db,0,b,0]
def coeffC (t db s b c : ℤ) : Co :=
  ![db*t+s^2*b*(c-b*t), -db+s^2*b^2, -c+b*t, -b]

def state (z : Co) : State := ⟨z 0, z 1, z 2, z 3⟩

lemma red_cast (x : ℤ) : red (x : R) = (x : F) := by
  let f := ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)
  have hr : ∀ u : R, red u = f u := by decide
  rw [hr, map_intCast]

lemma reduceA (t d s b c : ℤ) (z : Co) (hs : (s:R)^2=0) (ht : (t:F)=0)
    (hd : (d:R) = -1) (hd₂ : (d:F)=1) :
    state (actA t d s b c z) = stepA t (state z) := by
  have neg_eq (v : F) : -v=v := by revert v; decide
  simp [actA, state, stepA, hs, ht, hd, hd₂, neg_eq]

lemma mat_action_A (A B : M) (s b c : ℤ) (hb : B.trace = s*b)
    (hc : (A*B).trace = s*c) (z : Co) :
    mat A B s (actA A.trace A.det s b c z) = mat A B s z * A := by
  let a := A.trace
  let d := A.det
  let z' : Co := ![-d*z 1 + s*((A*B).trace*z 2 - B.trace*(a*z 2+d*z 3)),
     z 0+a*z 1+s*((A*B).trace*z 3+B.trace*z 2), a*z 2+d*z 3, -z 2]
  have he : actA A.trace A.det s b c z = z' := by
    funext i
    fin_cases i <;> simp [actA, z', a, d, hb, hc] <;> ring
  rw [he]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [z', a, d, mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two,
      Matrix.trace, Matrix.diag_apply, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, v2, v3] <;>
    norm_num <;> ring

lemma mat_action_E (A B : M) (s b : ℤ) (hb : B.trace = s*b) (z : Co) :
    mat A B s (actE B.det s b z) = mat A B s z * (s • B) := by
  let z' : Co := ![-s^2*B.det*z 2,-s^2*B.det*z 3,z 0+s*B.trace*z 2,z 1+s*B.trace*z 3]
  have he : actE B.det s b z = z' := by
    funext i
    fin_cases i <;> simp [actE, z', hb] <;> first | left; ring | ring
  rw [he]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [z', mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two,
      Matrix.trace, Matrix.diag_apply, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, v2, v3] <;>
    norm_num <;> ring

end DanielsRouseOrder

/- Products in the lattice and reduction of each generator action to its finite transition. -/

namespace DanielsRouseOrder

theorem mat_add (A B : M) (s : ℤ) (z w : Co) :
    mat A B s (z+w) = mat A B s z + mat A B s w := by
  simp only [mat, Pi.add_apply, mul_add, add_smul]
  abel

theorem mat_smul (A B : M) (s m : ℤ) (z : Co) :
    mat A B s (m • z) = m • mat A B s z := by
  simp only [mat, Pi.smul_apply, smul_eq_mul, smul_add, smul_smul]
  module

theorem mat_prod (A B : M) (s b c : ℤ) (hb : B.trace=s*b) (hc : (A*B).trace=s*c)
    (z w : Co) : mat A B s (prodCo A.trace A.det B.det s b c z w) =
      mat A B s z * mat A B s w := by
  simp only [prodCo, mat_add, mat_smul, mat_action_E _ _ _ _ hb,
    mat_action_A _ _ _ _ _ hb hc]
  conv_rhs => rhs; unfold mat
  simp only [mul_add, Matrix.mul_smul, mul_one, smul_smul, mul_assoc]
  module

theorem mat_BB (A B : M) (s b : ℤ) (hb : B.trace=s*b) :
    mat A B s (coeffBB B.det b) = B*B := by
  simp only [mat, coeffBB, v2, v3, Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_smul, add_zero, mul_zero, ← hb]
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.trace, Matrix.diag_apply, Matrix.one_apply, Matrix.det_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num <;> ring

theorem mat_C (A B : M) (s b c : ℤ) (hb : B.trace=s*b) (hc : (A*B).trace=s*c) :
    mat A B s (coeffC A.trace B.det s b c)*B = B.det • (B*A) := by
  let t := A.trace
  have he : mat A B s (coeffC A.trace B.det s b c) =
      (B.det*t + B.trace*((A*B).trace-B.trace*t)) • (1:M) +
      (-B.det+B.trace^2) • A + (-(A*B).trace + B.trace*t) • B - B.trace • (A*B) := by
    simp only [mat, coeffC, v2, v3, Matrix.cons_val_zero, Matrix.cons_val_one, t, hb, hc]
    module
  rw [he]
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [t, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.trace, Matrix.diag_apply, Matrix.one_apply, Matrix.det_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num <;> ring

structure Residues (t d db s : ℤ) : Prop where
  s4 : (s:R)^2 = 0
  s2 : (s:F) = 0
  t2 : (t:F) = 0
  d4 : (d:R) = -1
  d2 : (d:F) = 1
  db4 : (db:R) = 1
  db2 : (db:F) = 1

theorem reduceBB (t d db s b c : ℤ) (h : Residues t d db s) (z : Co) :
    state (prodCo t d db s b c z (coeffBB db b)) = stepBB b (state z) := by
  have neg_eq (v : F) : -v=v := by revert v; decide
  simp only [state, prodCo, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp [state, stepBB, coeffBB, actE, v2, v3, red_cast, h.s4,
    h.s2, h.db4, h.db2, neg_eq]

theorem reduceC (t d db s b c : ℤ) (h : Residues t d db s) (z : Co) :
    state (prodCo t d db s b c z (coeffC t db s b c)) = stepC t b c (state z) := by
  have neg_eq (v : F) : -v=v := by revert v; decide
  simp only [state, prodCo, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp [state, stepC, coeffC, actE, actA, v2, v3, red_cast, h.s4,
    h.s2, h.t2, h.d4, h.d2, h.db4, h.db2, neg_eq, sub_eq_add_neg] <;>
    (repeat' apply And.intro) <;> ring

end DanielsRouseOrder

/- Moving a trailing B across an A uses BA adj(B). The integral scalar multiplier has residue one modulo four. -/

namespace DanielsRouseOrder

abbrev D := ZMod 16

def detForm (a b : D) (i j : Fin 4) (r : Fin 2) (p : Bool) : D :=
  a^(i.val+j.val) * b^(2*r.val + p.toNat)

set_option maxRecDepth 10000 in
theorem det_steps : ∀ a b : D, a.val%8=7 → b.val%8=5 →
    (∀ i j r p, detForm a b i j r p*a = detForm a b (i+1) j r p) ∧
    (∀ i j r p, detForm a b i j r p*a = detForm a b i (j+1) r p) ∧
    (∀ i j r, detForm a b i j r false*b = detForm a b i j r true) ∧
    (∀ i j r, detForm a b i j r true*b = detForm a b i j (r+1) false) ∧
    (∀ i j r p, detForm a b i j r p = 1 → r=0 ∧ p=false) := by decide

def word (A B : M) : List Bool → M
  | [] => 1
  | x::l => word A B l * (if x then B else A)

lemma word_append (A B : M) (u v : List Bool) :
    word A B (u++v) = word A B v * word A B u := by
  induction u with
  | nil => simp [word]
  | cons h t ih => simp [word, ih, mul_assoc]

def words (A B : M) : Submonoid M where
  carrier := Set.range (word A B)
  one_mem' := ⟨[],rfl⟩
  mul_mem' := by
    rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨v++u,word_append ..⟩

structure Input (A B : M) (s b c : ℤ) : Prop where
  hb : B.trace=s*b
  hc : (A*B).trace=s*c
  residues : Residues A.trace A.det B.det s
  nonzero : (b:F) ≠ 0 ∨ (c:F) ≠ 0
  da8 : (A.det : D).val%8 = 7
  db8 : (B.det : D).val%8 = 5

def Certificate (A B : M) (s b c : ℤ) (W : M) : Prop :=
  ∃ (z : Co) (i j : Fin 4) (r : Fin 2) (p : Bool) (l : ℤ),
    state z = form A.trace b c i j r ∧ (l:R)=1 ∧
    l • W = (if p then mat A B s z * B else mat A B s z) ∧
    (W.det:D) = detForm A.det B.det i j r p

theorem word_certificate (A B : M) (s b c : ℤ) (h : Input A B s b c) (w : List Bool) :
    Certificate A B s b c (word A B w) := by
  obtain ⟨fa,fc,fbb,_⟩ := finite_obstruction _ (by rw [red_cast]; exact h.residues.t2)
    _ _ h.nonzero
  obtain ⟨da,dc,db,dbb,_⟩ := det_steps _ _ h.da8 h.db8
  induction w with
  | nil =>
    refine ⟨![1,0,0,0],0,0,0,false,1,?_,by norm_num,?_,?_⟩
    · rfl
    · simp [word, mat, v2, v3]
    · simp [word, detForm]
  | cons letter rest ih =>
    obtain ⟨z,i,j,r,p,l,hz,hl,hw,hd⟩ := ih
    cases letter <;> cases p
    · refine ⟨actA A.trace A.det s b c z,i+1,j,r,false,l,?_,hl,?_,?_⟩
      · rw [reduceA _ _ _ _ _ _ h.residues.s4 h.residues.t2 h.residues.d4 h.residues.d2,
          hz, fa]
      · simpa [word, ← Matrix.smul_mul, hw, mat_action_A _ _ _ _ _ h.hb h.hc]
      · simpa [word, Matrix.det_mul, hd] using da i j r false
    · let w' := prodCo A.trace A.det B.det s b c z (coeffC A.trace B.det s b c)
      refine ⟨w',i,j+1,r,true,B.det*l,?_,?_,?_,?_⟩
      · simp only [w', reduceC _ _ _ _ _ _ h.residues, hz, fc]
      · simp [h.residues.db4,hl]
      · simp only [word, Bool.false_eq_true, ↓reduceIte, Bool.true_eq, w', mat_prod _ _ _ _ _ h.hb h.hc,
          mul_assoc, mat_C _ _ _ _ _ h.hb h.hc, Matrix.mul_smul]
        simp only [Bool.true_eq, ↓reduceIte] at hw
        rw [← smul_smul, ← Matrix.smul_mul, hw, mul_assoc]
      · simpa [word, Matrix.det_mul, hd] using dc i j r true
    · refine ⟨z,i,j,r,true,l,hz,hl,?_,?_⟩
      · simpa [word, ← Matrix.smul_mul, hw]
      · simpa [word, Matrix.det_mul, hd] using db i j r
    · let w' := prodCo A.trace A.det B.det s b c z (coeffBB B.det b)
      refine ⟨w',i,j,r+1,false,l,?_,hl,?_,?_⟩
      · simp only [w', reduceBB _ _ _ _ _ _ h.residues, hz, fbb]
      · simpa [word, w', ← Matrix.smul_mul, hw, mat_prod _ _ _ _ _ h.hb h.hc,
          mat_BB _ _ _ _ h.hb, mul_assoc]
      · simpa [word, Matrix.det_mul, hd] using dbb i j r

end DanielsRouseOrder

/- Squaring lifts all sixteen directions by one level. These directions correct a lift of minus one to arbitrary precision. -/

namespace DanielsRouseLayers

abbrev M := Matrix (Fin 2) (Fin 2) ℤ

def Approx (S : Submonoid M) (m : ℕ) (x : M) : Prop :=
  ∃ w ∈ S, ∃ E : M, w = x + ((2:ℤ)^m) • E

def Directions (S : Submonoid M) (m : ℕ) : Prop :=
  ∀ X : M, Approx S (m+1) (1 + ((2:ℤ)^m) • X)

lemma lift_directions (S : Submonoid M) (m : ℕ) (hm : 2 ≤ m)
    (h : Directions S m) : Directions S (m+1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  intro X
  obtain ⟨w, hw, E, rfl⟩ := h X
  refine ⟨_, S.mul_mem hw hw, E + ((2:ℤ)^k) • ((X+2•E)*(X+2•E)), ?_⟩
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    smul_add, smul_smul, pow_succ, pow_add]
  module

lemma lift_minus (S : Submonoid M) (m : ℕ) (hm : 1 ≤ m)
    (h : Directions S m) (ha : Approx S m (-1)) : Approx S (m+1) (-1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨x, hx, Y, rfl⟩ := ha
  obtain ⟨w, hw, E, rfl⟩ := h Y
  refine ⟨_, S.mul_mem hx hw, -E + ((2:ℤ)^k) • (Y*(Y+2•E)), ?_⟩
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    neg_mul, smul_neg, smul_add, smul_smul, pow_succ, pow_add]
  module

theorem approximate_upwards (S : Submonoid M) (m : ℕ) (hm : 2 ≤ m)
    (hD : Directions S m) (ha : Approx S m (-1)) :
    ∀ k, m ≤ k → Approx S k (-1) := by
  intro k hk
  suffices Directions S k ∧ Approx S k (-1) from this.2
  induction k, hk using Nat.le_induction with
  | base => exact ⟨hD, ha⟩
  | succ k hk ih =>
    exact ⟨lift_directions _ _ (by omega) ih.1, lift_minus _ _ (by omega) ih.1 ih.2⟩

end DanielsRouseLayers

/- The adjugate of the coordinate matrix bounds the precision needed to recover the four residues. -/

namespace DanielsRouseOrder

def flat {K : Type*} (x : Matrix (Fin 2) (Fin 2) K) : Fin 4 → K :=
  ![x 0 0,x 0 1,x 1 0,x 1 1]

def coeffMatrix {K : Type*} [CommRing K] (A B : Matrix (Fin 2) (Fin 2) K) (s : K) :
    Matrix (Fin 4) (Fin 4) K := fun i j =>
  ![flat (1 : Matrix (Fin 2) (Fin 2) K) i,flat A i,s*flat B i,s*flat (A*B) i] j

lemma expand (A B : M) (s : ℤ) (z : Co) :
    (coeffMatrix A B s).mulVec z = flat (mat A B s z) := by
  have he (i j : Fin 2) : mat A B s z i j =
      z 0 * ((1:M) i j) + z 1*A i j + (s*z 2)*B i j + (s*z 3)*(A*B) i j := by
    simp only [mat,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  funext i
  fin_cases i <;> simp [coeffMatrix, flat, he, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, Matrix.one_apply, v2, v3] <;> ring

lemma flat_smul (m : ℤ) (X : M) : flat (m • X) = m • flat X := by
  funext i
  fin_cases i <;> rfl

lemma flat_add (X Y : M) : flat (X+Y) = flat X+flat Y := by
  funext i
  fin_cases i <;> rfl

lemma precision_factor (d : ℤ) (hd : d≠0) :
    ∃ k : ℕ, ∀ x y : ℤ, d*x = (2:ℤ)^(k+2)*y → (x:R)=0 := by
  obtain ⟨k,m,⟨t,ht⟩,hm⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr hd)
  have hm' : (d.natAbs:ℤ)=(2:ℤ)^k*(m:ℤ) := by exact_mod_cast hm
  have hsign : (d.natAbs:ℤ)=d ∨ (d.natAbs:ℤ)=-d := by omega
  refine ⟨k,fun x y h => ?_⟩
  have hc : (4:ℤ) ∣ (m:ℤ)*x := by
    rcases hsign with hs|hs
    · refine ⟨y, mul_left_cancel₀ (show (2:ℤ)^k ≠ 0 by positivity) ?_⟩
      rw [← mul_assoc, ← hm', hs, h, pow_add]; ring
    · refine ⟨-y, mul_left_cancel₀ (show (2:ℤ)^k ≠ 0 by positivity) ?_⟩
      rw [← mul_assoc, ← hm', hs, neg_mul, h, pow_add]; ring
  have hh : ((m:ℕ):R)*(x:R)=0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd ((m:ℤ)*x) 4).mpr hc
  have hu : ((m:ℕ):R)^2=1 := by
    rw [ht]; push_cast
    exact (show ∀ z : R, (2*z+1)^2=1 by decide) _
  calc
    (x:R) = ((m:R)^2)*(x:R) := by rw [hu,one_mul]
    _ = 0 := by rw [pow_two,mul_assoc,hh,mul_zero]

lemma coeff_recovery (A B : M) (s : ℤ) (h : (coeffMatrix A B s).det ≠ 0) :
    ∃ k : ℕ, ∀ (z : Co) (Y : M),
      mat A B s z = ((2:ℤ)^(k+2)) • Y → ∀ i, (z i:R)=0 := by
  obtain ⟨k,hk⟩ := precision_factor _ h
  refine ⟨k,fun z Y he i => ?_⟩
  have hm := congrArg (fun v => (coeffMatrix A B s).adjugate.mulVec v) ((expand A B s z).trans (congrArg flat he))
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    flat_smul, Matrix.mulVec_smul] at hm
  exact hk _ _ (congrFun hm i)

def reduction (n : ℕ) : M →+* Matrix (Fin 2) (Fin 2) (ZMod n) :=
  (Int.castRingHom (ZMod n)).mapMatrix

lemma reduce_apply (n : ℕ) (x : M) (i j : Fin 2) :
    reduction n x i j = (x i j : ZMod n) := rfl

lemma reduce_det (n : ℕ) (x : M) : (reduction n x).det = (x.det : ZMod n) :=
  ((Int.castRingHom (ZMod n)).map_det x).symm

theorem obstruction (A B : M) (s b c : ℤ) (h : Input A B s b c)
    (hD : (coeffMatrix A B s).det ≠ 0) (m : ℕ)
    (ha : ∀ k, m ≤ k → DanielsRouseLayers.Approx (words A B) k (-1)) : False := by
  obtain ⟨k,hk⟩ := coeff_recovery _ _ _ hD
  obtain ⟨W,⟨w,rfl⟩,Y,he⟩ := ha (k+2+(m+4)) (by omega)
  obtain ⟨z,i,j,r,p,l,hz,hl,hw,hd⟩ := word_certificate _ _ _ _ _ h w
  have h16 : (reduction 16 (word A B w)) = -1 := by
    rw [he, map_add, map_neg, map_one]
    have hp : ((2:ℤ)^(k+2+(m+4)):D) = 0 := by
      push_cast; rw [pow_add, pow_add (2:D) m 4, (show (2:D)^4=0 by decide),mul_zero,mul_zero]
    suffices reduction 16 (((2:ℤ)^(k+2+(m+4))) • Y) = 0 by rw [this,add_zero]
    ext a b
    change (((((2:ℤ)^(k+2+(m+4)))*(Y a b):ℤ):D))=0
    rw [Int.cast_mul, Int.cast_pow, hp,zero_mul]
  have hd1 : ((word A B w).det:D)=1 := by
    rw [← reduce_det,h16,Matrix.det_fin_two]; norm_num [Matrix.one_apply]
  obtain ⟨_,_,_,_,fd⟩ := det_steps _ _ h.da8 h.db8
  obtain ⟨rfl,rfl⟩ := fd i j r p (hd.symm.trans hd1)
  simp only [Bool.false_eq_true, ↓reduceIte, he] at hw
  let v : Co := ![l,0,0,0]
  have hv : mat A B s v = l • (1:M) := by simp [mat,v,v2,v3]
  have he' : mat A B s (z+v) = ((2:ℤ)^(k+2)) • ((l*(2:ℤ)^(m+4)) • Y) := by
    rw [mat_add,hv,← hw]
    simp only [pow_add,smul_add,smul_neg,smul_smul,neg_add_cancel_comm]
    module
  have hr := hk (z+v) _ he'
  have h0 := hr 0
  have h1 := hr 1
  have h2 := congrArg red (hr 2)
  have h3 := congrArg red (hr 3)
  simp [v,hl] at h0 h1
  simp [v,v2,v3,red_cast,red] at h2 h3
  have hbad : state z = minusOne := by
    simp only [state,minusOne,State.mk.injEq]
    refine ⟨?_,h1,h2,h3⟩
    rw [show (3:R) = -1 by decide]; linear_combination h0
  exact (finite_obstruction _ (by rw [red_cast]; exact h.residues.t2)
    _ _ h.nonzero).2.2.2 i j (hz.symm.trans hbad)

end DanielsRouseOrder

/- Choose integral lifts by the Chinese remainder theorem. The specified matrices modulo three certify rational independence. -/

namespace DanielsRouseOrder

def sampleA : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![1,0;0,-1]
def sampleB : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![1,1;1,1]

lemma prescribe (n : ℕ) (X : Matrix (Fin 2) (Fin 2) (ZMod (2^n)))
    (Y : Matrix (Fin 2) (Fin 2) (ZMod 3)) :
    ∃ A : M, reduction (2^n) A = X ∧ reduction 3 A = Y := by
  let f := ZMod.chineseRemainder (show (2^n).Coprime 3 from
    (show Nat.Coprime 2 3 by decide).pow_left n)
  have he (i j : Fin 2) : ∃ a : ℤ, (a:ZMod (2^n))=X i j ∧ (a:ZMod 3)=Y i j := by
    obtain ⟨a,ha⟩ := ZMod.intCast_surjective (f.symm (X i j,Y i j))
    have he' := congrArg f ha
    rw [map_intCast,f.apply_symm_apply] at he'
    exact ⟨a,congrArg Prod.fst he',congrArg Prod.snd he'⟩
  choose A hX hY using he
  exact ⟨A,Matrix.ext hX,Matrix.ext hY⟩

lemma coeff_mod_three (A B : M) (s : ℤ) :
    ((coeffMatrix A B s).det : ZMod 3) = (coeffMatrix (reduction 3 A) (reduction 3 B) (s:ZMod 3)).det := by
  rw [Int.cast_det]
  congr 1
  ext i j
  have hmul : reduction 3 A * reduction 3 B = reduction 3 (A*B) := (map_mul ..).symm
  fin_cases i <;> fin_cases j <;>
    simp [coeffMatrix,flat,hmul,reduce_apply,Matrix.one_apply,Matrix.map_apply]

lemma det_coeff_ne (A B : M) (s b : ℤ) (hb : B.trace = s*b)
    (ha3 : reduction 3 A=sampleA) (hb3 : reduction 3 B=sampleB) :
    (coeffMatrix A B s).det ≠ 0 := by
  intro he
  have hj := coeff_mod_three A B s
  rw [he, Int.cast_zero, ha3, hb3] at hj
  have htr : ((B.trace:ℤ):ZMod 3) = 2 := by
    have ht := congrArg Matrix.trace hb3
    simpa [Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two,sampleB,reduce_apply,one_add_one_eq_two] using ht
  have hs : (s : ZMod 3) ≠ 0 := by
    intro h₀
    rw [hb,Int.cast_mul,h₀,zero_mul] at htr
    exact (by decide : (0:ZMod 3)≠2) htr
  exact (show ∀ x : ZMod 3, x ≠ 0 → (coeffMatrix sampleA sampleB x).det ≠ 0 by decide)
    _ hs hj.symm

lemma even_trace {n : ℕ} (hn : 3≤n) {H : Subgroup (DanielsRouseSource.GLn n)}
    (hp : IsPGroup 2 H) (g : H) (A : M)
    (hA : reduction (2^n) A = g.val.val) : (A.trace:F)=0 := by
  let f := ZMod.castHom (show 2 ∣ 2^n from dvd_pow_self 2 (by omega)) (ZMod 2)
  have hcast : f.mapMatrix (reduction (2^n) A) = reduction 2 A := by
    ext i j
    change f ((A i j : ℤ):ZMod (2^n)) = (A i j:F)
    exact map_intCast f _
  obtain ⟨k,hk⟩ := hp g
  have hh : (reduction 2 A)^(2^k)=1 := by
    rw [← hcast,hA,← map_pow]
    have he := congrArg (fun x : H => x.val.val) hk
    simpa using congrArg f.mapMatrix he
  have sq (x : Matrix (Fin 2) (Fin 2) F) (k : ℕ) (h : x^(2^k) = 1) : x^2=1 := by
    induction k generalizing x with
    | zero => simp only [pow_zero,pow_one] at h; rw [h,one_pow]
    | succ k ih =>
      have hw : (x^2)^(2^k)=1 := by rw [← pow_mul,mul_comm,← pow_succ]; exact h
      exact (show ∀ y : Matrix (Fin 2) (Fin 2) F, (y^2)^2=1 → y^2=1 by decide) x (ih _ hw)
  have ht := (show ∀ x : Matrix (Fin 2) (Fin 2) F, x^2=1 → x.trace=0 by decide) _ (sq _ k hh)
  simpa [Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply,reduce_apply] using ht

end DanielsRouseOrder

/- Extract the common even factor of the two traces and establish the determinant residues. -/

namespace DanielsRouseOrder

lemma eight_residue {n : ℕ} (hn : 3≤n) {H : Subgroup (DanielsRouseSource.GLn n)}
    (g : H) (G : M) (hg : reduction (2^n) G = g.val.val) :
    ((DanielsRouseSource.toEight hn g : (ZMod 8)ˣ) : ZMod 8) = (G.det:ZMod 8) := by
  let f := ZMod.castHom (show 8 ∣ 2^n from pow_dvd_pow 2 hn) (ZMod 8)
  change f g.val.val.det = (G.det:ZMod 8)
  rw [← hg,reduce_det,map_intCast]

lemma from_eight (z : ℤ) (u : ℕ) (hu : u<8) (hz : (z:ZMod 8)=u) :
    (z:D).val%8=u := by
  have he : z % 8 = u := by
    have he := (ZMod.intCast_eq_intCast_iff' z (u:ℤ) 8).mp (by simpa using hz)
    omega
  have hf := ZMod.val_intCast (n:=16) z
  omega

lemma parameterize (A B : M) (ta : (A.trace:F)=0) (tb : (B.trace:F)=0)
    (tc : ((A*B).trace:F)=0) (hB : reduction 3 B = sampleB)
    (hA8 : (A.det:ZMod 8)=7) (hB8 : (B.det:ZMod 8)=5) :
    ∃ s b c : ℤ, Input A B s b c := by
  have ht3 : ((B.trace:ℤ):ZMod 3) = 2 := by
    have hx := congrArg Matrix.trace hB
    simpa [Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two,sampleB,reduce_apply,one_add_one_eq_two] using hx
  have hpos := Int.gcd_pos_of_ne_zero_left (A*B).trace (show B.trace ≠ 0 by
    intro he; rw [he,Int.cast_zero] at ht3; exact (by decide : (0:ZMod 3)≠2) ht3)
  let s := (B.trace.gcd (A*B).trace : ℤ)
  obtain ⟨b,c,hbc,hb,hc⟩ := Int.exists_gcd_one hpos
  have hsD : (2:ℤ) ∣ s := Int.dvd_coe_gcd
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp tb)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp tc)
  have hs2 := (ZMod.intCast_zmod_eq_zero_iff_dvd s 2).mpr hsD
  have hs4 : (s:R)^2=0 := by
    obtain ⟨u,hu⟩ := hsD
    rw [hu,Int.cast_mul,mul_pow]
    norm_num
    rw [show (4:R)=0 by decide,zero_mul]
  have hred (x : ℤ) (m : ℕ) (hd : m ∣ 8) : ZMod.castHom hd (ZMod m) (x:ZMod 8) = (x:ZMod m) := map_intCast _ x
  have hd4 : (A.det:R) = -1 := by
    rw [← hred _ 4 (by decide),hA8]; decide
  have hdb4 : (B.det:R) = 1 := by
    rw [← hred _ 4 (by decide),hB8]; decide
  have hd2 : (A.det:F) = 1 := by
    rw [← hred _ 2 (by decide),hA8]; decide
  have hdb2 : (B.det:F) = 1 := by
    rw [← hred _ 2 (by decide),hB8]; decide
  refine ⟨s,b,c,⟨by simpa [s,mul_comm] using hb,by simpa [s,mul_comm] using hc,
    ⟨hs4,hs2,ta,hd4,hd2,hdb4,hdb2⟩,?_,from_eight _ 7 (by decide) hA8,
    from_eight _ 5 (by decide) hB8⟩⟩
  by_contra! hn
  have he := Int.dvd_gcd (c:=2)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hn.1)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hn.2)
  omega

end DanielsRouseOrder

/- Translate the last congruence layer in the original statement into integral words. -/

namespace DanielsRouseOrder

open DanielsRouseSource DanielsRouseLayers

lemma integral_congruence (k : ℕ) (X Y : M) (h : reduction (2^k) X = reduction (2^k) Y) :
    ∃ E : M, X = Y + ((2:ℤ)^k) • E := by
  have hd (i j : Fin 2) : ((2:ℤ)^k) ∣ X i j-Y i j := by
    have he : ((Y i j):ZMod (2^k)) = (X i j:ZMod (2^k)) := congrFun (congrFun h.symm i) j
    simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp he
  choose E he using hd
  refine ⟨E,?_⟩
  ext i j
  change X i j = Y i j + (2:ℤ)^k * E i j
  linear_combination he i j

lemma reduce_zsmul (q : ℕ) (t : ℤ) (X : M) :
    reduction q (t • X) = (t:ZMod q) • reduction q X := by
  ext i j
  simp only [reduce_apply,Matrix.smul_apply,smul_eq_mul,Int.cast_mul]

lemma source_word {n : ℕ} {H : Subgroup (DanielsRouseSource.GLn n)}
    (a b : H) (A B : M) (ha : reduction (2^n) A = a.val.val)
    (hb : reduction (2^n) B = b.val.val) (l : List Bool) :
    reduction (2^n) (word A B l) = (ev a b l).val.val := by
  induction l with
  | nil => simp [word,ev]
  | cons x l ih =>
    cases x <;> simp [word,ev,map_mul,ih,ha,hb]

theorem initial_layers {k : ℕ} {H : Subgroup (DanielsRouseSource.GLn (k+3))}
    (h : OMA.S_mo_464613.Good (k+3) H) (a b : H) (A B : M)
    (ha : reduction (2^(k+3)) A = a.val.val) (hb : reduction (2^(k+3)) B = b.val.val)
    (hgen : ∀ g : H, ∃ l, ev a b l = g) :
    ∀ m, k+2 ≤ m → Approx (words A B) m (-1) := by
  let q := 2^(k+3)
  have hits (P : M) (g : DanielsRouseSource.GLn (k+3)) (hg : g ∈ H)
      (hP : reduction q P = g.val) : Approx (words A B) (k+3) P := by
    obtain ⟨l,hl⟩ := hgen ⟨g,hg⟩
    refine ⟨word A B l,⟨l,rfl⟩,integral_congruence _ _ _ ?_⟩
    rw [source_word a b A B ha hb,hl,hP]
  have ht : ((2:ZMod q)^(k+2))^2=0 := by
    rw [← pow_mul]
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show k+3≤(k+2)*2 by omega)
    rw [hd, pow_add]
    have hq : (2:ZMod q)^(k+3)=0 := by
      exact_mod_cast (ZMod.natCast_self q)
    rw [hq,zero_mul]
  apply approximate_upwards (words A B) _ (by omega)
  · intro X
    let T := (2:ZMod q)^(k+2) • reduction q X
    have hT : T*T = 0 := by
      dsimp only [T]
      rw [Matrix.smul_mul, Matrix.mul_smul,smul_smul,← pow_two,ht,zero_smul]
    let g : DanielsRouseSource.GLn (k+3) :=
      ⟨1+T,1-T,by noncomm_ring [hT],by noncomm_ring [hT]⟩
    apply hits _ g
    · apply h.2.2.2.2 g
      exact ⟨reduction q X,rfl⟩
    · change reduction q (1 + ((2:ℤ)^(k+2)) • X) =
          1 + ((2:ZMod q)^(k+2)) • reduction q X
      rw [map_add,map_one,reduce_zsmul,Int.cast_pow,Int.cast_ofNat]
  · obtain ⟨w,hw,E,he⟩ := hits (-1) (-1) h.2.2.2.1 (by simp)
    refine ⟨w,hw,(2:ℤ) • E,?_⟩
    rw [he,smul_smul,pow_succ (2:ℤ) (k+2)]

end DanielsRouseOrder

open DanielsRouseOrder DanielsRouseSource

theorem OMA.solution : type_of% @OMA.S_mo_464613.main := by
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
  rintro ⟨H,h⟩
  obtain ⟨a,b,ha,hb,hgen⟩ := source_generators hn h
  obtain ⟨A,hA,hA3⟩ := prescribe (k+3) a.val.val sampleA
  obtain ⟨B,hB,hB3⟩ := prescribe (k+3) b.val.val sampleB
  have da : (A.det:ZMod 8)=7 := by
    rw [← eight_residue hn a A hA,ha]; decide
  have db : (B.det:ZMod 8)=5 := by
    rw [← eight_residue hn b B hB,hb]; decide
  have tc := even_trace hn h.1 (a*b) (A*B) (by rw [map_mul,hA,hB]; rfl)
  obtain ⟨s,v,c,hI⟩ := parameterize A B (even_trace hn h.1 a A hA)
    (even_trace hn h.1 b B hB) tc hB3 da db
  exact obstruction A B s v c hI (det_coeff_ne A B s v hI.hb hA3 hB3) (k+2)
    (initial_layers h a b A B hA hB hgen)
