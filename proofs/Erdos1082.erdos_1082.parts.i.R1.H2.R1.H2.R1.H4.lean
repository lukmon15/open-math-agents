import OMAReductions.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1_H2_R1

/-!
A critical diameter pentagon excludes the rich circle.

Normalize the circle points to a set S on the unit circle. The atom inequality
places S in t cosets of a subgroup of order h. When at least two cosets occur,
the set S/S fills exactly 2t−1 cosets. Consequently at most (h−37)/2 vertices
of the polygons are missing. For any noncentral off-circle point p, at most
h−37 polygon vertices are missing or have distance to p outside the chord set.

Count the chord matches by input coset and by output coset up to inversion.
The uniform torsion bound gives 36 per pair. A cyclotomic power m coprime to h
gives 4m per pair and 2m for the identity output. These bounds ensure an
occupied vertex within π/10 of the direction opposite a point of maximum
radius R, and a chord match within π/6 if R exceeds one. The resulting two
distance inequalities contradict the disk bound for the diameter pentagon.

The full argument reuses the existing local H4 scratch formalization from
rich1082_new. Its component sources are credited below.

The atom proof, normalized trace polynomial, power trace bound, and uniform
torsion bound below reuse the H1 sibling
`Erdos1082.erdos_1082.parts.i.R1.H2.R1.H2.R1.H1.lean`.
The chord power bound, omitted-vertex estimate, and pentagon disk estimate
build on the checked lemmas in the H4 checkpoint.
-/

noncomputable section
section

open Classical OMA.R_Erdos1082_erdos_1082_parts_i_R1
open scoped Pointwise
namespace Erdos1082RichPentagon

namespace RichCircle

/-- The root count is adapted from Erdos1082Cover.nth_card in the H1 sibling. -/
lemma mem_polygon (T : Finset Circle) (H : Subgroup Circle) (eq : (H : Set Circle) = T)
    (x : Circle) : x ∈ T ↔ x ^ T.card = 1 := by
  classical
  have one : (1 : Circle) ∈ T := by change _ ∈ (T : Set Circle); rw [←eq]; exact H.one_mem
  have pos := Finset.card_pos.mpr ⟨1,one⟩
  have all (x : Circle) (hx : x ∈ T) : x^T.card = 1 :=
    Circle.coe_injective (by simpa using finite_subgroup_root T H eq x hx)
  refine ⟨all x, fun hx => ?_⟩
  by_contra hn
  let U := insert x T
  have sub : U.image (fun z : Circle => (z:ℂ)) ⊆ (Polynomial.nthRoots T.card (1:ℂ)).toFinset := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    have e : w^T.card=1 := by rcases Finset.mem_insert.mp hw with rfl|hh; exact hx; exact all w hh
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots pos).mpr (congrArg ((↑):Circle→ℂ) e))
  have h := (Finset.card_le_card sub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _))
  have ec : (U.image (fun z : Circle => (z:ℂ))).card=U.card := Finset.card_image_of_injective _ Circle.coe_injective
  rw [ec,show U.card=T.card+1 from Finset.card_insert_of_notMem hn] at h
  omega

def arc (u : Circle) (k : ℕ) (z : Circle) : Prop :=
  ∃ v : ℝ, |v| ≤ Real.pi / k ∧ z = u * Circle.exp v

lemma polygon_arc (a u : Circle) (T : Finset Circle) (H : Subgroup Circle)
    (eq : (H:Set Circle)=T) (k : ℕ) (hk : 2 ≤ k) :
    T.card / k ≤ ((({a}:Finset Circle)*T).filter (arc u k)).card := by
  classical
  let h := T.card
  have one : (1:Circle) ∈ T := by change _ ∈ (T:Set Circle); rw [←eq]; exact H.one_mem
  have hp : 0 < (h:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1,one⟩)
  have kp : 0 < (k:ℝ) := by positivity
  let d := 2*Real.pi/h
  have dp : 0 < d := by dsimp [d]; positivity
  have hd : d*h=2*Real.pi := div_mul_cancel₀ _ hp.ne'
  obtain ⟨θ,hθ⟩ := Circle.exp_surjective (u/a)
  have ua : a * Circle.exp θ = u := by rw [hθ,mul_comm,div_mul_cancel]
  let L := θ - Real.pi/k
  let n : ℤ := ⌈L/d⌉
  have nl : L ≤ n*d := (div_le_iff₀ dp).mp (Int.le_ceil _)
  have nu : n*d < L+d := by
    have e := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (L/d)) dp
    rwa [add_mul,div_mul_cancel₀ _ dp.ne',one_mul] at e
  let v (i : ℕ) := (n+i)*d - θ
  let Z (i : ℕ) := u * Circle.exp (v i)
  have bound (i : ℕ) (hi : i ∈ Finset.range (h/k)) : |v i| ≤ Real.pi/k := by
    have hc : (i+1)*k ≤ h := (Nat.le_div_iff_mul_le (by omega)).mp (Finset.mem_range.mp hi)
    have hh : ((i:ℝ)+1)*k ≤ h := by exact_mod_cast hc
    have len : ((i:ℝ)+1)*d ≤ 2*Real.pi/k := by
      apply (le_div_iff₀ kp).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hh dp.le,hd]
    have ip : 0 ≤ (i:ℝ)*d := by positivity
    dsimp only [v]
    dsimp only [L] at nl nu
    rw [abs_le]
    rw [mul_div_assoc] at len
    constructor <;> linarith
  have mem (i : ℕ) (hi : i ∈ Finset.range (h/k)) :
      Z i ∈ (({a}:Finset Circle)*T).filter (arc u k) := by
    refine Finset.mem_filter.mpr ⟨?_,v i,bound i hi,rfl⟩
    have root : Circle.exp (((n:ℝ)+i)*d) ∈ T := by
      apply (mem_polygon T H eq _).mpr
      rw [←Circle.exp_natCast_mul]
      change Circle.exp ((h:ℝ)*(((n:ℝ)+i)*d)) = 1
      rw [show (h:ℝ)*(((n:ℝ)+i)*d) = (((n+i:ℤ):ℝ))*(2*Real.pi) by push_cast; linear_combination ((n:ℝ)+i)*hd]
      exact Circle.exp_int_mul_two_pi _
    refine Finset.mem_mul.mpr ⟨a,Finset.mem_singleton_self _,_,root,?_⟩
    dsimp only [Z,v]
    rw [←ua,Circle.exp_sub,mul_assoc,mul_comm (Circle.exp θ),div_mul_cancel]
  have inj : Set.InjOn Z (Finset.range (h/k)) := by
    intro i hi j hj eqz
    have w : Real.pi / (k:ℝ) ≤ Real.pi / 2 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hk)
    have into (i : ℕ) (hi : i ∈ Finset.range (h/k)) : v i ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := by
      have e := abs_le.mp (bound i hi); constructor <;> linarith [e.1,e.2]
    have e := Circle.exp_injOn_Icc (by linarith [Real.pi_pos] : Real.pi/2 - (-(Real.pi/2)) < 2*Real.pi)
      (into i hi) (into j hj) (mul_left_cancel eqz)
    have w : (i:ℝ) = j := by dsimp only [v] at e; nlinarith [mul_right_cancel₀ dp.ne' (sub_left_inj.mp e)]
    exact_mod_cast w
  have hh := Finset.card_le_card (Finset.image_subset_iff.mpr mem)
  rwa [Finset.card_image_of_injOn inj,Finset.card_range] at hh

variable (T : Finset Circle) (H : Subgroup Circle) (eq : (H:Set Circle)=T)
include H eq

lemma fiber_product (S : Finset Circle) (a : Circle) (ha : a ∈ S) :
    (T*S).filter (fun z => z^T.card=a^T.card) = ({a}:Finset Circle)*T := by
  ext z
  constructor
  · intro hz
    refine Finset.mem_mul.mpr ⟨a,by simp,z/a,(mem_polygon T H eq _).mpr ?_,by simp [mul_comm]⟩
    simp [div_pow,(Finset.mem_filter.mp hz).2]
  · intro hz
    obtain ⟨b,hb,c,hc,rfl⟩ := Finset.mem_mul.mp hz
    obtain rfl := Finset.mem_singleton.mp hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_mul.mpr ⟨c,hc,b,ha,mul_comm ..⟩, by rw [mul_pow,(mem_polygon T H eq _).mp hc,mul_one]⟩

lemma keys_product (S : Finset Circle) :
    (T*S).image (·^T.card) = S.image (·^T.card) := by
  ext x
  constructor
  · intro hx
    obtain ⟨_,hab,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_mul.mp hab
    rw [mul_pow,(mem_polygon T H eq a).mp ha,one_mul]
    exact Finset.mem_image_of_mem _ hb
  · intro hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image_of_mem _ (Finset.mem_mul.mpr ⟨1,(mem_polygon T H eq _).mpr (one_pow _),a,ha,one_mul a⟩)

lemma product_card (S : Finset Circle) : (T*S).card = (S.image (·^T.card)).card*T.card := by
  rw [Finset.card_eq_sum_card_image (fun z : Circle => z^T.card) (T*S),keys_product T H eq]
  calc
    _ = ∑ _ ∈ S.image (·^T.card), T.card := by
      apply Finset.sum_congr rfl
      intro v hv
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
      rw [fiber_product T H eq S a ha,Finset.card_singleton_mul]
    _ = _ := by simp

lemma many_arcs (S : Finset Circle) (u : Circle) (k : ℕ) (hk : 2 ≤ k) :
    (S.image (·^T.card)).card*(T.card/k) ≤ ((T*S).filter (arc u k)).card := by
  classical
  let C := T*S
  let φ := fun z : Circle => z^T.card
  calc
    _ = ∑ _ ∈ S.image φ, T.card/k := by simp [φ]
    _ ≤ ∑ v ∈ S.image φ, ((C.filter (arc u k)).filter (fun z => φ z=v)).card := by
      apply Finset.sum_le_sum
      intro v hv
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
      have e : (C.filter (arc u k)).filter (fun z => φ z=φ a) =
          (({a}:Finset Circle)*T).filter (arc u k) := by
        rw [←fiber_product T H eq S a ha]
        ext z
        simp [C,φ,and_comm,and_left_comm,and_assoc]
      rw [e]
      exact polygon_arc a u T H eq k hk
    _ = _ := by
      have incl : (C.filter (arc u k)).image φ ⊆ S.image φ := by
        rw [←keys_product T H eq S]; exact Finset.image_subset_image (Finset.filter_subset ..)
      rw [Finset.card_eq_sum_card_image φ (C.filter (arc u k))]
      apply Eq.symm (Finset.sum_subset incl ?_)
      intro i _ hi
      apply Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
      intro a ha ee
      exact hi (Finset.mem_image.mpr ⟨a,ha,ee⟩)

/-- Each difference of two distinct occupied cosets is full when the total number
of holes is less than the subgroup order. A more than half full coset supplies the identity fiber. -/
lemma full_differences (S : Finset Circle) (many : 2 ≤ (S.image (·^T.card)).card)
    (few : ((T*S) \ S).card < T.card) : T*(S/S) = S/S := by
  classical
  let h := T.card
  let φ := fun z : Circle => z^h
  let C := T*S
  let I := S.image φ
  have incl : S ⊆ C := fun a ha => Finset.mem_mul.mpr ⟨1,(mem_polygon T H eq _).mpr (one_pow _),a,ha,one_mul a⟩
  have cc : C.card=I.card*h := product_card T H eq S
  have Cbig : 2*h ≤ C.card := cc ▸ Nat.mul_le_mul_right h many
  have split := Finset.card_sdiff_add_card_eq_card incl
  change (C \ S).card < h at few
  obtain ⟨v,hv,dense⟩ : ∃ v∈I, h < 2*(S.filter (φ · = v)).card := by
    by_contra! hed
    have e := Finset.sum_le_sum hed
    change ∑ v ∈ I, 2*(S.filter (φ · = v)).card ≤ ∑ _ ∈ I, h at e
    rw [←Finset.mul_sum,←Finset.card_eq_sum_card_image] at e
    simp only [Finset.sum_const,nsmul_eq_mul] at e
    have ee : 2*S.card ≤ C.card := by rw [cc]; simpa using e
    omega
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hv
  apply Finset.Subset.antisymm _ (fun w hw => Finset.mem_mul.mpr ⟨1,(mem_polygon T H eq _).mpr (one_pow _),w,hw,one_mul w⟩)
  rintro w hw
  obtain ⟨s,hs,_,hab,rfl⟩ := Finset.mem_mul.mp hw
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_div.mp hab
  let w := s*(a/b)
  have kw : φ w = φ a / φ b := by dsimp [φ,w,h]; rw [mul_pow,div_pow,(mem_polygon T H eq _).mp hs,one_mul]
  change w ∈ S/S
  by_contra out
  let B (x : Circle) := C.filter (φ · = φ x)
  have Bcard (x) (hx : x∈S) : (B x).card=h := by
    rw [show B x = ({x}:Finset Circle)*T from fiber_product T H eq S x hx,Finset.card_singleton_mul]
  have inside (x y : Circle) (hy : y∈S) (ke : φ w*φ x=φ y) :
      ((B x) ∩ S).image (w * ·) ⊆ B y \ S := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hBu,hSu⟩ := Finset.mem_inter.mp hu
    have kua := (Finset.mem_filter.mp hBu).2
    have ku : φ (w*u)=φ y := by change (w*u)^h=_; rw [mul_pow]; exact (congrArg (φ w * ·) kua).trans ke
    have ht : (w*u)/y ∈ T := (mem_polygon T H eq _).mpr (by rw [div_pow]; change φ (w*u)/φ y=1; simp [ku])
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_mul.mpr ⟨_,ht,y,hy,div_mul_cancel ..⟩,ku⟩,?_⟩
    intro hz
    exact out (Finset.mem_div.mpr ⟨_,hz,u,hSu,mul_div_cancel_right ..⟩)
  have bound (x y) (hy : y∈S) (ke : φ w*φ x=φ y) :
      ((B x) ∩ S).card ≤ (B y \ S).card := by
    have e := Finset.card_le_card (inside x y hy ke)
    rwa [Finset.card_image_of_injective _ (mul_right_injective w)] at e
  by_cases equal : φ a=φ b
  · have e := bound g g hg (by simp [kw,equal])
    have E : B g ∩ S = S.filter (φ · = φ g) := by
      ext z; simp only [B,Finset.mem_inter,Finset.mem_filter]; exact ⟨fun ⟨⟨_,k⟩,m⟩ => ⟨m,k⟩,fun ⟨m,k⟩ => ⟨⟨incl m,k⟩,m⟩⟩
    have c := Finset.card_sdiff_add_card_inter (B g) S
    rw [Bcard g hg] at c
    rw [←E] at dense
    omega
  · have e := bound b a ha (by rw [kw,div_mul_cancel])
    have dis : Disjoint (B a \ S) (B b \ S) := Finset.disjoint_left.mpr (by
      intro x hx hy
      exact equal ((Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2.symm.trans
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2))
    have sub (x) : B x \ S ⊆ C \ S := Finset.sdiff_subset_sdiff (Finset.filter_subset ..) (by rfl)
    have ht := Finset.card_le_card (Finset.union_subset (sub a) (sub b))
    rw [Finset.card_union_of_disjoint dis] at ht
    have c := Finset.card_sdiff_add_card_inter (B b) S
    rw [Bcard b hb] at c
    omega
end RichCircle

section
open Polynomial OMA.R_Erdos1082_erdos_1082_parts_i_R1

namespace Erdos1082GeneralCurve

lemma normalized_trace_poly {L : Type*} [Field L] (u v k h : L) :
    ∀ m : ℕ, ∃ P : Polynomial L, P.natDegree≤2*m ∧ P.coeff 0=(if m=0 then 2 else u^m) ∧
      P.coeff 1=(m:L)*u^(m-1)*k ∧ ∀ z w : L, z≠0 → w≠0 → w+h/w=u/z+v*z+k →
        P.eval z=z^m*(w^m+(h/w)^m)
  | 0 => by refine ⟨C 2,by simp,by simp,by simp,?_⟩; intro z w hz hw he; simp; ring
  | 1 => by
    let F : Polynomial L := C u+C k*X+C v*X^2
    refine ⟨F,by dsimp [F]; compute_degree,by simp [F,mul_coeff_zero],
      by simp [F,mul_coeff_one,coeff_X_pow],?_⟩
    intro z w hz hw he
    simp only [F,eval_add,eval_mul,eval_C,eval_X,eval_pow,pow_one]
    rw [he]; field_simp [hz]; ring
  | n+2 => by
    obtain ⟨P,hP,P₀,P₁,hPv⟩ := normalized_trace_poly u v k h n
    obtain ⟨Q,hQ,Q₀,Q₁,hQv⟩ := normalized_trace_poly u v k h (n+1)
    let F : Polynomial L := C u+C k*X+C v*X^2
    have hF : F.natDegree≤2 := by dsimp [F]; compute_degree
    have F₀ : F.coeff 0=u := by simp [F,mul_coeff_zero]
    have F₁ : F.coeff 1=k := by simp [F,mul_coeff_one,coeff_X_pow]
    let R := F*Q-C h*X^2*P
    refine ⟨R,?_,?_,?_,?_⟩
    · have h₁ := (natDegree_mul_le (p:=F) (q:=Q)).trans (Nat.add_le_add hF hQ)
      have hc : (C h*(X:Polynomial L)^2).natDegree≤2 := by compute_degree
      have h₂ := (natDegree_mul_le (p:=C h*X^2) (q:=P)).trans (Nat.add_le_add hc hP)
      exact (natDegree_sub_le ..).trans (max_le (by omega) (by omega))
    · simp only [R,coeff_sub,mul_coeff_zero,F₀,Q₀,Nat.add_eq_zero_iff,Nat.succ_ne_self, and_false,if_false]
      simp [coeff_X_pow,pow_succ]; ring
    · simp only [R,coeff_sub,mul_coeff_one,mul_coeff_zero,F₀,F₁,Q₀,Q₁]
      simp [coeff_X_pow,pow_succ]; ring
    · intro z w hz hw he
      simp only [R,eval_sub,eval_mul,eval_C,eval_pow,eval_X,hPv _ _ hz hw he,hQv _ _ hz hw he]
      have hFe : F.eval z=(w+h/w)*z := by
        simp only [F,eval_add,eval_mul,eval_C,eval_X,eval_pow]
        rw [he]; field_simp [hz]; ring
      rw [hFe]
      have hprod : w*(h/w)=h := by field_simp
      calc
        _ = z^(n+2)*((w+h/w)*(w^(n+1)+(h/w)^(n+1))-(w*(h/w))*(w^n+(h/w)^n)) := by rw [hprod]; ring
        _ = _ := by ring

set_option maxHeartbeats 1100000 in
lemma power_trace_bound {L : Type*} [Field L] [CharZero L] (S : Finset L)
    (m : ℕ) (hm : 2 ≤ m) (u v k h U V K H : L) (hu : u≠0) (hk : k≠0) (hh : h≠0) (hH : H≠0)
    (hs : ∀ z∈S, z≠0 ∧ ∃ w : L, w≠0 ∧ w+h/w=u/z+v*z+k ∧
      w^m+H/w^m=U/z^m+V*z^m+K) : S.card≤4*m := by
  classical
  obtain ⟨P,hP,P₀,P₁,heval⟩ := normalized_trace_poly u v k h m
  have hm0 : m≠0 := by omega
  have hm1 : m≠1 := by omega
  have h2m0 : 2*m≠0 := by omega
  have h2m1 : 2*m≠1 := by omega
  rw [if_neg hm0] at P₀
  let α := u^m
  let β := (m:L)*u^(m-1)*k
  have hα : α≠0 := pow_ne_zero _ hu
  have hβ : β≠0 := mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hm0) (pow_ne_zero _ hu)) hk
  let a := U-α
  let δ := H-h^m
  let B : Polynomial L := C U+C K*X^m+C V*X^(2*m)-P
  have B₀ : B.coeff 0=a := by simp [B,a,α,P₀,coeff_C_mul,coeff_X_pow,hm0,h2m0,Ne.symm hm0,Ne.symm h2m0]
  have B₁ : B.coeff 1= -β := by simp [B,β,P₁,coeff_C_mul,coeff_X_pow,hm1,h2m1,Ne.symm hm1,Ne.symm h2m1]
  have hB : B.natDegree≤2*m := by
    dsimp only [B]
    compute_degree <;> omega
  have hB₀ : B≠0 := by intro he; rw [he,coeff_zero] at B₁; exact hβ (neg_eq_zero.mp B₁.symm)
  let R : Polynomial L := C δ*B*P-C (δ^2)*X^(2*m)-C (h^m)*B^2
  have hR : R.natDegree≤4*m := by
    dsimp only [R]
    compute_degree <;> omega
  have hR₀ : R.coeff 0=δ*a*α-h^m*a^2 := by
    simp only [R,coeff_sub,mul_coeff_zero,coeff_C_zero,coeff_X_pow,B₀,P₀,pow_two]
    simp [α,mul_coeff_zero,B₀,h2m0,hm0,Ne.symm h2m0]
  have hR₁ : R.coeff 1=δ*(a*β-β*α)+2*h^m*a*β := by
    simp only [R,pow_two,coeff_sub,mul_coeff_one,mul_coeff_zero,coeff_C,coeff_X_pow,B₀,B₁,P₀,P₁,Ne.symm h2m1,Ne.symm h2m0,if_false,if_true,one_ne_zero,zero_ne_one]
    dsimp only [α,β]; ring
  have hne : R≠0 := by
    intro hzero
    by_cases hd : δ=0
    · have hp : C (h^m)*B^2≠0 := mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ hh)) (pow_ne_zero _ hB₀)
      simp [R,hd,hh,hB₀] at hzero
    rw [hzero,coeff_zero] at hR₀ hR₁
    by_cases ha : a=0
    · rw [ha] at hR₁
      have hz : δ*β*α=0 := by linear_combination hR₁
      exact (mul_ne_zero (mul_ne_zero hd hβ) hα) hz
    have ht : δ*α=h^m*a := by
      apply (mul_left_inj' ha).mp
      linear_combination -hR₀
    have he : a*β*H=0 := by
      dsimp only [δ] at hR₁ ht
      linear_combination -hR₁+β*ht
    exact (mul_ne_zero (mul_ne_zero ha hβ) hH) he
  have hsub : S⊆R.roots.toFinset := by
    intro z hz
    obtain ⟨hz,w,hw,hl,hm'⟩ := hs z hz
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hne).mpr
    have hz' := pow_ne_zero m hz
    have hw' := pow_ne_zero m hw
    have hPe := heval z w hz hw hl
    have hBe : B.eval z=z^m*(δ/w^m) := by
      simp only [B,eval_sub,eval_add,eval_mul,eval_C,eval_pow,eval_X,hPe]
      have he : U+K*z^m+V*z^(2*m)=z^m*(w^m+H/w^m) := by rw [hm',show 2*m=m+m by omega,pow_add]; field_simp [hz']; ring
      rw [he,div_pow]
      dsimp only [δ]; field_simp [hw']; ring
    change R.eval z=0
    simp only [R,eval_sub,eval_mul,eval_C,eval_X,eval_pow,hBe,hPe,div_pow]
    rw [show 2*m=m+m by omega,pow_add]
    dsimp only [δ]; field_simp [hw']; ring
  exact (Finset.card_le_card hsub).trans <| (Multiset.toFinset_card_le _).trans <| (card_roots' R).trans hR

end Erdos1082GeneralCurve

namespace Erdos1082Uniform

lemma zero_poly_of_points {L : Type*} [Field L] (S : Finset L) (n : ℕ) (P : Polynomial L)
    (hsize : n<S.card) (hdeg : P.natDegree≤n) (hz : ∀ z∈S,P.eval z=0) : P=0 := by
  classical
  by_contra hn
  have hsub : S⊆P.roots.toFinset := fun z he => Multiset.mem_toFinset.mpr ((mem_roots hn).mpr (hz z he))
  have hh := (Finset.card_le_card hsub).trans <| (Multiset.toFinset_card_le _).trans <| (card_roots' P).trans hdeg
  omega

lemma linear_trace_rigidity {L : Type*} [Field L] [CharZero L] (S : Finset L) (hsz : 4<S.card)
    (u v k h U V K H : L) (hu : u≠0) (hv : v≠0) (hk : k≠0)
    (hs : ∀ z∈S, z≠0 ∧ ∃ w : L, w≠0 ∧ w+h/w=u/z+v*z+k ∧ w+H/w=U/z+V*z+K) :
    H=h ∧ U=u ∧ V=v ∧ K=k := by
  classical
  let a := U-u
  let b := V-v
  let c := K-k
  let δ := H-h
  have eqs (z : L) (hz : z∈S) : z≠0 ∧ ∃ w : L, w≠0 ∧ w+h/w=u/z+v*z+k ∧ a/z+b*z+c=δ/w := by
    obtain ⟨hz,w,hw,h₁,h₂⟩ := hs z hz
    refine ⟨hz,w,hw,h₁,?_⟩
    dsimp only [a,b,c,δ]; linear_combination h₁ - h₂
  by_cases hd : δ=0
  · let P : Polynomial L := C a+C c*X+C b*X^2
    have hp := zero_poly_of_points S 2 P (by omega) (by dsimp [P]; compute_degree) (by
      intro z hz
      obtain ⟨hz,w,hw,_,he⟩ := eqs z hz
      rw [hd,zero_div] at he
      simp only [P,eval_add,eval_C,eval_mul,eval_X,eval_pow]
      field_simp [hz] at he
      linear_combination he)
    have h₀ := congrArg (fun Q : Polynomial L => Q.coeff 0) hp
    have h₁ := congrArg (fun Q : Polynomial L => Q.coeff 1) hp
    have h₂ := congrArg (fun Q : Polynomial L => Q.coeff 2) hp
    simp only [P,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero] at h₀ h₁ h₂
    norm_num at h₀ h₁ h₂
    exact ⟨sub_eq_zero.mp hd,sub_eq_zero.mp h₀,sub_eq_zero.mp h₂,sub_eq_zero.mp h₁⟩
  let A := δ*u-h*a
  let B := δ*v-h*b
  let Cc := δ*k-h*c
  let Q : Polynomial L := C (a*A)+C (a*Cc+c*A)*X+C (a*B+b*A+c*Cc-δ^2)*X^2+
    C (b*Cc+c*B)*X^3+C (b*B)*X^4
  have hQ := zero_poly_of_points S 4 Q hsz (by dsimp [Q]; compute_degree) (by
    intro z hz
    obtain ⟨hz,w,hw,he,hdw⟩ := eqs z hz
    have other : A/z+B*z+Cc=δ*w := by
      calc
        _=δ*(u/z+v*z+k)-h*(a/z+b*z+c) := by dsimp only [A,B,Cc] <;> ring
        _=_ := by rw [←he,hdw] <;> ring
    have prod : (a/z+b*z+c)*(A/z+B*z+Cc)=δ^2 := by rw [hdw,other]; field_simp [hw] <;> ring
    simp only [Q,eval_add,eval_mul,eval_C,eval_X,eval_pow]
    field_simp [hz] at prod
    linear_combination prod)
  have e₀ := congrArg (fun Q : Polynomial L => Q.coeff 0) hQ
  have e₁ := congrArg (fun Q : Polynomial L => Q.coeff 1) hQ
  have e₂ := congrArg (fun Q : Polynomial L => Q.coeff 2) hQ
  have e₃ := congrArg (fun Q : Polynomial L => Q.coeff 3) hQ
  have e₄ := congrArg (fun Q : Polynomial L => Q.coeff 4) hQ
  simp only [Q,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero] at e₀ e₁ e₂ e₃ e₄
  norm_num at e₀ e₁ e₂ e₃ e₄
  have neq (x y z : L) (hx : x≠0) (he : z=δ*x-h*y) : z+h*y≠0 := by rw [he]; simpa using mul_ne_zero hd hx
  have ha := neq u a A hu rfl
  have hb := neq v b B hv rfl
  have hcc := neq k c Cc hk rfl
  have splitrow (a A c Cc : L) (zero : a*A=0) (lin : a*Cc+c*A=0) (hn : A+h*a≠0) :
      (a=0 ∧ c=0) ∨ (A=0 ∧ Cc=0) := by
    rcases mul_eq_zero.mp zero with ha|hA
    · left
      have hA' : A≠0 := by simpa [ha] using hn
      have hc : c*A=0 := by simpa [ha] using lin
      exact ⟨ha,(mul_eq_zero.mp hc).resolve_right hA'⟩
    · right
      have ha' : a≠0 := fun he => hn (by simp [hA,he])
      have hc : a*Cc=0 := by simpa [hA] using lin
      exact ⟨hA,(mul_eq_zero.mp hc).resolve_left ha'⟩
  exfalso
  rcases splitrow a A c Cc (mul_eq_zero.mpr e₀) e₁ ha with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
    rcases splitrow b B c Cc (mul_eq_zero.mpr e₄) e₃ hb with ⟨h₃,h₄⟩|⟨h₃,h₄⟩ <;>
    simp_all [h₁,h₂,h₃,h₄]

lemma projected_nonzero_relation {ι : Type*} [Fintype ι] (K : IntermediateField ℚ ℂ) (z w : ι→K)
    (a b k c d : ℂ) (ha : a≠0) (hb : b≠0) (hk : k≠0) (hc : c≠0) (hd : d≠0)
    (hnzw : ∀ i, z i≠0 ∧ w i≠0)
    (he : ∀ i, c*(w i:ℂ)+d/(w i:ℂ)=a/(z i:ℂ)+b*(z i:ℂ)+k)
    (hgood : ∀ i, a/(z i:ℂ)+b*(z i:ℂ)≠0 ∧ a/(z i:ℂ)+b*(z i:ℂ)+k≠0) :
    ∃ u v κ h : K, u≠0 ∧ v≠0 ∧ κ≠0 ∧ h≠0 ∧ ∀ i,
      w i+h/w i=u/z i+v*z i+κ ∧ u/z i+v*z i≠0 ∧ u/z i+v*z i+κ≠0 := by
  classical
  let X (i : ι) := a/(z i:ℂ)+b*(z i:ℂ)
  let M : Finset ℂ := ({a,b,k,c,d} ∪ Finset.univ.image X ∪ Finset.univ.image (fun i => X i+k)).erase 0
  obtain ⟨F,hF⟩ := Module.exists_dual_forall_apply_ne_zero (K:=K) (fun x : M => x.1)
    (fun x => (Finset.mem_erase.mp x.2).1)
  have hfa : F a≠0 := hF ⟨a,by simp [M,ha]⟩
  have hfb : F b≠0 := hF ⟨b,by simp [M,hb]⟩
  have hfk : F k≠0 := hF ⟨k,by simp [M,hk]⟩
  have hfc : F c≠0 := hF ⟨c,by simp [M,hc]⟩
  have hfd : F d≠0 := hF ⟨d,by simp [M,hd]⟩
  let u := F a/F c
  let v := F b/F c
  let κ := F k/F c
  let h := F d/F c
  refine ⟨u,v,κ,h,div_ne_zero hfa hfc,div_ne_zero hfb hfc,div_ne_zero hfk hfc,div_ne_zero hfd hfc,?_⟩
  intro i
  obtain ⟨hz,hw⟩ := hnzw i
  have hfx : F (X i)≠0 := hF ⟨X i,Finset.mem_erase.mpr ⟨(hgood i).1,
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem X (Finset.mem_univ i)))⟩⟩
  have hfy : F (X i+k)≠0 := hF ⟨X i+k,Finset.mem_erase.mpr ⟨(hgood i).2,
    Finset.mem_union_right _ (Finset.mem_image_of_mem (fun j => X j+k) (Finset.mem_univ i))⟩⟩
  have heX : X i = (z i)⁻¹ • a + z i • b := by
    change a/(z i:ℂ)+b*(z i:ℂ)=(z i:ℂ)⁻¹*a+(z i:ℂ)*b
    simp only [div_eq_mul_inv,mul_comm]
  have hlin : F (X i) = F c*(u/z i+v*z i) := by
    rw [heX,map_add,LinearMap.map_smul,LinearMap.map_smul,smul_eq_mul,smul_eq_mul]
    dsimp only [u,v]
    field_simp [hfc,hz] <;> ring
  have hlin' : F (X i+k)=F c*(u/z i+v*z i+κ) := by
    rw [map_add,hlin]
    dsimp only [κ]; field_simp [hfc] <;> ring
  have heY : X i+k = w i • c+(w i)⁻¹ • d := by
    change a/(z i:ℂ)+b*(z i:ℂ)+k=(w i:ℂ)*c+(w i:ℂ)⁻¹*d
    simpa only [div_eq_mul_inv,mul_comm] using (he i).symm
  have hrel : w i+h/w i=u/z i+v*z i+κ := by
    apply (mul_right_inj' hfc).mp
    rw [←hlin',heY,map_add,LinearMap.map_smul,LinearMap.map_smul,smul_eq_mul,smul_eq_mul]
    dsimp only [h]; field_simp [hfc,hw] <;> ring
  exact ⟨hrel,fun e => hfx (by rw [hlin,e,mul_zero]),fun e => hfy (by rw [hlin',e,mul_zero])⟩

lemma signed_conjugate {L : Type*} [Field L] (σ : L→+*L) (z w u v k h e f : L) (m : ℕ)
    (he : e=1 ∨ e= -1) (hf : f=1 ∨ f= -1) (hz : σ z=e*z^m) (hw : σ w=f*w^m)
    (hrel : w+h/w=u/z+v*z+k) :
    w^m+σ h/w^m=(f*e*σ u)/z^m+(f*e*σ v)*z^m+f*σ k := by
  have hh := congrArg σ hrel
  simp only [map_add,map_mul,map_div₀,hz,hw] at hh
  rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> simp at hh ⊢ <;>
    first | linear_combination hh | linear_combination -hh

lemma unique_sign_pattern {L : Type*} [Field L] [CharZero L] (b d : Bool×Bool)
    (x k y K : L) (hx : x≠0) (hy : x+k≠0) (hk : k≠0)
    (h₁ : x=(if b.2 then 1 else -1)*(if b.1 then 1 else -1)*y)
    (h₂ : k=(if b.2 then 1 else -1)*K)
    (h₃ : x+k=(if d.2 then 1 else -1)*(if d.1 then 1 else -1)*y+(if d.2 then 1 else -1)*K) : b=d := by
  rcases b with ⟨b,c⟩
  rcases d with ⟨d,e⟩
  cases b <;> cases c <;> cases d <;> cases e <;> first | rfl | skip
  all_goals
    exfalso
    simp only [Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul,mul_one,neg_neg,neg_mul,mul_neg] at h₁ h₂ h₃
    subst x
    subst k
    first
    | apply hx; linear_combination (1/2)*h₃
    | apply hx; linear_combination -(1/2)*h₃
    | apply hy; linear_combination (1/2)*h₃
    | apply hy; linear_combination -(1/2)*h₃
    | apply hk; linear_combination (1/2)*h₃
    | apply hk; linear_combination -(1/2)*h₃

lemma projected_data {ι : Type*} [Fintype ι] (n r : ℕ) [NeZero n] (hcop : r.Coprime n)
    (z w : ι→ℂ) (iz : Function.Injective z) (hz : ∀ i, (z i)^n=1) (hw : ∀ i,(w i)^n=1)
    (a b k c d : ℂ) (ha : a≠0) (hb : b≠0) (hk : k≠0) (hc : c≠0) (hd : d≠0)
    (he : ∀ i, c*w i+d/w i=a/z i+b*z i+k)
    (hg : ∀ i, a/z i+b*z i≠0 ∧ a/z i+b*z i+k≠0) :
    ∃ (K : IntermediateField ℚ ℂ) (σ : K→+*K) (Z W : ι→K) (U V C D : K),
      Function.Injective Z ∧ U≠0 ∧ V≠0 ∧ C≠0 ∧ D≠0 ∧ ∀ i,
        (Z i:ℂ)=z i ∧ (W i:ℂ)=w i ∧ Z i≠0 ∧ W i≠0 ∧ Z i^n=1 ∧ W i^n=1 ∧
        σ (Z i)=(Z i)^r ∧ σ (W i)=(W i)^r ∧
        W i+D/W i=U/Z i+V*Z i+C ∧ U/Z i+V*Z i≠0 ∧ U/Z i+V*Z i+C≠0 := by
  classical
  obtain ⟨K,hK,σ,hσ⟩ := automorphism_on_roots n r hcop
  let Z (i : ι) : K := ⟨z i,hK _ (hz i)⟩
  let W (i : ι) : K := ⟨w i,hK _ (hw i)⟩
  have zroot (i : ι) : Z i^n=1 := Subtype.ext (hz i)
  have wroot (i : ι) : W i^n=1 := Subtype.ext (hw i)
  have hzw (i : ι) : Z i≠0 ∧ W i≠0 := by
    refine ⟨fun he => ?_,fun he => ?_⟩
    · have hh := zroot i; simp [he,NeZero.ne n] at hh
    · have hh := wroot i; simp [he,NeZero.ne n] at hh
  obtain ⟨U,V,C,D,hU,hV,hC,hD,hs⟩ := projected_nonzero_relation K Z W a b k c d ha hb hk hc hd hzw he hg
  refine ⟨K,σ,Z,W,U,V,C,D,(fun _ _ h => iz (congrArg ((↑):K→ℂ) h)),hU,hV,hC,hD,?_⟩
  intro i
  exact ⟨rfl,rfl,(hzw i).1,(hzw i).2,zroot i,wroot i,hσ _ (zroot i),hσ _ (wroot i),hs i⟩

set_option maxHeartbeats 2400000 in
lemma nonexceptional_torsion {ι : Type*} [Fintype ι] (n : ℕ) (hn : 0<n)
    (z w : ι→ℂ) (iz : Function.Injective z) (hz : ∀ i,z i^n=1) (hw : ∀ i,w i^n=1)
    (a b k c d : ℂ) (ha : a≠0) (hb : b≠0) (hk : k≠0) (hc : c≠0) (hd : d≠0)
    (he : ∀ i,c*w i+d/w i=a/z i+b*z i+k) (hg : ∀ i,a/z i+b*z i≠0 ∧ a/z i+b*z i+k≠0) :
    Fintype.card ι≤32 := by
  classical
  induction n using Nat.strong_induction_on generalizing z w a b k c d with
  | h n ih =>
    by_contra! hbig
    let : NeZero n := ⟨by omega⟩
    by_cases heven : Even n
    · obtain ⟨m,hm⟩ := heven
      have hn2 : n=2*m := by omega
      let r := if Even m then 1 else 2
      have hcop : (m+r).Coprime n := by
        rw [hn2,Nat.coprime_mul_iff_right]
        by_cases hme : Even m
        · rw [show r=1 by simp [r,hme]]
          constructor
          · rw [Nat.coprime_two_right]; obtain ⟨j,hj⟩ := hme; exact ⟨j,by omega⟩
          · rw [Nat.add_comm,Nat.coprime_add_self_left]; simp
        · rw [show r=2 by simp [r,hme]]
          have ho : Odd m := Nat.not_even_iff_odd.mp hme
          constructor
          · rw [Nat.coprime_two_right]; obtain ⟨j,hj⟩ := ho; exact ⟨j+1,by omega⟩
          · rw [Nat.add_comm,Nat.coprime_add_self_left,Nat.coprime_two_left]; exact ho
      obtain ⟨K,σ,Z,W,U,V,C,D,iZ,hU,hV,hC,hD,data⟩ := projected_data n (m+r) hcop z w iz hz hw a b k c d ha hb hk hc hd he hg
      let eps (b : Bool) : K := if b then 1 else -1
      let cls (i : ι) := (decide (Z i^m=1),decide (W i^m=1))
      have epssign (b : Bool) : eps b=1 ∨ eps b= -1 := by cases b <;> simp [eps]
      have power (x : K) (hx : x^n=1) : x^m=eps (decide (x^m=1)) := by
        have hh : (x^m)^2=1 := by rwa [←pow_mul,Nat.mul_comm,←hn2]
        rcases sq_eq_one_iff.mp hh with he|he <;> simp [he,eps]
      have eqZ (i : ι) : Z i^m=eps (cls i).1 := power _ (data i).2.2.2.2.1
      have eqW (i : ι) : W i^m=eps (cls i).2 := power _ (data i).2.2.2.2.2.1
      have signrel (i : ι) : W i^r+σ D/W i^r =
          (eps (cls i).2*eps (cls i).1*σ U)/Z i^r+(eps (cls i).2*eps (cls i).1*σ V)*Z i^r+eps (cls i).2*σ C := by
        obtain ⟨_,_,_,_,_,_,hσz,hσw,hrel,_,_⟩ := data i
        apply signed_conjugate σ _ _ _ _ _ _ _ _ _ (epssign _) (epssign _) _ _ hrel
        · rw [hσz,pow_add,eqZ]
        · rw [hσw,pow_add,eqW]
      obtain ⟨B,_,hB⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
        (s:=Finset.univ) (fun i (_ : i∈(Finset.univ:Finset ι)) => Finset.mem_univ (cls i))
        (show (Finset.univ:Finset (Bool×Bool)).card*8<(Finset.univ:Finset ι).card by simpa using hbig)
      let I := Finset.univ.filter (fun i => cls i=B)
      let S := I.image Z
      have hsize : 8<S.card := by simpa [S,I,Finset.card_image_of_injective _ iZ] using hB
      let U' := eps B.2*eps B.1*σ U
      let V' := eps B.2*eps B.1*σ V
      let C' := eps B.2*σ C
      have hmatches (x : K) (hx : x∈S) : x≠0 ∧ ∃ y : K, y≠0 ∧ y+D/y=U/x+V*x+C ∧ y^r+σ D/y^r=U'/x^r+V'*x^r+C' := by
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨_,_,hz',hw',_,_,_,_,hh,_,_⟩ := data i
        exact ⟨hz',W i,hw',hh,by simpa only [U',V',C',(Finset.mem_filter.mp hi).2] using signrel i⟩
      by_cases hme : Even m
      · have hr : r=1 := by simp [r,hme]
        have hrig := linear_trace_rigidity S (by omega) U V C D U' V' C' (σ D) hU hV hC
          (fun x hx => by simpa [hr] using hmatches x hx)
        obtain ⟨hD',hU',hV',hC'⟩ := hrig
        have hclass (i : ι) : B=cls i := by
          obtain ⟨_,_,_,_,_,_,_,_,hrel,hx,hy⟩ := data i
          let X := U/Z i+V*Z i
          let Y := (σ U)/Z i+(σ V)*Z i
          apply unique_sign_pattern B (cls i) X C Y (σ C) hx hy hC
          · change U/Z i+V*Z i=eps B.2*eps B.1*((σ U)/Z i+(σ V)*Z i)
            calc
              _=U'/Z i+V'*Z i := by rw [hU',hV']
              _=_ := by dsimp only [U',V']; ring
          · exact hC'.symm
          · change X+C=eps (cls i).2*eps (cls i).1*Y+eps (cls i).2*σ C
            dsimp only [X,Y]
            have hh := signrel i
            rw [hr,pow_one,pow_one,hD',hrel] at hh
            linear_combination hh
        obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (show 0<Fintype.card ι by omega)
        have cz (i : ι) : z i^m=z i₀^m := by
          have hh := (eqZ i).trans ((congrArg (fun b : Bool×Bool => eps b.1) ((hclass i).symm.trans (hclass i₀))).trans (eqZ i₀).symm)
          simpa only [IntermediateField.coe_pow,(data i).1,(data i₀).1] using congrArg ((↑):K→ℂ) hh
        have cw (i : ι) : w i^m=w i₀^m := by
          have hh := (eqW i).trans ((congrArg (fun b : Bool×Bool => eps b.2) ((hclass i).symm.trans (hclass i₀))).trans (eqW i₀).symm)
          simpa only [IntermediateField.coe_pow,(data i).2.1,(data i₀).2.1] using congrArg ((↑):K→ℂ) hh
        have zne (i : ι) : z i≠0 := by intro hh; have h := hz i; simp [hh,NeZero.ne n] at h
        have wne (i : ι) : w i≠0 := by intro hh; have h := hw i; simp [hh,NeZero.ne n] at h
        let z' (i : ι) := z i/z i₀
        let w' (i : ι) := w i/w i₀
        have hx (i : ι) : (a/z i₀)/z' i+(b*z i₀)*z' i=a/z i+b*z i := by
          dsimp only [z']; field_simp [zne i,zne i₀] <;> ring
        have hy (i : ι) : (c*w i₀)*w' i+(d/w i₀)/w' i=c*w i+d/w i := by
          dsimp only [w']; field_simp [wne i,wne i₀] <;> ring
        apply (not_lt_of_ge (ih m (by omega) (by omega) z' w'
          (fun _ _ h => iz ((div_left_inj' (zne i₀)).mp h))
          (fun i => by dsimp only [z']; rw [div_pow,cz i,div_self (pow_ne_zero _ (zne i₀))])
          (fun i => by dsimp only [w']; rw [div_pow,cw i,div_self (pow_ne_zero _ (wne i₀))])
          (a/z i₀) (b*z i₀) k (c*w i₀) (d/w i₀) (div_ne_zero ha (zne i₀)) (mul_ne_zero hb (zne i₀))
          hk (mul_ne_zero hc (wne i₀)) (div_ne_zero hd (wne i₀))
          (fun i => by rw [hx,hy,he]) (fun i => by rw [hx]; exact hg i))) hbig
      · have hr : r=2 := by simp [r,hme]
        have hbound := Erdos1082GeneralCurve.power_trace_bound S 2 (by decide) U V C D U' V' C' (σ D)
          hU hC hD ((_root_.map_ne_zero _).mpr hD) (fun x hx => by simpa [hr] using hmatches x hx)
        omega
    · have hcop := (Nat.not_even_iff_odd.mp heven).coprime_two_left
      obtain ⟨K,σ,Z,W,U,V,C,D,iZ,hU,hV,hC,hD,data⟩ := projected_data n 2 hcop z w iz hz hw a b k c d ha hb hk hc hd he hg
      let S := Finset.univ.image Z
      have hsize : S.card=Fintype.card ι := by simp [S,Finset.card_image_of_injective _ iZ]
      have hbound := Erdos1082GeneralCurve.power_trace_bound S 2 (by decide) U V C D (σ U) (σ V) (σ C) (σ D)
        hU hC hD ((_root_.map_ne_zero _).mpr hD) (by
          intro x hx
          obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨_,_,hz,hw,_,_,hσz,hσw,he,_,_⟩ := data i
          exact ⟨hz,W i,hw,he,by simpa only [map_add,map_div₀,map_mul,hσz,hσw] using congrArg σ he⟩)
      omega

lemma all_torsion_points (T : Finset Circle) (H : Subgroup Circle) (hT : (H:Set Circle)=T)
    (a b k c d : ℂ) (ha : a≠0) (hb : b≠0) (hk : k≠0) (hc : c≠0) (hd : d≠0)
    (S : Finset Circle) (hST : S⊆T) (hm : ∀ z∈S,∃ w∈T,c*(w:ℂ)+d/(w:ℂ)=a/(z:ℂ)+b*(z:ℂ)+k) :
    S.card≤36 := by
  classical
  by_cases hn : T.card=0
  · have := Finset.card_le_card hST; omega
  let X (z : Circle) := a/(z:ℂ)+b*(z:ℂ)
  let F (r : ℂ) := S.filter fun z => X z=r
  have few (r : ℂ) : (F r).card≤2 := by
    let P : Polynomial ℂ := C a-C r*Polynomial.X+C b*Polynomial.X^2
    have hp : P≠0 := by intro he; have h := congrArg (fun Q : Polynomial ℂ => Q.coeff 0) he; simpa [P,mul_coeff_zero,ha] using h
    have deg : P.natDegree≤2 := by dsimp [P]; compute_degree
    let J := (F r).image (fun z : Circle => (z:ℂ))
    have hsub : J⊆P.roots.toFinset := by
      intro z hz
      obtain ⟨z,hzF,rfl⟩ := Finset.mem_image.mp hz
      have he := (Finset.mem_filter.mp hzF).2
      change a/(z:ℂ)+b*(z:ℂ)=r at he
      apply Multiset.mem_toFinset.mpr
      apply (mem_roots hp).mpr
      change P.eval (z:ℂ)=0
      simp only [P,eval_add,eval_sub,eval_mul,eval_C,eval_X,eval_pow]
      field_simp [Circle.coe_ne_zero z] at he
      linear_combination he
    have hj := (Finset.card_le_card hsub).trans <| (Multiset.toFinset_card_le _).trans <| (card_roots' P).trans deg
    have hi : Function.Injective (fun z : Circle => (z:ℂ)) := Circle.coe_injective
    have hcard : J.card=(F r).card := Finset.card_image_of_injective (F r) hi
    exact (le_of_eq hcard.symm).trans hj
  let G := S.filter fun z => X z≠0 ∧ X z+k≠0
  have hsub : S⊆G∪F 0∪F (-k) := by
    intro z hz
    by_cases h : X z=0
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,h⟩))
    by_cases h' : X z+k=0
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,eq_neg_of_add_eq_zero_left h'⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,h,h'⟩))
  have wit (j : G) := hm j.1 (Finset.mem_filter.mp j.2).1
  let w (j : G) := (wit j).choose
  have hG := nonexceptional_torsion T.card (by omega) (fun j : G => (j.1:ℂ)) (fun j => (w j:ℂ))
    (fun _ _ he => Subtype.ext (Circle.coe_injective he)) (fun j => finite_subgroup_root _ _ hT _ (hST (Finset.mem_filter.mp j.2).1))
    (fun j => finite_subgroup_root _ _ hT _ (wit j).choose_spec.1) a b k c d ha hb hk hc hd
    (fun j => (wit j).choose_spec.2) (fun j => (Finset.mem_filter.mp j.2).2)
  rw [Fintype.card_coe] at hG
  have h := Finset.card_le_card hsub
  have := Finset.card_union_le (G∪F 0) (F (-k))
  have := Finset.card_union_le G (F 0)
  have := few 0; have := few (-k); omega

end Erdos1082Uniform
end

namespace Erdos1082GeneralCurve
open Polynomial
lemma chord_power_bound {L : Type*} [Field L] [CharZero L] (S : Finset L)
    (m : ℕ) (hm : 2 ≤ m) (u v k U V K : L) (hu : u ≠ 0) (hk : k ≠ 0)
    (hs : ∀ z∈S, z ≠ 0 ∧ ∃ w : L, w ≠ 0 ∧
      w+1/w=u/z+v*z+k ∧ w^m+1/w^m=U/z^m+V*z^m+K) : S.card ≤ 2*m := by
  classical
  obtain ⟨P,hP,_,h₁,he⟩ := normalized_trace_poly u v k 1 m
  let Q : Polynomial L := C U+C K*X^m+C V*X^(2*m)-P
  have hdeg : Q.natDegree ≤ 2*m := by dsimp [Q]; compute_degree <;> omega
  have hQ : Q ≠ 0 := by
    intro eq
    have hh := congrArg (fun f : Polynomial L => f.coeff 1) eq
    have hm₁ : m ≠ 1 := by omega
    have hm₂ : 2*m ≠ 1 := by omega
    have hm₀ : (m:L) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa [Q,coeff_C_mul,coeff_X_pow,hm₁,hm₂,Ne.symm hm₁,Ne.symm hm₂,h₁,hu,hk,hm₀] using hh
  have sub : S ⊆ Q.roots.toFinset := by
    intro z hz
    obtain ⟨hz,w,hw,e,f⟩ := hs z hz
    apply Multiset.mem_toFinset.mpr ((mem_roots hQ).mpr ?_)
    change Q.eval z = 0
    simp only [Q,eval_sub,eval_add,eval_C,eval_mul,eval_X,eval_pow,he z w hz hw e,
      div_pow,one_pow,f]
    rw [show 2*m=m+m by omega,pow_add]
    field_simp [hz] <;> ring
  exact (Finset.card_le_card sub).trans <|
    (Multiset.toFinset_card_le _).trans <| (card_roots' Q).trans hdeg

end Erdos1082GeneralCurve
namespace RichCircle

open Erdos1082GeneralCurve
/-- Project the coefficients into the cyclotomic field as in the H1 sibling's
projected_nonzero_relation. Equal output coefficients stay equal under this projection. -/
lemma power_count {ι : Type*} [Fintype ι] (n m : ℕ) [NeZero n] (hm : 2 ≤ m) (cop : m.Coprime n)
    (z w : ι→ℂ) (iz : Function.Injective z) (hz : ∀i,z i^n=1) (hw : ∀i,w i^n=1)
    (a b k c d : ℂ) (ha : a≠0) (hk : k≠0) (hc : c≠0) (hd : d≠0)
    (rel : ∀i,c*w i+d/w i=a/z i+b*z i+k) :
    Fintype.card ι ≤ if c=d then 2*m else 4*m := by
  classical
  obtain ⟨K,hK,σ,hσ⟩ := automorphism_on_roots n m cop
  let Z (i : ι) : K := ⟨z i,hK _ (hz i)⟩
  let W (i : ι) : K := ⟨w i,hK _ (hw i)⟩
  let X := Finset.univ.image Z
  have iZ : Function.Injective Z := fun i j e => iz (congrArg Subtype.val e)
  have size : X.card=Fintype.card ι := by simp [X,Finset.card_image_of_injective _ iZ]
  let M : Finset ℂ := {a,k,c,d}
  obtain ⟨F,hF⟩ := Module.exists_dual_forall_apply_ne_zero (K:=K) (fun x : M => x.1)
    (by intro x; have hh := x.2; simp only [M,Finset.mem_insert,Finset.mem_singleton] at hh; rcases hh with e|e|e|e <;> simp_all)
  have fa : F a ≠ 0 := hF ⟨a,by simp [M]⟩
  have fk : F k ≠ 0 := hF ⟨k,by simp [M]⟩
  have fc : F c ≠ 0 := hF ⟨c,by simp [M]⟩
  have fd : F d ≠ 0 := hF ⟨d,by simp [M]⟩
  let A := F a/F c
  let B := F b/F c
  let C := F k/F c
  let D := F d/F c
  have data (x : K) (hx : x∈X) : x≠0 ∧ ∃ y : K, y≠0 ∧
      y+D/y=A/x+B*x+C ∧ y^m+σ D/y^m=σ A/x^m+σ B*x^m+σ C := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    have zr : Z i^n=1 := Subtype.ext (hz i)
    have wr : W i^n=1 := Subtype.ext (hw i)
    have z0 : Z i≠0 := by intro e; simp [e,NeZero.ne n] at zr
    have w0 : W i≠0 := by intro e; simp [e,NeZero.ne n] at wr
    have lin : W i • c + (W i)⁻¹ • d = (Z i)⁻¹ • a + Z i • b + k := by
      change w i*c+(w i)⁻¹*d=(z i)⁻¹*a+z i*b+k
      simpa only [div_eq_mul_inv,mul_comm] using rel i
    have e := congrArg F lin
    simp only [map_add,map_smul,smul_eq_mul] at e
    have r : W i+D/W i=A/Z i+B*Z i+C := by
      dsimp only [D,A,B,C]
      field_simp [w0,z0,fc] at e ⊢
      linear_combination e
    exact ⟨z0,W i,w0,r,by simpa only [map_add,map_div₀,map_mul,hσ _ zr,hσ _ wr] using congrArg σ r⟩
  rw [←size]
  split_ifs with E
  · have ed : D=1 := by simp [D,E,fd]
    exact chord_power_bound X m hm A B C (σ A) (σ B) (σ C) (div_ne_zero fa fc) (div_ne_zero fk fc)
      (fun x hx => by simpa only [ed,map_one] using data x hx)
  · exact power_trace_bound X m hm A B C D (σ A) (σ B) (σ C) (σ D) (div_ne_zero fa fc)
      (div_ne_zero fk fc) (div_ne_zero fd fc) ((map_ne_zero σ).mpr (div_ne_zero fd fc)) data
end RichCircle

namespace RichCircle

def cell (S : Finset Circle) (p : ℂ) (h : ℕ) (i j : Circle) : Finset Circle :=
  S.filter fun z => z^h=i ∧ ∃ w : Circle, w^h=j ∧
    (w:ℂ)+(w:ℂ)⁻¹ = starRingEnd ℂ p*(z:ℂ)+p/(z:ℂ)+(1-(Complex.normSq p:ℂ))

lemma cell_bounds (S T : Finset Circle) (H : Subgroup Circle) (eq : (H:Set Circle)=T)
    (p : ℂ) (hp : p≠0) (off : ‖p‖≠1) (a b : Circle) :
    let X := cell S p T.card (a^T.card) (b^T.card)
    X.card ≤ 36 ∧ ∀ m : ℕ, 2 ≤ m → m.Coprime T.card →
      X.card ≤ if b=1 then 2*m else 4*m := by
  classical
  let h := T.card
  let X := cell S p h (a^h) (b^h)
  let k : ℂ := 1-(Complex.normSq p:ℂ)
  have kn : k≠0 := by
    intro e
    have en := Complex.ofReal_injective (sub_eq_zero.mp e)
    rw [Complex.normSq_eq_norm_sq] at en
    exact off (by nlinarith [norm_nonneg p])
  have hb := Circle.coe_ne_zero b
  have ha := Circle.coe_ne_zero a
  have prop (x : X) := (Finset.mem_filter.mp x.2).2
  let w (x : X) := (prop x).2.choose
  let U (x : X) := x.1/a
  let V (x : X) := w x/b
  have uT (x) : U x ∈ T := (mem_polygon T H eq _).mpr (by simp [U,div_pow,(prop x).1,h])
  have vT (x) : V x ∈ T := (mem_polygon T H eq _).mpr (by
    change (w x/b)^h=1; simp [div_pow,show w x^h=b^h from (prop x).2.choose_spec.1])
  have iu : Function.Injective U := fun _ _ e => Subtype.ext (div_left_inj.mp e)
  have eqn (x : X) : (b:ℂ)*(V x:ℂ)+(b:ℂ)⁻¹/(V x:ℂ) =
      (p/(a:ℂ))/(U x:ℂ)+(starRingEnd ℂ p*(a:ℂ))*(U x:ℂ)+k := by
    have e := (prop x).2.choose_spec.2
    change (w x:ℂ)+(w x:ℂ)⁻¹ = _ at e
    dsimp only [U,V,k,Circle.coe_div]
    field_simp [Circle.coe_ne_zero] at e ⊢
    linear_combination e
  have nz := div_ne_zero hp ha
  have nz' := mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hp) ha
  change X.card ≤ 36 ∧ _
  constructor
  · let B := Finset.univ.image U
    have n := Erdos1082Uniform.all_torsion_points T H eq (p/(a:ℂ)) (starRingEnd ℂ p*(a:ℂ)) k b (b:ℂ)⁻¹
      nz nz' kn hb (inv_ne_zero hb) B (Finset.image_subset_iff.mpr (fun x _ => uT x)) (by
        intro z hz
        obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
        exact ⟨V x,vT x,eqn x⟩)
    simpa [B,Finset.card_image_of_injective _ iu] using n
  · intro m hm cop
    have one : (1:Circle)∈T := (mem_polygon T H eq _).mpr (one_pow _)
    letI : NeZero T.card := ⟨(Finset.card_pos.mpr ⟨1,one⟩).ne'⟩
    have n := power_count T.card m hm cop (fun x => (U x:ℂ)) (fun x => (V x:ℂ))
      (Circle.coe_injective.comp iu) (fun x => finite_subgroup_root _ _ eq _ (uT x))
      (fun x => finite_subgroup_root _ _ eq _ (vT x)) (p/(a:ℂ)) (starRingEnd ℂ p*(a:ℂ)) k b (b:ℂ)⁻¹
      nz kn hb (inv_ne_zero hb) eqn
    rw [Fintype.card_coe] at n
    change X.card ≤ if b=1 then 2*m else 4*m
    split_ifs with eb
    · simpa [eb] using n
    · split_ifs at n <;> omega

lemma matched_cover (S : Finset Circle) (p : ℂ) (h : ℕ) (J : Finset Circle)
    (rep : ∀q∈(S/S).image (·^h),q∈J ∨ q⁻¹∈J) :
    (S.filter fun z : Circle => dist p (z:ℂ)∈distanceSet S) ⊆
      (S.image (·^h)).biUnion (fun i => J.biUnion (cell S p h i)) := by
  intro z hz
  obtain ⟨hz,hd⟩ := Finset.mem_filter.mp hz
  obtain ⟨⟨x,y⟩,hxy,he⟩ := Finset.mem_image.mp hd
  obtain ⟨hx,hy,_⟩ := Finset.mem_offDiag.mp hxy
  let w := x/y
  have hw : w∈S/S := Finset.mem_div.mpr ⟨x,hx,y,hy,rfl⟩
  have ed : dist p (z:ℂ)=dist (w:ℂ) 1 := by
    change dist x y=dist p (z:ℂ) at he
    change dist (x:ℂ) (y:ℂ)=_ at he
    rw [←he,dist_eq_norm,dist_eq_norm]
    change ‖(x:ℂ)-(y:ℂ)‖=‖(x:ℂ)/(y:ℂ)-1‖
    rw [div_sub_one (Circle.coe_ne_zero y),norm_div,Circle.norm_coe,div_one]
  have eqn := chord_equation p z w ed
  refine Finset.mem_biUnion.mpr ⟨z^h,Finset.mem_image_of_mem (·^h) hz,?_⟩
  rcases rep _ (Finset.mem_image_of_mem (·^h) hw) with yes|yes
  · exact Finset.mem_biUnion.mpr ⟨_,yes,Finset.mem_filter.mpr ⟨hz,rfl,w,rfl,eqn⟩⟩
  · exact Finset.mem_biUnion.mpr ⟨_,yes,Finset.mem_filter.mpr ⟨hz,rfl,w⁻¹,inv_pow ..,
      by simpa [Circle.coe_inv,add_comm] using eqn⟩⟩
end RichCircle

namespace RichCircle

lemma matched_sum (S : Finset Circle) (p : ℂ) (h : ℕ) (J : Finset Circle) (L : Circle→ℕ)
    (rep : ∀q∈(S/S).image (·^h),q∈J ∨ q⁻¹∈J)
    (bound : ∀i∈S.image (·^h),∀j∈J,(cell S p h i j).card ≤ L j) :
    (S.filter fun z : Circle => dist p (z:ℂ)∈distanceSet S).card ≤
      (S.image (·^h)).card*(∑j∈J,L j) := by
  let I := S.image (·^h)
  calc
    _ ≤ _ := Finset.card_le_card (matched_cover S p h J rep)
    _ ≤ ∑ i∈I, (J.biUnion (cell S p h i)).card := Finset.card_biUnion_le
    _ ≤ ∑ _∈I, ∑ j∈J,L j := Finset.sum_le_sum (fun i hi =>
      Finset.card_biUnion_le.trans (Finset.sum_le_sum (bound i hi)))
    _ = _ := by simp [I]

lemma matched_bounds (S T : Finset Circle) (H : Subgroup Circle) (eq : (H:Set Circle)=T)
    (p : ℂ) (hp : p≠0) (off : ‖p‖≠1) (J : Finset Circle) (jo : 1∈J)
    (js : J⊆(S/S).image (·^T.card)) (jc : J.card≤(S.image (·^T.card)).card)
    (rep : ∀q∈(S/S).image (·^T.card),q∈J ∨ q⁻¹∈J) :
    let v := (S.filter fun z : Circle => dist p (z:ℂ)∈distanceSet S).card
    let t := (S.image (·^T.card)).card
    v ≤ t*(t*36) ∧ ∀ m : ℕ, 2 ≤ m → m.Coprime T.card → v ≤ t*((t-1)*(4*m)+2*m) := by
  let t := (S.image (·^T.card)).card
  let v := (S.filter fun z : Circle => dist p (z:ℂ)∈distanceSet S).card
  have bounds (i) (hi : i∈S.image (·^T.card)) (j) (hj : j∈J) :
      (cell S p T.card i j).card≤36 ∧ ∀m : ℕ, 2 ≤ m → m.Coprime T.card →
        (cell S p T.card i j).card ≤ if j=1 then 2*m else 4*m := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
    by_cases e : j=1
    · subst j
      simpa using cell_bounds S T H eq p hp off a 1
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp (js hj)
    have bn : b≠1 := by intro ee; simp [ee] at e
    simpa only [if_neg bn,if_neg e] using cell_bounds S T H eq p hp off a b
  change v ≤ t*(t*36) ∧ _
  constructor
  · have h := matched_sum S p T.card J (fun _ => 36) rep (fun i hi j hj => (bounds i hi j hj).1)
    have up := Nat.mul_le_mul_left t (Nat.mul_le_mul_right 36 jc)
    exact (by simpa [v,t] using h : v ≤ t*(J.card*36)).trans up
  · intro m hm cop
    let L := fun j : Circle => if j=1 then 2*m else 4*m
    have h := matched_sum S p T.card J L rep (fun i hi j hj => (bounds i hi j hj).2 m hm cop)
    have e : ∑j∈J,L j = (J.card-1)*(4*m)+2*m := by
      rw [←Finset.sum_erase_add J L jo]
      have ee : ∑j∈J.erase 1,L j=∑_j∈J.erase 1,4*m := Finset.sum_congr rfl
        (fun j hj => if_neg (Finset.mem_erase.mp hj).1)
      simp [ee,L,Finset.card_erase_of_mem jo]
    rw [e] at h
    exact h.trans (Nat.mul_le_mul_left t (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right jc 1)) _))
end RichCircle
namespace RichCircle

lemma labels (Q : Finset Circle) (stable : ∀ x∈Q,x⁻¹∈Q) (one : 1∈Q) :
    ∃ J⊆Q, 1∈J ∧ 2*J.card ≤ Q.card+2 ∧ ∀q∈Q,q∈J ∨ q⁻¹∈J := by
  classical
  letI := linearOrderOfSTO (WellOrderingRel (α:=Circle))
  let J := Q.filter fun z => z ≤ z⁻¹
  let U := Q.filter fun z => z⁻¹ < z
  let V := Q.filter fun z => z < z⁻¹
  let E := Q.filter fun z => z = z⁻¹
  have image : U.image Inv.inv = V := by
    ext z
    constructor
    · intro hz; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hx,lt⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨stable _ hx,by simpa using lt⟩
    · intro hz
      obtain ⟨hz,lt⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_image.mpr ⟨z⁻¹,Finset.mem_filter.mpr ⟨stable _ hz,by simpa using lt⟩,inv_inv z⟩
  have same : U.card=V.card := image ▸ (Finset.card_image_of_injective U inv_injective).symm
  have Qc : J.card+U.card=Q.card := by
    simpa only [J,U,not_le] using (Finset.card_filter_add_card_filter_not (s:=Q) (fun z => z ≤ z⁻¹))
  have je : J=V∪E := by ext x; simp [J,V,E,le_iff_lt_or_eq,and_or_left]
  have ef : E.card ≤ 2 := by
    let f (z : Circle) := (z:ℂ)
    have sub : E.image f ⊆ ({1,-1} : Finset ℂ) := by
      intro z hz; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      have he := (Finset.mem_filter.mp hx).2
      have sq : f x ^ 2=1 := by
        have h : x*x=1 := calc x*x = x*x⁻¹ := congrArg (x * ·) he
                              _ = 1 := mul_inv_cancel x
        simpa [f,pow_two] using congrArg (fun z : Circle => (z:ℂ)) h
      simpa only [Finset.mem_insert,Finset.mem_singleton] using sq_eq_one_iff.mp sq
    have c := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ (show Function.Injective f from Circle.coe_injective)] at c
    exact c.trans (Finset.card_insert_le .. |>.trans (by simp))
  have le := Finset.card_union_le V E
  rw [←je] at le
  refine ⟨J,Finset.filter_subset ..,Finset.mem_filter.mpr ⟨one,by simp⟩,by omega,?_⟩
  intro q hq
  rcases le_total q q⁻¹ with h|h
  · exact Or.inl (Finset.mem_filter.mpr ⟨hq,h⟩)
  · exact Or.inr (Finset.mem_filter.mpr ⟨stable q hq,by simpa using h⟩)
end RichCircle

namespace RichCircle

lemma coset_structure (S T : Finset Circle) (H : Subgroup Circle) (eq : (H:Set Circle)=T)
    (hs : S.Nonempty) (atom : (T*S).card+S.card ≤ T.card+(S/S).card)
    (gap : (S/S).card+37 ≤ 2*S.card) :
    let t := (S.image (·^T.card)).card
    (∃ J⊆(S/S).image (·^T.card), 1∈J ∧ J.card≤t ∧
      ∀q∈(S/S).image (·^T.card),q∈J ∨ q⁻¹∈J) ∧
    (2≤t → 2*((T*S) \ S).card+37 ≤ T.card) := by
  classical
  let h := T.card
  let φ := fun z : Circle => z^h
  let I := S.image φ
  let Q := (S/S).image φ
  let t := I.card
  let u := Q.card
  have inc : S ⊆ T*S := fun x hx => Finset.mem_mul.mpr ⟨1,(mem_polygon T H eq _).mpr (one_pow _),x,hx,one_mul x⟩
  have count := Finset.card_sdiff_add_card_eq_card inc
  have total : (T*S).card=t*h := product_card T H eq S
  have short : ((T*S)\ S).card < h := by dsimp [h]; omega
  have tn : 0<t := Finset.card_pos.mpr (hs.image φ)
  obtain ⟨g,hg⟩ := hs
  have qone : 1∈Q := by
    have hw : g/g ∈ S/S := Finset.mem_div.mpr ⟨g,hg,g,hg,rfl⟩
    exact Finset.mem_image.mpr ⟨g/g,hw,by simp [φ]⟩
  have invQ (q) (hq : q∈Q) : q⁻¹∈Q := by
    obtain ⟨_,hw,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_div.mp hw
    exact Finset.mem_image.mpr ⟨y/x,Finset.mem_div.mpr ⟨y,hy,x,hx,rfl⟩,by simp [φ,div_pow]⟩
  obtain ⟨J,jsub,jo,jc,rep⟩ := labels Q invQ qone
  change (∃ J⊆Q, 1∈J ∧ J.card ≤ t ∧ _) ∧ (2≤t → _)
  by_cases two : 2 ≤ t
  · have full := full_differences T H eq S two short
    have cq : (S/S).card=u*h := full ▸ product_card T H eq (S/S)
    have uh : u+1=2*t := by
      have h1 : u < 2*t := by
        by_contra! hh
        have e := Nat.mul_le_mul_right h hh
        rw [Nat.mul_assoc] at e
        omega
      by_contra! hh
      have e := Nat.mul_le_mul_right h (show u+2≤2*t by omega)
      rw [Nat.add_mul,Nat.mul_assoc] at e
      change (T*S).card+S.card ≤ h+(S/S).card at atom
      omega
    have eqh : u*h+h=2*(t*h) := by rw [←Nat.succ_mul,Nat.succ_eq_add_one,uh,Nat.mul_assoc]
    change 2*J.card ≤ u+2 at jc
    refine ⟨⟨J,jsub,jo,by omega,rep⟩,fun _ => ?_⟩
    change 2*((T*S)\S).card+37 ≤ h
    omega
  · have tone : t=1 := by omega
    obtain ⟨a,ea⟩ := Finset.card_eq_one.mp tone
    have all (z) (hz : z∈S) : φ z=a := Finset.mem_singleton.mp (ea ▸ Finset.mem_image_of_mem φ hz : φ z∈({a}:Finset Circle))
    have sub : Q⊆{1} := by
      intro z hz
      obtain ⟨_,hw,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_div.mp hw
      apply Finset.mem_singleton.mpr
      change (x/y)^h=1
      rw [div_pow]; change φ x/φ y=1; simp [all x hx,all y hy]
    have hq := Finset.card_le_card sub
    rw [Finset.card_singleton] at hq
    exact ⟨⟨J,jsub,jo,by omega,rep⟩,fun h => (two h).elim⟩

lemma arc_point (C B : Finset Circle) (u : Circle) (k : ℕ)
    (hc : (C\B).card < (C.filter (arc u k)).card) : ∃ z∈B,arc u k z := by
  by_contra! none
  have sub : C.filter (arc u k) ⊆ C\B := by
    intro z hz
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hz).1,fun m => none z m (Finset.mem_filter.mp hz).2⟩
  exact (not_lt_of_ge (Finset.card_le_card sub)) hc

lemma opposite (p : ℂ) (hp : p≠0) : ∃ u : Circle, ∀k : ℕ, 2 ≤ k → ∀ z : Circle,arc u k z →
    ‖p‖^2 + 2*‖p‖*Real.cos (Real.pi/k)+1 ≤ dist p (z:ℂ)^2 := by
  let R := ‖p‖
  have rp : 0<R := norm_pos_iff.mpr hp
  let u : Circle := ⟨-p/(R:ℂ),mem_sphere_zero_iff_norm.mpr (by simp [norm_div,R,Real.norm_eq_abs,hp])⟩
  have pe : p = -(u:ℂ)*R := by change p = -(-p/(R:ℂ))*R; field_simp [Complex.ofReal_ne_zero.mpr rp.ne']
  refine ⟨u,?_⟩
  intro k hk z hz
  obtain ⟨v,hv,rfl⟩ := hz
  let w := Circle.exp v
  have e : dist p ((u*w:Circle):ℂ) = ‖(R:ℂ)+(w:ℂ)‖ := by
    rw [dist_eq_norm,Circle.coe_mul,pe,show -(u:ℂ)*R-(u:ℂ)*(w:ℂ) = -(u:ℂ)*((R:ℂ)+(w:ℂ)) by ring,
      norm_mul,norm_neg,Circle.norm_coe,one_mul]
  rw [e,Complex.sq_norm ((R:ℂ)+(w:ℂ)),Complex.normSq_add,Complex.normSq_ofReal,
    Complex.normSq_eq_norm_sq (w:ℂ),Circle.norm_coe,one_pow,Complex.re_ofReal_mul,Complex.conj_re]
  have re : (w:ℂ).re=Real.cos v := Complex.exp_ofReal_mul_I_re v
  rw [re]
  have kp : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have cos := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg v) (div_le_self Real.pi_pos.le kp) hv
  rw [Real.cos_abs] at cos
  change R^2+2*R*_+1 ≤ _
  nlinarith [mul_le_mul_of_nonneg_left cos rp.le]

lemma radii_impossible (R M : ℝ) (rpos : 0 ≤ R) (disk : 8*M^2 ≤ 29*R^2)
    (occupied : R^2+2*R*Real.cos (Real.pi/10)+1 ≤ M^2)
    (matched : R≤1 ∨ R^2+2*R*Real.cos (Real.pi/6)+1 ≤ 4) : False := by
  have c6 : (865:ℝ)/1000 ≤ Real.cos (Real.pi/6) := by
    rw [Real.cos_pi_div_six]; linarith [Real.le_sqrt_of_sq_le (by norm_num : ((173:ℝ)/100)^2≤3)]
  have c10 : (95:ℝ)/100 ≤ Real.cos (Real.pi/10) := by
    rw [show Real.pi/10=Real.pi/5/2 by ring,Real.cos_half (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),Real.cos_pi_div_five]
    apply Real.le_sqrt_of_sq_le
    linarith [Real.le_sqrt_of_sq_le (by norm_num : ((223:ℝ)/100)^2≤5)]
  have upper : R ≤ 1073/1000 := by
    rcases matched with e|e
    · linarith
    · by_contra! hh
      nlinarith [mul_le_mul_of_nonneg_left c6 rpos, sq_nonneg (R-1073/1000)]
  nlinarith [mul_le_mul_of_nonneg_left upper rpos,mul_le_mul_of_nonneg_left c10 rpos]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
lemma arc_budgets (t h : ℕ) (lo : 1≤t)
    (uni : (t-1)*h+37 ≤ t*(t*36))
    (power : ∀m : ℕ, 2 ≤ m → m.Coprime h → (t-1)*h+37 ≤ t*((t-1)*(4*m)+2*m)) :
    h < t*(h/6)+37 ∧ h < 2*(t*(h/10))+37 := by
  by_cases big : 6 ≤ t
  · have a := Nat.mul_le_mul_right (h/6) big
    have b := Nat.mul_le_mul_right (h/10) (show 5 ≤ t by omega)
    omega
  have many : 2 ≤ t := by
    by_contra! hh
    have e : t=1 := by omega
    simp [e] at uni
  have mx : h ≤ 900 := by
    have lower : h ≤ (t-1)*h := Nat.le_mul_of_pos_left h (by omega)
    have upper : t*(t*36) ≤ 5*(5*36) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right 36 (by omega))
    omega
  have finite_check : ∀ T : Fin 6, ∀ H : Fin 901,
      2 ≤ T.val →
      (T.val-1)*H.val+37 ≤ T.val*(T.val*36) →
      (∀m : Fin 8, 2 ≤ m.val → m.val.Coprime H.val →
        (T.val-1)*H.val+37 ≤ T.val*((T.val-1)*(4*m.val)+2*m.val)) →
      H.val < T.val*(H.val/6)+37 ∧ H.val < 2*(T.val*(H.val/10))+37 := by decide
  exact finite_check ⟨t,by omega⟩ ⟨h,by omega⟩ many uni (fun m => power m)
end RichCircle

section
/- An elementary one-atom inequality for multiplication by a finite set. -/
open scoped Pointwise
namespace Erdos1082Atom
variable {G : Type*} [CommGroup G] [DecidableEq G]
private lemma translate_mem (a x : G) (X : Finset G) (hx : x∈X) : a*x∈({a} : Finset G)*X :=
  Finset.mem_mul.mpr ⟨a,by simp,x,hx,rfl⟩

lemma atom (S : Finset G) (hS : S.Nonempty) :
    ∃ (H : Subgroup G) (T : Finset G), (H:Set G)=T ∧
       (T*S).card + S.card ≤ T.card+(S/S).card := by
  classical
  let f := fun X : Finset G => (X*S).card-X.card
  have fadd (X : Finset G) : f X+X.card=(X*S).card := Nat.sub_add_cancel (Finset.card_le_card_mul_right hS)
  let P := fun n : ℕ => ∃ X : Finset G, X.Nonempty ∧ f X=n
  have hP : ∃ n, P n := ⟨f S,S,hS,rfl⟩
  let m := Nat.find hP
  have hleast (X : Finset G) (hX : X.Nonempty) : m≤f X := Nat.find_min' hP ⟨X,hX,rfl⟩
  let Q := fun n : ℕ => ∃ X : Finset G, X.Nonempty ∧ f X=m ∧ X.card=n
  have hQ : ∃ n,Q n := by obtain ⟨X,hX,he⟩ := Nat.find_spec hP; exact ⟨_,X,hX,he,rfl⟩
  obtain ⟨U,hU,hu,hu'⟩ := Nat.find_spec hQ
  have hmin (X : Finset G) (hX : X.Nonempty) (hf : f X=m) : U.card≤X.card :=
    hu' ▸ Nat.find_min' hQ ⟨X,hX,hf,rfl⟩
  have ftr (a : G) (X : Finset G) : f (({a} : Finset G)*X)=f X := by
    dsimp [f]; rw [mul_assoc,Finset.card_singleton_mul,Finset.card_singleton_mul]
  obtain ⟨a,ha⟩ := hU
  let T := ({a⁻¹} : Finset G)*U
  have h1 : 1∈T := by simpa [T] using translate_mem a⁻¹ a U ha
  have hT : T.Nonempty := ⟨1,h1⟩
  have hTc : T.card=U.card := Finset.card_singleton_mul _ _
  have hTf : f T=m := (ftr a⁻¹ U).trans hu
  have tr (x : G) (hx : x∈T) : ({x} : Finset G)*T=T := by
    let Y := ({x} : Finset G)*T
    have hxy : x∈Y := by simpa [Y] using translate_mem x 1 T h1
    have hi : (T∩Y).Nonempty := ⟨x,Finset.mem_inter.mpr ⟨hx,hxy⟩⟩
    have hun : (T∪Y).Nonempty := hT.mono Finset.subset_union_left
    have hc : ((T∩Y)*S).card≤((T*S)∩(Y*S)).card := Finset.card_le_card Finset.inter_mul_subset
    have cf := Finset.card_union_add_card_inter (T*S) (Y*S)
    have cU := Finset.card_union_add_card_inter T Y
    rw [← Finset.union_mul] at cf
    have cfT := fadd T
    have cfY := fadd Y
    have cfI := fadd (T∩Y)
    have cfU := fadd (T∪Y)
    have hcmp := hleast (T∪Y) hun
    have hcmp' := hleast (T∩Y) hi
    have hYf : f Y=m := (ftr x T).trans hTf
    have hIf : f (T∩Y)=m := by omega
    have cc := hmin (T∩Y) hi hIf
    have eqI : T∩Y=T := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have sub : T⊆Y := by
      intro v hv
      have hv' : v∈T∩Y := by rwa [eqI]
      exact (Finset.mem_inter.mp hv').2
    exact (Finset.eq_of_subset_of_card_le sub (Finset.card_singleton_mul x T).le).symm
  let H : Subgroup G := {
    carrier := T
    one_mem' := h1
    mul_mem' := by
      intro x y hx hy; change x*y∈T; rw [← tr x hx]; exact translate_mem x y T hy
    inv_mem' := by
      intro x hx
      have e : 1∈({x} : Finset G)*T := (tr x hx).symm ▸ h1
      obtain ⟨v,hv,w,hw,he⟩ := Finset.mem_mul.mp e
      have hv' : v=x := Finset.mem_singleton.mp hv
      rw [hv'] at he
      have he' : x⁻¹=w := by calc x⁻¹=x⁻¹*1 := by simp
                                _=x⁻¹*(x*w) := by rw [he]
                                _=w := by simp
      exact he' ▸ hw }
  refine ⟨H,T,rfl,?_⟩
  have hcmp := hleast S⁻¹ (by obtain ⟨v,hv⟩:=hS; exact ⟨v⁻¹,by simpa using hv⟩)
  have hv := fadd S⁻¹
  have hTadd := fadd T
  rw [Finset.card_inv, mul_comm, ← div_eq_mul_inv] at hv
  omega
end Erdos1082Atom
end

/- Cover all missing regular-polygon vertices and all failures to match a chord
using the same cardinality bound. The count of nonmatches follows the proof of
Erdos1082Cover.circle_geometry in the sibling H1 solution. -/

namespace Erdos1082RichCover

lemma omitted_vertices (A : Finset ℂ) (S T : Finset Circle) (H : Subgroup Circle)
    (hT : (H : Set Circle) = T) (inc : ∀ z ∈ S, (z : ℂ) ∈ A)
    (atom : (T*S).card+S.card ≤ T.card+(S/S).card)
    (rich : 2*distinctDistances A+1+37 ≤ 2*S.card)
    (p : ℂ) (hA : p ∈ A) (hp : p ≠ 0) (outside : ‖p‖ ≠ 1) :
    let V := S.filter fun z : Circle => dist p (z:ℂ) ∈ distanceSet S
    ((T*S) \ V).card + 37 ≤ T.card := by
  classical
  let V := S.filter fun z : Circle => dist p (z:ℂ) ∈ distanceSet S
  let U := S.filter fun z : Circle => dist p (z:ℂ) ∉ distanceSet S
  let D := distanceSet A \ distanceSet S
  have incl : distanceSet S ⊆ distanceSet A := by
    intro d hd
    obtain ⟨⟨a,b⟩,he,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨ha,hb,hn⟩ := Finset.mem_offDiag.mp he
    exact Finset.mem_image.mpr ⟨((a:ℂ),(b:ℂ)),Finset.mem_offDiag.mpr
      ⟨inc a ha,inc b hb,Circle.coe_injective.ne hn⟩,rfl⟩
  have sends (z : Circle) (hz : z ∈ U) : dist p (z:ℂ) ∈ D := by
    obtain ⟨hs,hn⟩ := Finset.mem_filter.mp hz
    have he : p ≠ (z:ℂ) := fun e => outside (e ▸ Circle.norm_coe z)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨(p,(z:ℂ)),
      Finset.mem_offDiag.mpr ⟨hA,inc z hs,he⟩,rfl⟩,hn⟩
  have ub : U.card ≤ 2*D.card := by
    by_contra! hh
    obtain ⟨d,_,hd⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to sends
      (show D.card*2<U.card by omega)
    exact (not_lt_of_ge (circle_fibers U p hp d)) hd
  have one : (1:Circle) ∈ T := by change _ ∈ (↑T : Set Circle); rw [←hT]; exact H.one_mem
  have vs : V ⊆ S := Finset.filter_subset _ _
  have sp : S ⊆ T*S := fun s hs => Finset.mem_mul.mpr ⟨1,one,s,hs,one_mul s⟩
  have countUV : V.card+U.card=S.card := Finset.card_filter_add_card_filter_not _
  have countD := Finset.card_sdiff_add_card_eq_card incl
  have countV := Finset.card_sdiff_add_card_eq_card (vs.trans sp)
  have countQ := circle_quotient_card S
  change D.card + distinctDistances S = distinctDistances A at countD
  change ((T*S) \ V).card + 37 ≤ T.card
  omega

end Erdos1082RichCover

/- A disk bound for an equilateral five-cycle, via an exact quadratic inequality. -/

namespace Erdos1082RichDisk

private lemma cyclic_energy (a b c d e : ℝ) :
    8*((a-b)^2+(b-c)^2+(c-d)^2+(d-e)^2+(e-a)^2) ≤
    29*(a^2+b^2+c^2+d^2+e^2) := by
  let s := a+b+c+d+e
  nlinarith only [
    sq_nonneg (15*a+10*(b+e)-7*s),
    sq_nonneg (15*b+10*(c+a)-7*s),
    sq_nonneg (15*c+10*(d+b)-7*s),
    sq_nonneg (15*d+10*(e+c)-7*s),
    sq_nonneg (15*e+10*(a+d)-7*s),
    sq_nonneg s,
    show 0 ≤ 145*s^2 by positivity,
    show (15*a+10*(b+e)-7*s)^2+(15*b+10*(c+a)-7*s)^2+
        (15*c+10*(d+b)-7*s)^2+(15*d+10*(e+c)-7*s)^2+(15*e+10*(a+d)-7*s)^2+
        145*s^2 = 25*(29*(a^2+b^2+c^2+d^2+e^2)-
        8*((a-b)^2+(b-c)^2+(c-d)^2+(d-e)^2+(e-a)^2)) by dsimp [s]; ring]

lemma pentagon_disk (a b c d e : ℂ) (R M : ℝ)
    (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) (hc : ‖c‖ ≤ R) (hd : ‖d‖ ≤ R) (he : ‖e‖ ≤ R)
    (ab : dist a b = M) (bc : dist b c = M) (cd : dist c d = M)
    (de : dist d e = M) (ea : dist e a = M) : 8*M^2 ≤ 29*R^2 := by
  have point (x : ℂ) (hx : ‖x‖ ≤ R) : x.re^2+x.im^2 ≤ R^2 := by
    have h := pow_le_pow_left₀ (norm_nonneg x) hx 2
    rw [Complex.sq_norm] at h
    simpa [Complex.normSq_apply,pow_two] using h
  have edge (x y : ℂ) (h : dist x y = M) :
      (x.re-y.re)^2+(x.im-y.im)^2 = M^2 := by
    rw [dist_eq_norm] at h
    have eq : ‖x-y‖^2=M^2 := congrArg (fun r : ℝ => r^2) h
    rw [Complex.sq_norm] at eq
    simpa [Complex.normSq_apply,pow_two] using eq
  linarith only [cyclic_energy a.re b.re c.re d.re e.re,
    cyclic_energy a.im b.im c.im d.im e.im,point a ha,point b hb,point c hc,
    point d hd,point e he,edge _ _ ab,edge _ _ bc,edge _ _ cd,edge _ _ de,edge _ _ ea]

end Erdos1082RichDisk
namespace RichCircle

lemma unit_impossible (A : Finset ℂ) (S : Finset Circle) (hs : S.Nonempty)
    (inc : ∀z∈S,(z:ℂ)∈A) (rich : 2*distinctDistances A+1+37 ≤ 2*S.card)
    (external : ∃p∈A,p≠0 ∧ ‖p‖≠1) (M : ℝ) (diam : ∀x∈A,∀y∈A,dist x y≤M)
    (a b c d e : ℂ) (ha : a∈A) (hb : b∈A) (hc : c∈A) (hd : d∈A) (he : e∈A)
    (ab : dist a b=M) (bc : dist b c=M) (cd : dist c d=M) (de : dist d e=M) (ea : dist e a=M) : False := by
  classical
  obtain ⟨H,T,eq,atom⟩ := Erdos1082Atom.atom S hs
  let h := T.card
  let t := (S.image (·^h)).card
  let C := T*S
  let V (p : ℂ) := S.filter fun z : Circle => dist p (z:ℂ)∈distanceSet S
  have sp : S⊆C := fun x hx => Finset.mem_mul.mpr ⟨1,(mem_polygon T H eq _).mpr (one_pow _),x,hx,one_mul x⟩
  have cc : C.card=t*h := product_card T H eq S
  have tpos : 0<t := Finset.card_pos.mpr (hs.image _)
  have lower (p : ℂ) (hp : p∈A) (pn : p≠0) (poff : ‖p‖≠1) :
      (C\V p).card+37 ≤ h :=
    Erdos1082RichCover.omitted_vertices A S T H eq inc atom rich p hp pn poff
  have dsub : distanceSet S ⊆ distanceSet A := by
    intro v hv
    obtain ⟨⟨x,y⟩,hm,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hx,hy,ne⟩ := Finset.mem_offDiag.mp hm
    exact Finset.mem_image.mpr ⟨((x:ℂ),(y:ℂ)),Finset.mem_offDiag.mpr
      ⟨inc x hx,inc y hy,Circle.coe_injective.ne ne⟩,rfl⟩
  have gap : (S/S).card+37 ≤ 2*S.card := by
    have le : distinctDistances S ≤ distinctDistances A := Finset.card_le_card dsub
    have ce := circle_quotient_card S
    omega
  obtain ⟨⟨J,js,jo,jc,rep⟩,holes⟩ := coset_structure S T H eq hs atom gap
  obtain ⟨p,hp,pn,poff⟩ := external
  have budget := lower p hp pn poff
  have split := Finset.card_sdiff_add_card_eq_card ((Finset.filter_subset _ _ : V p⊆S).trans sp)
  change (C\V p).card + (V p).card=C.card at split
  have numer : (t-1)*h+37 ≤ (V p).card := by
    have fill : (t-1)*h+h=t*h := by rw [←Nat.succ_mul,show (t-1).succ=t by omega]
    omega
  obtain ⟨uniform,powers⟩ := matched_bounds S T H eq p pn poff J jo js jc rep
  have un : (t-1)*h+37 ≤ t*(t*36) := numer.trans uniform
  have two : 2 ≤ t := by
    by_contra! hh
    have et : t=1 := by omega
    simp [et] at un
  obtain ⟨matchArc,occupiedArc⟩ := arc_budgets t h tpos un (fun m hm cop => numer.trans (powers m hm cop))
  have holesApplied : 2*(C\S).card+37 ≤ h := holes two
  obtain ⟨P,hP,maxP⟩ := Finset.exists_max_image A norm ⟨a,ha⟩
  let R := ‖P‖
  obtain ⟨s,hs'⟩ := hs
  have R1 : 1 ≤ R := by rw [←Circle.norm_coe s]; exact maxP (s:ℂ) (inc s hs')
  have Pn : P≠0 := by intro w; norm_num [R,w] at R1
  obtain ⟨u,far⟩ := opposite P Pn
  have occGt : (C\S).card < (C.filter (arc u 10)).card := by
    have ar : t*(h/10) ≤ (C.filter (arc u 10)).card := many_arcs T H eq S u 10 (by decide)
    omega
  obtain ⟨z,hz,az⟩ := arc_point C S u 10 occGt
  have occ := (far 10 (by decide) z az).trans (pow_le_pow_left₀ dist_nonneg (diam P hP _ (inc z hz)) 2)
  have md := Erdos1082RichDisk.pentagon_disk a b c d e R M (maxP _ ha) (maxP _ hb) (maxP _ hc)
    (maxP _ hd) (maxP _ he) ab bc cd de ea
  apply radii_impossible R M (norm_nonneg _) md occ
  by_cases small : R ≤ 1
  · exact Or.inl small
  right
  have out : ‖P‖≠1 := fun hh => small (le_of_eq hh)
  have fb := lower P hP Pn out
  have arcs : t*(h/6) ≤ (C.filter (arc u 6)).card := many_arcs T H eq S u 6 (by decide)
  obtain ⟨v,hv,av⟩ := arc_point C (V P) u 6 (by omega)
  obtain ⟨_,hh⟩ := Finset.mem_filter.mp hv
  obtain ⟨⟨x,y⟩,_,xy⟩ := Finset.mem_image.mp hh
  have close : dist P (v:ℂ) ≤ 2 := by
    change dist (x:ℂ) (y:ℂ)=dist P (v:ℂ) at xy
    rw [←xy,dist_eq_norm]
    have hh := norm_sub_le (x:ℂ) (y:ℂ)
    rw [Circle.norm_coe,Circle.norm_coe] at hh
    linarith
  exact (far 6 (by decide) v av).trans ((pow_le_pow_left₀ dist_nonneg close 2).trans_eq (by norm_num))
end RichCircle

end Erdos1082RichPentagon

open EuclideanGeometry Erdos1082RichPentagon.RichCircle

theorem OMA.solution : OMA.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1_H2_R1.H4 := by
  classical
  intro A hn hA _ _ _ _ M hM hmax _ _ _ cyc large _ _ _ _ _ _
  exfalso
  obtain ⟨c,r,large⟩ := large
  let B := A.filter fun z => dist z c=r
  have hBA : B⊆A := Finset.filter_subset ..
  have hC (x) (hx : x∈B) := (Finset.mem_filter.mp hx).2
  change A.card+35 < 2*B.card at large
  have hcard : 2<B.card := by omega
  obtain ⟨p,hp,hpc,hpr⟩ : ∃p∈A,p≠c ∧ dist p c≠r := by
    by_contra! none
    have hh := all_but_one_concyclic A c r hn c (fun x hx => none x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx))
    omega
  /- The similarity and distance-set injection follow Erdos1082Cover.planar_threshold
  from the H1 sibling. -/
  have hsub : ¬ B ⊆ {c} := by
    intro h; have hh : B.card ≤ 1 := (Finset.card_le_card h).trans_eq (Finset.card_singleton c); omega
  obtain ⟨x,hx,hxc⟩ := Finset.not_subset.mp hsub
  have hr : 0 < r := (dist_pos.mpr (show x ≠ c by simpa using hxc)).trans_eq (hC x hx)
  let E := Complex.orthonormalBasisOneI.repr.symm
  let F (x : ℝ²) := E (x-c) / (r : ℂ)
  have hdist (x y : ℝ²) : dist (F x) (F y) = dist x y / r := by
    rw [dist_eq_norm]; dsimp only [F]
    rw [←sub_div,norm_div,←map_sub,E.norm_map,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,
      show (x-c)-(y-c) = x-y by abel,dist_eq_norm]
  have hFc : F c = 0 := by simp [F]
  have hnorm (x : ℝ²) : ‖F x‖ = dist x c / r := by rw [←dist_zero_right,← hFc,hdist]
  have hinj : Function.Injective F := by
    intro x y h
    have hxy := hdist x y
    rw [h,dist_self] at hxy
    exact dist_eq_zero.mp ((div_eq_zero_iff.mp hxy.symm).resolve_right hr.ne')
  let G (x : B) : Circle := ⟨F x.1, mem_sphere_zero_iff_norm.mpr (by rw [hnorm,hC _ x.2,div_self hr.ne'])⟩
  let S := B.attach.image G
  let D := (distanceSet A).image (· / r)
  have hG : Function.Injective G := by
    intro u v h
    exact Subtype.ext (hinj (congrArg ((↑) : Circle → ℂ) h))
  have hSc : S.card = B.card := by dsimp [S]; rw [Finset.card_image_of_injective _ hG,Finset.card_attach]
  have hDc : D.card = distinctDistances A := by
    apply Finset.card_image_of_injective
    exact fun _ _ h => (div_left_inj' hr.ne').mp h
  let A' := A.image F
  have hs : S.Nonempty := Finset.card_pos.mp (by omega)
  have SA (z : Circle) (hz : z∈S) : (z:ℂ)∈A' := by
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image_of_mem F (hBA x.2)
  have hpA : F p∈A' := Finset.mem_image_of_mem F hp
  have hDsub : distanceSet A'⊆D := by
    intro d hd
    obtain ⟨⟨x,y⟩,hpair,heq⟩ := Finset.mem_image.mp hd
    obtain ⟨hx,hy,he⟩ := Finset.mem_offDiag.mp hpair
    obtain ⟨x,hxA,ex⟩ := Finset.mem_image.mp hx
    obtain ⟨y,hyA,ey⟩ := Finset.mem_image.mp hy
    change F x=_ at ex
    change F y=_ at ey
    change dist _ _=d at heq
    rw [← ex, ← ey] at heq
    change _≠_ at he
    rw [← ex, ← ey] at he
    have exy : x≠y := fun e => he (congrArg F e)
    exact Finset.mem_image.mpr ⟨dist x y,dist_mem hxA hyA exy,(hdist x y).symm.trans heq⟩
  have hdistA : distinctDistances A'≤distinctDistances A := (Finset.card_le_card hDsub).trans_eq hDc
  have pos : 0<M := by
    obtain ⟨⟨x,y⟩,hxy,ee⟩ := Finset.mem_image.mp hM
    exact ee ▸ dist_pos.mpr (Finset.mem_offDiag.mp hxy).2.2
  have diam (x) (hx : x∈A') (y) (hy : y∈A') : dist x y≤M/r := by
    obtain ⟨x,hxA,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y,hyA,rfl⟩ := Finset.mem_image.mp hy
    rw [hdist]
    apply div_le_div_of_nonneg_right _ hr.le
    by_cases equal : x=y
    · simpa [equal] using pos.le
    exact hmax _ (dist_mem hxA hyA equal)
  obtain ⟨a,b,d,e,g,_,ab,bd,de,eg,ga⟩ := cyc
  apply unit_impossible A' S hs SA (by omega) ⟨F p,hpA,fun eq => hpc (hinj (eq.trans hFc.symm)),
    by rw [hnorm]; exact fun ee => hpr ((div_eq_one_iff_eq hr.ne').mp ee)⟩ (M/r) diam
    (F a.1) (F b.1) (F d.1) (F e.1) (F g.1) (Finset.mem_image_of_mem _ a.2) (Finset.mem_image_of_mem _ b.2)
    (Finset.mem_image_of_mem _ d.2) (Finset.mem_image_of_mem _ e.2) (Finset.mem_image_of_mem _ g.2) <;>
    simp only [hdist,ab,bd,de,eg,ga]

end
