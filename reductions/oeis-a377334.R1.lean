import OMAStatements.S_oeis_a377334

/-!
# Origin deletion for fully symmetric cell-centered polycubes

STATUS: PARTIAL. Pontus von Brömssen conjectured that the count increases at
precisely the multiples of six from order 62. Removing the center proves the
nonincrease at every order congruent to 3 or 5 modulo 6. For the third odd
class, the precise obstruction consists of the polycubes whose every nonzero
cell has a unique largest absolute coordinate. The proof uses the fixed-point
congruence for permutation actions of prime order.
Source: https://oeis.org/A377334
-/

namespace CellPolycube
open OMA.S_oeis_a377334

private def cycle : Equiv.Perm (Fin 3) := Equiv.addRight 1

private def rot (p : Cell) : Cell := fun i => p (cycle i)

private theorem rot_mem {S : Finset Cell} (h : FullySymmetric S) {p} (hp : p ∈ S) :
    rot p ∈ S := by
  change (fun i => p (cycle i)) ∈ S
  exact h p hp cycle (fun _ => false)

private theorem rot_three (p : Cell) : rot (rot (rot p)) = p := by
  funext i
  fin_cases i <;> rfl

private theorem neg_mem {S : Finset Cell} (h : FullySymmetric S) {p} (hp : p ∈ S) :
    -p ∈ S := by
  change (fun i => -p i) ∈ S
  exact h p hp (Equiv.refl _) (fun _ => true)

private theorem zero_mem {S : Finset Cell} (h : FullySymmetric S) (ho : ¬ 2 ∣ S.card) : 0 ∈ S := by
  classical
  let f : Equiv.Perm (↥S) :=
    ⟨fun p => ⟨-p.val, neg_mem h p.property⟩, fun p => ⟨-p.val, neg_mem h p.property⟩,
      fun p => Subtype.ext (neg_neg _), fun p => Subtype.ext (neg_neg _)⟩
  have ord : f ^ 2 ^ 1 = 1 := by
    ext p : 1
    apply Subtype.ext
    change - -p.val = p.val
    simp
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_fixed_point_of_prime (p := 2) (n := 1) (by simpa using ho) ord
  have he : -p.val = p.val := congrArg Subtype.val hp
  have hz : p.val = 0 := by
    funext j
    have := congrFun he j
    change -p.val j = p.val j at this
    change p.val j = 0
    omega
  exact hz ▸ p.property

private theorem transform_ne_zero (p : Cell) (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (hn : p ≠ 0) : (fun i => if s i then -p (σ i) else p (σ i)) ≠ 0 := by
  intro ht
  apply hn
  funext j
  have hh := congrFun ht (σ.symm j)
  cases hs : s (σ.symm j) <;> simpa [hs] using hh

private theorem symmetric_erase {S : Finset Cell} (h : FullySymmetric S) : FullySymmetric (S.erase 0) := by
  intro p hp σ s
  obtain ⟨hn, hm⟩ := Finset.mem_erase.mp hp
  exact Finset.mem_erase.mpr ⟨transform_ne_zero p σ s hn,h p hm σ s⟩

private theorem exists_diagonal {S : Finset Cell} (h : FullySymmetric S) (hn : ¬ 3 ∣ S.card) :
    ∃ p ∈ S, ∀ j, p j = p 0 := by
  classical
  let f : Equiv.Perm (↥S) :=
    ⟨fun p => ⟨rot p.val, rot_mem h p.property⟩,
      fun p => ⟨rot (rot p.val), rot_mem h (rot_mem h p.property)⟩,
      fun p => Subtype.ext (rot_three _), fun p => Subtype.ext (rot_three _)⟩
  have ord : f ^ 3 ^ 1 = 1 := by
    ext p : 1
    apply Subtype.ext
    exact rot_three p.val
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_fixed_point_of_prime (p := 3) (n := 1) (by simpa using hn) ord
  have he : rot p.val = p.val := congrArg Subtype.val hp
  refine ⟨p.val,p.property,?_⟩
  intro j
  fin_cases j
  · rfl
  · exact congrFun he 0
  · exact (congrFun he 1).trans (congrFun he 0)

end CellPolycube

namespace CellPolycube
open OMA.S_oeis_a377334
private abbrev Step (S : Finset Cell) (x y : Cell) := x ∈ S ∧ y ∈ S ∧ FaceAdjacent x y
private abbrev Reach (S : Finset Cell) := Relation.ReflTransGen (Step S)

private def signed (s : Fin 3 → Bool) (σ : Equiv.Perm (Fin 3)) (x : Cell) : Cell :=
  fun j => if s j then -x (σ j) else x (σ j)

private theorem adj_image (s : Fin 3 → Bool) (σ : Equiv.Perm (Fin 3)) {x y : Cell}
    (ha : FaceAdjacent x y) : FaceAdjacent (signed s σ x) (signed s σ y) := by
  obtain ⟨i,hi,ht⟩ := ha
  refine ⟨σ.symm i,?_,?_⟩
  · cases hs : s (σ.symm i) <;> simp [signed,hs,neg_add_eq_sub,abs_sub_comm,hi] at *
  · intro j hj
    have he := ht (σ j) (fun eq => hj <| σ.injective (by simpa using eq))
    simp [signed,he]

private theorem reach_image {S : Finset Cell} (h : FullySymmetric S)
    (s : Fin 3 → Bool) (σ : Equiv.Perm (Fin 3)) {x y : Cell} (r : Reach S x y) :
    Reach S (signed s σ x) (signed s σ y) :=
  r.lift (signed s σ) (fun _ _ ⟨hx,hy,ha⟩ => ⟨h _ hx σ s,h _ hy σ s,adj_image s σ ha⟩)

private theorem reach_rev {S : Finset Cell} {x y : Cell} (r : Reach S x y) : Reach S y x := by
  induction r with
  | refl => exact .refl
  | tail r hs ih =>
    rcases hs with ⟨hx,hy,i,hi,rest⟩
    exact ih.head ⟨hy,hx,i,by rwa [abs_sub_comm],fun j hj => (rest j hj).symm⟩

private def axis (i : Fin 3) (s : ℤ) : Cell := fun j => if j=i then s else 0

private theorem adj_axis {p : Cell} (h : FaceAdjacent 0 p) : ∃ i s, (s=1 ∨ s = -1) ∧ p=axis i s := by
  obtain ⟨i,hi,hr⟩ := h
  have hs : |p i| = 1 := by simpa using hi
  refine ⟨i,p i,by rcases le_total 0 (p i) with hu | hu <;> simp [abs_of_nonneg,abs_of_nonpos,hu] at hs <;> omega,?_⟩
  funext j
  by_cases he : j=i
  · simp [axis,he]
  · simpa [axis,he] using (hr j he).symm

private theorem axis_reach {S : Finset Cell} {p d : Cell} (h : FullySymmetric S)
    (hd : ∀ j, d j = d 0) (hp : FaceAdjacent 0 p) (hr : Reach S p d) :
    ∀ q, FaceAdjacent 0 q → Reach S q d := by
  obtain ⟨i,s,hs,rfl⟩ := adj_axis hp
  have all : ∀ j : Fin 3, Reach S (axis j s) d := by
    intro j
    have r := reach_image h (fun _ => false) (Equiv.swap i j) hr
    have h1 : signed (fun _ => false) (Equiv.swap i j) (axis i s) = axis j s := by
      funext l
      simp [signed,axis,Equiv.swap_apply_eq_iff]
    have h2 : signed (fun _ => false) (Equiv.swap i j) d = d := by
      funext l
      simpa [signed] using (hd ((Equiv.swap i j) l)).trans (hd l).symm
    rwa [h1,h2] at r
  intro q hq
  obtain ⟨j,t,ht,rfl⟩ := adj_axis hq
  by_cases he : t=s
  · simpa [he] using all j
  have ht' : t = -s := by omega
  obtain ⟨k,hk⟩ := exists_ne j
  have r := reach_image h (fun l => decide (l=j)) (Equiv.refl _) ((all j).trans (reach_rev (all k)))
  have ef (l : Fin 3) : signed (fun u => decide (u=j)) (Equiv.refl _) (axis l s) =
      axis l (if l=j then -s else s) := by
    funext u
    by_cases hu : u=l <;> by_cases hq' : u=j <;> simp_all [signed,axis]
  rw [ef, ef, if_pos rfl, if_neg hk] at r
  simpa [ht'] using r.trans (all k)

private theorem last_exit {S : Finset Cell} {p : Cell} (r : Reach S 0 p) (hn : p ≠ 0) :
    ∃ e, FaceAdjacent 0 e ∧ Reach (S.erase 0) e p := by
  induction r with
  | refl => exact False.elim (hn rfl)
  | @tail u v r hv ih =>
    by_cases hu : u=0
    · subst u
      exact ⟨v,hv.2.2,.refl⟩
    · obtain ⟨e,he,rr⟩ := ih hu
      exact ⟨e,he,rr.tail ⟨Finset.mem_erase.mpr ⟨hu,hv.1⟩,
        Finset.mem_erase.mpr ⟨hn,hv.2.1⟩,hv.2.2⟩⟩

private theorem connected_erase {S : Finset Cell} (h : FullySymmetric S) (hc : FaceConnected S)
    (hz : 0 ∈ S) (h3 : ¬3 ∣ (S.erase 0).card) : FaceConnected (S.erase 0) := by
  obtain ⟨d,hd,hh⟩ := exists_diagonal (symmetric_erase h) h3
  obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hd
  obtain ⟨e,he,rr⟩ := last_exit (hc.2 0 hz d hm) hn
  have hub (x : Cell) (hx : x ∈ S.erase 0) : Reach (S.erase 0) x d := by
    obtain ⟨hx0,hxm⟩ := Finset.mem_erase.mp hx
    obtain ⟨u,hu,ru⟩ := last_exit (hc.2 0 hz x hxm) hx0
    exact (reach_rev ru).trans (axis_reach (symmetric_erase h) hh he rr u hu)
  exact ⟨⟨d,hd⟩,fun x hx y hy => (hub x hx).trans (reach_rev (hub y hy))⟩

end CellPolycube

namespace CellPolycube
open OMA.S_oeis_a377334

private abbrev Fam (n : ℕ) : Set (Finset Cell) := {S | S.card=n ∧ FaceConnected S ∧ FullySymmetric S}

private theorem between {S : Finset Cell} {p q : Cell} (r : Reach S p q) (hp : p ∈ S)
    (i : Fin 3) (t : ℤ) (hl : p i ≤ t) (hr : t ≤ q i) :
    ∃ w ∈ S, w i = t := by
  induction r with
  | refl => exact ⟨_,hp,by omega⟩
  | @tail u v r h ih =>
    by_cases hu : t ≤ u i
    · exact ih hu
    · obtain ⟨huS,hvS,j,hj,others⟩ := h
      refine ⟨v,hvS,?_⟩
      by_cases he : i=j
      · subst j
        have hb := (abs_le.mp (le_of_eq hj)).1
        omega
      · have := others i he
        omega

private theorem pos_bound {S : Finset Cell} {p : Cell} (h : FullySymmetric S)
    (hc : FaceConnected S) (hp : p ∈ S) (i : Fin 3) (hpos : 0 ≤ p i) :
    p i ≤ (S.card : ℤ) := by
  have inc : Finset.Icc (0 : ℤ) (p i) ⊆ S.image (fun x => x i) := by
    intro t ht
    obtain ⟨t0,t1⟩ := Finset.mem_Icc.mp ht
    obtain ⟨w,hw,hh⟩ := between (hc.2 _ (neg_mem h hp) _ hp) (neg_mem h hp) i t
      (by change -p i ≤ t; omega) t1
    exact Finset.mem_image.mpr ⟨w,hw,hh⟩
  have bound := (Finset.card_le_card inc).trans (Finset.card_image_le (f:=fun x : Cell => x i))
  rw [Int.card_Icc] at bound
  omega

private theorem finite_family (n : ℕ) : (Fam n).Finite := by
  classical
  let cube : Finset Cell := Fintype.piFinset (fun _ => Finset.Icc (-(n:ℤ)) (n:ℤ))
  apply cube.powerset.finite_toSet.subset
  rintro S ⟨hN,hc,hs⟩
  apply Finset.mem_powerset.mpr
  intro p hp
  apply Fintype.mem_piFinset.mpr
  intro i
  apply Finset.mem_Icc.mpr
  by_cases hl : 0 ≤ p i
  · have hh := pos_bound hs hc hp i hl
    omega
  · have hh := pos_bound hs hc (neg_mem hs hp) i (by change 0 ≤ -p i; omega)
    change -p i ≤ (S.card:ℤ) at hh
    omega

end CellPolycube

namespace CellPolycube
open OMA.S_oeis_a377334

private def Near : Set (Finset Cell) := {S | ∃ p ∈ S, FaceAdjacent 0 p}

private theorem zero_absent {S : Finset Cell} (hs : FullySymmetric S) (he : 2 ∣ S.card) :
    0 ∉ S := by
  intro h0
  have h1 := Finset.card_erase_add_one h0
  have con := zero_mem (symmetric_erase hs) (by omega : ¬2 ∣ (S.erase 0).card)
  simp at con

private theorem inserted {S : Finset Cell} (h : FullySymmetric S) (hc : FaceConnected S)
    (hn : S ∈ Near) : FaceConnected (insert 0 S) ∧ FullySymmetric (insert 0 S) := by
  classical
  obtain ⟨e,he,ha⟩ := hn
  have toHub (x : Cell) (hx : x ∈ insert 0 S) : Reach (insert 0 S) x e := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact .single ⟨by simp, Finset.mem_insert_of_mem he,ha⟩
    · exact (hc.2 x hx e he).lift id (fun _ _ hxy =>
        ⟨Finset.mem_insert_of_mem hxy.1,Finset.mem_insert_of_mem hxy.2.1,hxy.2.2⟩)
  refine ⟨⟨⟨e,Finset.mem_insert_of_mem he⟩,fun x hx y hy =>
      (toHub x hx).trans (reach_rev (toHub y hy))⟩,?_⟩
  intro x hx σ s
  rcases Finset.mem_insert.mp hx with rfl | hx
  · apply Finset.mem_insert.mpr
    left
    funext j
    cases s j <;> simp
  · exact Finset.mem_insert_of_mem (h x hx σ s)

private theorem erase_bijection (m : ℕ) (even : 2 ∣ m) (nontriple : ¬3 ∣ m) :
    polycubeCount (m+1) = ((Fam m) ∩ Near).ncard := by
  classical
  change (Fam (m+1)).ncard = _
  apply Set.ncard_congr (fun S _ => S.erase 0)
  · rintro S ⟨hN,hc,hs⟩
    have hz := zero_mem hs (by omega : ¬2 ∣ S.card)
    have hn : (S.erase 0).card=m := by rw [Finset.card_erase_of_mem hz,hN]; omega
    have hh := connected_erase hs hc hz (hn.symm ▸ nontriple)
    refine ⟨⟨hn,hh,symmetric_erase hs⟩,?_⟩
    obtain ⟨v,hv⟩ := hh.1
    obtain ⟨hv0,hvS⟩ := Finset.mem_erase.mp hv
    obtain ⟨e,he,rr⟩ := last_exit (hc.2 0 hz v hvS) hv0
    have hem : e ∈ S.erase 0 := by
      rcases rr.cases_head with rfl | ⟨w,hw,-⟩
      · exact hv
      · exact hw.1
    exact ⟨e,hem,he⟩
  · rintro S T ⟨hS,-,hs⟩ ⟨hT,-,ht⟩ h
    have s0 := zero_mem hs (by omega : ¬2 ∣ S.card)
    have t0 := zero_mem ht (by omega : ¬2 ∣ T.card)
    simpa [Finset.insert_erase s0,Finset.insert_erase t0] using congrArg (insert 0) h
  · rintro T ⟨⟨hT,hc,hs⟩,near⟩
    have hz := zero_absent hs (hT.symm ▸ even)
    have ins := inserted hs hc near
    exact ⟨insert 0 T,⟨by simp [Finset.card_insert_of_notMem hz,hT],ins⟩,Finset.erase_insert hz⟩

private theorem difference (m : ℕ) (even : 2 ∣ m) (nontriple : ¬3 ∣ m) :
    polycubeCount (m+1) + ((Fam m) \ Near).ncard = polycubeCount m := by
  rw [erase_bijection m even nontriple]
  exact Set.ncard_inter_add_ncard_sdiff_eq_ncard _ _ (finite_family m)

private theorem odd_classes (n : ℕ) (hn : n%6=3 ∨ n%6=5) :
    polycubeCount n ≤ polycubeCount (n-1) := by
  have e := difference (n-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at e
  omega

end CellPolycube

namespace CellPolycube
open OMA.S_oeis_a377334

private def removable : Set (Finset Cell) := {S | FaceConnected (S.erase 0)}

private theorem balance (m : ℕ) (hm : 2 ∣ m) :
    polycubeCount (m+1) + (Fam m \ Near).ncard =
      polycubeCount m + (Fam (m+1) \ removable).ncard := by
  classical
  have eqn : (Fam (m+1) ∩ removable).ncard = (Fam m ∩ Near).ncard := by
    apply Set.ncard_congr (fun S _ => S.erase 0)
    · rintro S ⟨⟨hN,hc,hs⟩,hrem⟩
      have hz := zero_mem hs (by omega : ¬2 ∣ S.card)
      have hn : (S.erase 0).card=m := by rw [Finset.card_erase_of_mem hz,hN]; omega
      refine ⟨⟨hn,hrem,symmetric_erase hs⟩,?_⟩
      obtain ⟨v,hv⟩ := hrem.1
      obtain ⟨hv0,hvS⟩ := Finset.mem_erase.mp hv
      obtain ⟨e,he,rr⟩ := last_exit (hc.2 0 hz v hvS) hv0
      have hem : e ∈ S.erase 0 := by
        rcases rr.cases_head with rfl | ⟨w,hw,-⟩
        · exact hv
        · exact hw.1
      exact ⟨e,hem,he⟩
    · rintro S T ⟨⟨hS,-,hs⟩,-⟩ ⟨⟨hT,-,ht⟩,-⟩ h
      have s0 := zero_mem hs (by omega : ¬2 ∣ S.card)
      have t0 := zero_mem ht (by omega : ¬2 ∣ T.card)
      simpa [Finset.insert_erase s0,Finset.insert_erase t0] using congrArg (insert 0) h
    · rintro T ⟨⟨hT,hc,hs⟩,near⟩
      have hz := zero_absent hs (hT.symm ▸ hm)
      have ins := inserted hs hc near
      refine ⟨insert 0 T,⟨⟨by simp [Finset.card_insert_of_notMem hz,hT],ins⟩,?_⟩,Finset.erase_insert hz⟩
      simpa [removable,Finset.erase_insert hz] using hc
  change (Fam (m+1)).ncard + _ = (Fam m).ncard + _
  have h1 := Set.ncard_inter_add_ncard_sdiff_eq_ncard (Fam (m+1)) removable (finite_family _)
  have h2 := Set.ncard_inter_add_ncard_sdiff_eq_ncard (Fam m) Near (finite_family _)
  omega

end CellPolycube

namespace CellPolycube
open OMA.S_oeis_a377334

private def Dom (i : Fin 3) (x : Cell) : Prop := ∀ j, j ≠ i → |x j| < |x i|

private theorem grad {i j : Fin 3} (hij : i≠j) {x y : Cell} (ha : FaceAdjacent x y) :
    |x i| - |x j| ≤ |y i| - |y j| + 1 := by
  obtain ⟨k,hk,oth⟩ := ha
  have t := abs_sub_abs_le_abs_sub (x k) (y k)
  have u := abs_sub_abs_le_abs_sub (y k) (x k)
  rw [abs_sub_comm (y k) (x k)] at u
  by_cases hi : i=k
  · subst k
    rw [oth j hij.symm]
    omega
  by_cases hj : j=k
  · subst k
    rw [oth i hi]
    omega
  rw [oth i hi,oth j hj]
  omega

private theorem crossing {S : Finset Cell} {i : Fin 3} {x y : Cell} (r : Reach S x y)
    (hx : Dom i x) (hy : ¬Dom i y) :
    ∃ w j, j≠i ∧ |w i|=|w j| ∧ Reach S x w := by
  induction r with
  | refl => contradiction
  | @tail u v prev last ih =>
    by_cases h : Dom i u
    · simp only [Dom,not_forall] at hy
      obtain ⟨j,ne,hh⟩ := hy
      have a := h j ne
      have g := grad ne.symm last.2.2
      exact ⟨v,j,ne,by omega,prev.tail last⟩
    · exact ih h

private theorem perm_two : ∀ (i j u v : Fin 3), i≠j → u≠v →
    ∃ σ : Equiv.Perm (Fin 3), σ u=i ∧ σ v=j := by decide

private theorem axis_signed (s : Fin 3 → Bool) (σ : Equiv.Perm (Fin 3)) (u i : Fin 3)
    (hi : σ u=i) (t : ℤ) : signed s σ (axis i t) = axis u (if s u then -t else t) := by
  funext j
  by_cases eq : j=u
  · subst j
    simp [signed,axis,hi]
  · have ne : σ j ≠ i := fun h => eq (σ.injective (h.trans hi.symm))
    simp [signed,axis,ne,eq]

private theorem move_pair {S : Finset Cell} (h : FullySymmetric S) {i j : Fin 3} {s t : ℤ}
    (hi : i≠j) (hs : s=1 ∨ s = -1) (ht : t=1 ∨ t= -1)
    (r : Reach S (axis i s) (axis j t)) (u v : Fin 3) (a b : ℤ)
    (hu : u≠v) (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) :
    Reach S (axis u a) (axis v b) := by
  obtain ⟨σ,h1,h2⟩ := perm_two i j u v hi hu
  let f := fun l : Fin 3 => if l=u then decide (s≠a) else decide (t≠b)
  have rr := reach_image h f σ r
  rw [axis_signed f σ u i h1,axis_signed f σ v j h2] at rr
  have e1 : (if f u then -s else s)=a := by
    rcases hs with rfl|rfl <;> rcases ha with rfl|rfl <;> simp [f]
  have e2 : (if f v then -t else t)=b := by
    rcases ht with rfl|rfl <;> rcases hb with rfl|rfl <;> simp [f,hu.symm]
  rwa [e1,e2] at rr

private theorem fixed_swap {S : Finset Cell} (h : FullySymmetric S) {i j : Fin 3} {s : ℤ}
    {w : Cell} (_hne : j≠i) (he : |w i|=|w j|) (r : Reach S (axis i s) w) :
    ∃ t, (t=s ∨ t= -s) ∧ Reach S (axis i s) (axis j t) := by
  let σ := Equiv.swap i j
  let f := fun l : Fin 3 => decide (w i≠w j ∧ (l=i ∨ l=j))
  have hw : signed f σ w=w := by
    funext l
    have hh := abs_eq_abs.mp he
    by_cases li : l=i
    · subst l
      by_cases eq : w i=w j <;> simp [signed,σ,f,eq] ; omega
    by_cases lj : l=j
    · subst l
      by_cases eq : w i=w j <;> simp [signed,σ,f,eq] ; omega
    simp [signed,σ,f,Equiv.swap_apply_of_ne_of_ne li lj,li,lj]
  have rr := reach_image h f σ r
  rw [hw,axis_signed f σ j i (Equiv.swap_apply_right _ _)] at rr
  exact ⟨_,by split <;> simp, r.trans (reach_rev rr)⟩

private theorem connected_if_tie {S : Finset Cell} (h : FullySymmetric S) (hc : FaceConnected S)
    (hz : 0 ∈ S) {p : Cell} (hp : p ∈ S.erase 0) (htie : ∀ i, ¬Dom i p) :
    FaceConnected (S.erase 0) := by
  let R := S.erase 0
  have hs := symmetric_erase h
  have exit (x : Cell) (hx : x ∈ R) :
      ∃ i s, (s=1 ∨ s= -1) ∧ Reach R (axis i s) x := by
    obtain ⟨ne,hm⟩ := Finset.mem_erase.mp hx
    obtain ⟨e,he,rr⟩ := last_exit (hc.2 0 hz x hm) ne
    obtain ⟨i,s,sg,rfl⟩ := adj_axis he
    exact ⟨i,s,sg,rr⟩
  obtain ⟨i,s,sg,rr⟩ := exit p hp
  have hd : Dom i (axis i s) := by
    intro j hj
    rcases sg with rfl|rfl <;> simp [axis,hj]
  obtain ⟨w,j,ne,tie,rw'⟩ := crossing rr hd (htie i)
  obtain ⟨t,ht,rt⟩ := fixed_swap hs ne tie rw'
  have st : t=1 ∨ t= -1 := by omega
  have links (u v : Fin 3) (a b : ℤ) (sa : a=1 ∨ a= -1) (sb : b=1 ∨ b= -1) :
      Reach R (axis u a) (axis v b) := by
    by_cases uv : u=v
    · subst v
      obtain ⟨z,hz'⟩ := exists_ne u
      exact (move_pair hs ne.symm sg st rt u z a 1 hz'.symm sa (Or.inl rfl)).trans
        (move_pair hs ne.symm sg st rt z u 1 b hz' (Or.inl rfl) sb)
    · exact move_pair hs ne.symm sg st rt u v a b uv sa sb
  refine ⟨⟨p,hp⟩,?_⟩
  intro x hx y hy
  obtain ⟨u,a,sa,ra⟩ := exit x hx
  obtain ⟨v,b,sb,rb⟩ := exit y hy
  exact ((reach_rev ra).trans (links u v a b sa sb)).trans rb

end CellPolycube

namespace CellPolycube
open OMA.S_oeis_a377334

private theorem dom_axis (i : Fin 3) {s : ℤ} (h : s=1 ∨ s= -1) : Dom i (axis i s) := by
  intro j ne
  rcases h with rfl|rfl <;> simp [axis,ne]

private theorem dom_path {S : Finset Cell} (all : ∀ x ∈ S, ∃ i, Dom i x)
    {x y : Cell} {i : Fin 3} (r : Reach S x y) (dx : Dom i x) : Dom i y := by
  induction r with
  | refl => exact dx
  | @tail u v prev step ih =>
    obtain ⟨j,dj⟩ := all v step.2.1
    by_cases h : j=i
    · simpa [h] using dj
    have h1 := ih j h
    have h2 := dj i (Ne.symm h)
    have h3 := grad (Ne.symm h) step.2.2
    omega

/-- Deleting the center disconnects precisely when each remaining cell has a unique
largest absolute coordinate. The empty remainder is disconnected by source convention. -/
private theorem exact_exception {S : Finset Cell} (h : FullySymmetric S) (hc : FaceConnected S)
    (hz : 0 ∈ S) :
    ¬FaceConnected (S.erase 0) ↔ ∀ x ∈ S.erase 0, ∃ i, Dom i x := by
  classical
  constructor
  · intro bad p hp
    by_contra! ht
    exact bad (connected_if_tie h hc hz hp ht)
  · intro all cr
    obtain ⟨v,hv⟩ := cr.1
    obtain ⟨hv0,hvS⟩ := Finset.mem_erase.mp hv
    obtain ⟨e,ea,er⟩ := last_exit (hc.2 0 hz v hvS) hv0
    have em : e ∈ S.erase 0 := by
      rcases er.cases_head with rfl|⟨w,ww,-⟩
      · exact hv
      · exact ww.1
    obtain ⟨i,s,sg,rfl⟩ := adj_axis ea
    obtain ⟨j,hj⟩ := exists_ne i
    have Sw : (fun l => axis i s (Equiv.swap i j l)) = axis j s := by
      funext l; simp [axis,Equiv.swap_apply_eq_iff]
    have jm := symmetric_erase h _ em (Equiv.swap i j) (fun _ => false)
    change (fun l => axis i s (Equiv.swap i j l)) ∈ S.erase 0 at jm
    rw [Sw] at jm
    have ih := dom_path all (cr.2 _ em _ jm) (dom_axis i sg)
    have a := ih j hj
    have b := dom_axis j sg i hj.symm
    omega

end CellPolycube

open OMA.S_oeis_a377334
namespace CellPolycube
private theorem finish
    (e : ∀ k : ℕ, 31 ≤ k → (polycubeCount (2*k-1) < polycubeCount (2*k) ↔ 3 ∣ k))
    (o : ∀ k : ℕ, 11 ≤ k →
      {S : Finset Cell | S.card = 6*k+1 ∧ FaceConnected S ∧ FullySymmetric S ∧
        ¬FaceConnected (S.erase 0)}.ncard ≤
      {S : Finset Cell | S.card = 6*k ∧ FaceConnected S ∧ FullySymmetric S ∧
        ∀ p ∈ S, ¬FaceAdjacent 0 p}.ncard) :
    ∀ n : ℕ, 62 ≤ n → (polycubeCount (n-1) < polycubeCount n ↔ 6 ∣ n) := by
  intro n hn
  rcases Nat.even_or_odd n with ⟨k,hk⟩ | ⟨k,hk⟩
  · have ne : n=2*k := by omega
    have h := e k (by omega)
    rw [ne]
    exact h.trans (by omega)
  · by_cases hr : n%6=1
    · let k := n/6
      have hn' : n=6*k+1 := by dsimp [k]; omega
      have hh := balance (6*k) (by omega)
      have bad : (Fam (6*k+1) \ removable) =
          {S : Finset Cell | S.card = 6*k+1 ∧ FaceConnected S ∧ FullySymmetric S ∧
             ¬FaceConnected (S.erase 0)} := by ext S; simp [Fam,removable,and_assoc]
      have avoid : (Fam (6*k) \ Near) =
          {S : Finset Cell | S.card = 6*k ∧ FaceConnected S ∧ FullySymmetric S ∧
            ∀ p ∈ S, ¬FaceAdjacent 0 p} := by ext S; simp [Fam,Near,and_assoc]
      rw [bad,avoid] at hh
      have hbound := o k (by omega)
      rw [hn']
      simp only [Nat.add_sub_cancel]
      omega
    · have := odd_classes n (by omega)
      omega
end CellPolycube

open OMA.S_oeis_a377334
namespace OMA.R_oeis_a377334_R1

/-- Compare even orders with their odd predecessors. -/
def H1 : Prop := ∀ k : ℕ, 31 ≤ k →
    (polycubeCount (2*k-1) < polycubeCount (2*k) ↔ 3 ∣ k)

/-- Compare detached axial branches at order 6k+1 with polycubes of size 6k
missing all six cells adjacent to the origin. -/
def H2 : Prop := ∀ k : ℕ, 11 ≤ k →
    {S : Finset Cell | S.card = 6*k+1 ∧ FaceConnected S ∧ FullySymmetric S ∧
      ∀ p ∈ S, p ≠ 0 → ∃ i : Fin 3, ∀ j, j ≠ i → |p j| < |p i|}.ncard ≤
    {S : Finset Cell | S.card = 6*k ∧ FaceConnected S ∧ FullySymmetric S ∧
      ∀ p ∈ S, ¬FaceAdjacent 0 p}.ncard

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a377334.main := by
  intro e o
  apply CellPolycube.finish e
  intro k hk
  have eqn : {S : Finset Cell | S.card = 6*k+1 ∧ FaceConnected S ∧ FullySymmetric S ∧
      ¬FaceConnected (S.erase 0)} =
    {S : Finset Cell | S.card = 6*k+1 ∧ FaceConnected S ∧ FullySymmetric S ∧
      ∀ p ∈ S, p ≠ 0 → ∃ i : Fin 3, ∀ j, j ≠ i → |p j| < |p i|} := by
    ext S
    simp only [Set.mem_ofPred_eq]
    apply and_congr_right
    intro hN
    apply and_congr_right
    intro hc
    apply and_congr_right
    intro hs
    have z := CellPolycube.zero_mem hs (by omega : ¬ 2 ∣ S.card)
    rw [CellPolycube.exact_exception hs hc z]
    simp only [Finset.mem_erase,CellPolycube.Dom]
    aesop
  rw [eqn]
  exact o k hk
end OMA.R_oeis_a377334_R1
