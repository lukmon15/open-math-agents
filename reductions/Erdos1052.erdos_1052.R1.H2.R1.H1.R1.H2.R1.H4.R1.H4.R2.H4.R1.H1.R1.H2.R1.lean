import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H4_R1_H1_R1
import Mathlib

/-!
# Bounding the binary component's 17-adic contribution from the other components

Let B be the simple primes reached from the binary component and C the remaining
simple primes. Cancelling B in the unitary balance identifies the 17-adic charge J of B
within one binary logarithm of the total V of the 2-adic valuations of p+1 for p in C.
In particular 4J ≤ V. Every odd prime dividing the other component, 17^e+1, has
valuation v2(p+1)=1 because e is even. This gives distinct counting questions for
its direct prime divisors and for the remaining primes in C. The three small primes
in H1 are the conclusion of a finite abundance search and an explicit binary sieve.
The binary reachability formulation comes from the parent reduction, PR 81555.
-/

/- Exact dyadic interval for the 17-adic charge of the full binary forest. -/
namespace OMA.BinaryForest
open Finset
open scoped Classical

private theorem good_of_reach {r p a : ℕ} (rP : r.Prime) (r2 : r≠2) (r17 : r≠17)
    (_root : r∣2^a+1) (path : Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y≠2 ∧ y≠17 ∧ y∣x+1) r p) : p.Prime ∧ p≠2 ∧ p≠17 := by
  induction path with
  | refl => exact ⟨rP,r2,r17⟩
  | tail _ h _ => exact ⟨h.1,h.2.1,h.2.2.1⟩

private theorem one {n p : ℕ} (hn : 0<n) (rep : ∀q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=17)
    (pp : p.Prime) (p2 : p≠2) (p17 : p≠17) (pd : p∣n) : n.factorization p=1 := by
  have lo := pp.factorization_pos_of_dvd hn.ne' pd
  have hi : ¬2≤n.factorization p := fun h => p17 ((rep p).mp ⟨pp,p2,(pp.pow_dvd_iff_le_factorization hn.ne').mpr h⟩)
  omega

theorem exact_product {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=17) (aeq : a=padicValNat 2 n) (pos : 0<a) :
    let B := (n.primeFactors.filter (fun p : ℕ => ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r≠17 ∧ r∣2^a+1 ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y≠2 ∧ y≠17 ∧ y∣x+1) r p))
    (2^a+1) * (∏p∈B,(p+1)) =
      2^(∑p∈B,(p+1).factorization 2) * 17^((2^a+1).factorization 17 + ∑p∈B,(p+1).factorization 17) *
      (∏p∈B,p) := by
  classical
  let B := (n.primeFactors.filter (fun p : ℕ => ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r≠17 ∧ r∣2^a+1 ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y≠2 ∧ y≠17 ∧ y∣x+1) r p))
  let N := (2^a+1) * (∏p∈B,(p+1))
  change N = _
  let f (q:ℕ) := 1+q^n.factorization q
  have bal : n.primeFactors.prod f = 2*n := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have ad : n.factorization 2=a := by rw [Nat.factorization_def _ Nat.prime_two,←aeq]
  have two : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,Nat.dvd_of_factorization_pos
    (show n.factorization 2≠0 by omega),hn.2.ne'⟩
  have f2 : f 2=2^a+1 := by simp [f,ad,Nat.add_comm]
  have pay (q) (hq : q∈n.primeFactors) : f q∣2*n := bal ▸ dvd_prod_of_mem f hq
  have ordinary {q} (pr:q.Prime) (ne:q≠2) (dv:q∣2*n) : q∈n.primeFactors := by
    exact Nat.mem_primeFactors.mpr ⟨pr,(pr.dvd_mul.mp dv).resolve_left
      (fun h => ne ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h)),hn.2.ne'⟩
  have inB {r p : ℕ} (pr:r.Prime) (r2:r≠2) (r17:r≠17) (root:r∣2^a+1)
      (path:Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y≠2 ∧ y≠17 ∧ y∣x+1) r p) : p∈B := by
    refine mem_filter.mpr ⟨?_,r,pr,r2,r17,root,path⟩
    induction path with
    | refl => exact ordinary pr r2 (root.trans (f2 ▸ pay 2 two))
    | @tail b c path edge ih =>
      obtain ⟨bp,b2,b17⟩ := good_of_reach pr r2 r17 root path
      have bv := one hn.2 rep bp b2 b17 (Nat.dvd_of_mem_primeFactors ih)
      have bf : f b=b+1 := by simp [f,bv,Nat.add_comm]
      exact ordinary edge.1 edge.2.1 (edge.2.2.2.trans (bf ▸ pay b ih))
  have props (p) (h:p∈B) : p.Prime ∧ p≠2 ∧ p≠17 := by
    obtain ⟨r,pr,r2,r17,root,path⟩ := (mem_filter.mp h).2
    exact good_of_reach pr r2 r17 root path
  have fs (p) (h:p∈B) : f p=p+1 := by
    have pp := props p h
    have e := one hn.2 rep pp.1 pp.2.1 pp.2.2 (Nat.dvd_of_mem_primeFactors (mem_filter.mp h).1)
    simp [f,e,Nat.add_comm]
  have n2 : 2∉B := fun h => (props 2 h).2.1 rfl
  have n17 : 17∉B := fun h => (props 17 h).2.2 rfl
  have sub : insert 2 B ⊆ n.primeFactors := insert_subset two (filter_subset ..)
  have bound : N∣2*n := by
    have d := prod_dvd_prod_of_subset _ _ f sub
    rw [prod_insert n2,f2,bal, Finset.prod_congr rfl fs] at d
    exact d
  have Nx (p) (h:p∈B) : p∣N := by
    obtain ⟨r,pr,r2,r17,root,path⟩ := (mem_filter.mp h).2
    rcases Relation.ReflTransGen.cases_tail path with rfl|⟨c,first,edge⟩
    · exact dvd_mul_of_dvd_left root _
    · exact dvd_mul_of_dvd_right (edge.2.2.2.trans (dvd_prod_of_mem (fun p : ℕ => p+1) (inB pr r2 r17 root first))) _
  have Nz : N≠0 := mul_ne_zero (by positivity) (prod_ne_zero_iff.mpr (fun p _ => Nat.succ_ne_zero p))
  have v1 (p) (h:p∈B) : N.factorization p=1 := by
    obtain ⟨pp,p2,p17⟩ := props p h
    have lo := pp.factorization_pos_of_dvd Nz (Nx p h)
    have hi : ¬2≤N.factorization p := by
      intro x
      have sq := ((pp.pow_dvd_iff_le_factorization Nz).mpr x).trans bound
      have dn := ((pp.odd_of_ne_two p2).coprime_two_right.pow_left 2).dvd_of_dvd_mul_left sq
      exact p17 ((rep p).mp ⟨pp,p2,dn⟩)
    omega
  let C := insert 2 (insert 17 B)
  have cover : N.primeFactors ⊆ C := by
    intro p hp
    obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp hp
    by_cases p2 : p=2
    · exact mem_insert.mpr (.inl p2)
    by_cases p17 : p=17
    · exact mem_insert_of_mem (mem_insert.mpr (.inl p17))
    apply mem_insert_of_mem (mem_insert_of_mem ?_)
    rcases pp.dvd_mul.mp pd with root|pay
    · exact inB pp p2 p17 root .refl
    · obtain ⟨q,hq,edge⟩ := (Prime.dvd_finsetProd_iff pp.prime _).mp pay
      obtain ⟨r,pr,r2,r17,root,path⟩ := (mem_filter.mp hq).2
      exact inB pr r2 r17 root (path.tail ⟨pp,p2,p17,edge⟩)
  have v (p : ℕ) : N.factorization p = (2^a+1).factorization p+∑q∈B,(q+1).factorization p := by
    unfold N
    rw [Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr fun q _ => Nat.succ_ne_zero q),Finsupp.add_apply,
      Nat.factorization_prod_apply (g:=fun p : ℕ => p+1) (fun q _ => Nat.succ_ne_zero q)]
  have v2 : (2^a+1).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by
    have := dvd_pow_self 2 pos.ne'; omega)
  calc N = ∏p∈N.primeFactors,p^N.factorization p := Nat.prod_primeFactors_pow_factorization Nz
       _ = ∏p∈C,p^N.factorization p := prod_subset cover (fun p _ h => by
         have zz : N.factorization p=0 := Finsupp.notMem_support_iff.mp h
         simp [zz])
       _ = _ := by
         unfold C
         rw [prod_insert (by simpa using n2),prod_insert n17,←mul_assoc,v 2,v 17,v2,zero_add]
         congr 1
         exact prod_congr rfl (fun p h => by rw [v1 p h,pow_one])

private theorem two_factor {e : ℕ} : (1+17^e).factorization 2=1 := by
  have hm := (show Nat.ModEq 4 17 1 by decide).pow e
  change 17^e%4=1^e%4 at hm
  rw [one_pow] at hm
  have pos := Nat.prime_two.factorization_pos_of_dvd (show 1+17^e≠0 by omega) (show 2∣1+17^e by omega)
  have hi : ¬2≤(1+17^e).factorization 2 := by
    intro h
    have d := (Nat.prime_two.pow_dvd_iff_le_factorization (show 1+17^e≠0 by omega)).mpr h
    change 4∣1+17^e at d
    omega
  omega

private theorem dyadic_balance {P : Finset ℕ} {a e : ℕ} (ha:0<a)
    (hp : ∀p∈P,p.Prime ∧ p≠2)
    (bal : (2^a+1)*(1+17^e)*(∏p∈P,(p+1))=2^(a+1)*17^e*(∏p∈P,p)) :
    a=∑p∈P,(p+1).factorization 2 := by
  have s0 : (∏p∈P,(p+1))≠0 := prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have p0 : (∏p∈P,p)≠0 := prod_ne_zero_iff.mpr fun p h => (hp p h).1.ne_zero
  have hs : (∏p∈P,(p+1)).factorization 2=∑p∈P,(p+1).factorization 2 :=
    Nat.factorization_prod_apply (g:=fun p : ℕ => p+1) (fun p _ => Nat.succ_ne_zero p)
  have hv : (∏p∈P,p).factorization 2=0 := by
    rw [Nat.factorization_prod_apply (g:=fun p : ℕ => p) (fun p h => (hp p h).1.ne_zero)]
    exact sum_eq_zero (fun p h => Nat.factorization_eq_zero_of_not_dvd
      (fun dv => (hp p h).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hp p h).1).mp dv).symm))
  have hz : (2^a+1).factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd (by
    have := dvd_pow_self 2 ha.ne'; omega)
  have h17 : (17^e).factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd (fun d =>
    (by decide : ¬2∣17) (Nat.prime_two.dvd_of_dvd_pow d))
  have H := congrArg (fun z:ℕ => z.factorization 2) bal
  change ((2^a+1)*(1+17^e)*(∏p∈P,(p+1))).factorization 2 = (2^(a+1)*17^e*(∏p∈P,p)).factorization 2 at H
  rw [Nat.factorization_mul (by positivity) s0,Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
    Nat.factorization_mul (by positivity) p0,Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Finsupp.single_eq_same,hv,hs,hz,h17,two_factor] at H
  omega

/-- An exact budget for the entire set of vertices reachable from the binary seed. -/
theorem complement_budget {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=17) (aeq : a=padicValNat 2 n) (pos:0<a) :
    let B := (n.primeFactors.filter (fun p : ℕ => ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r≠17 ∧ r∣2^a+1 ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y≠2 ∧ y≠17 ∧ y∣x+1) r p))
    let C := ((n.primeFactors.erase 2).filter (fun r => ¬r∈({17}:Finset ℕ))) \ B
    let J := (2^a+1).factorization 17 + ∑p∈B,(p+1).factorization 17
    let V := ∑p∈C,(p+1).factorization 2
    2^V < 17^J ∧ 17^J < 2^(V+1) ∧ 4*J≤V := by
  classical
  let B := (n.primeFactors.filter (fun p : ℕ => ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r≠17 ∧ r∣2^a+1 ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y≠2 ∧ y≠17 ∧ y∣x+1) r p))
  let P := ((n.primeFactors.erase 2).filter (fun r => ¬r∈({17}:Finset ℕ)))
  let C := P\B
  let e := n.factorization 17
  let J := (2^a+1).factorization 17 + ∑p∈B,(p+1).factorization 17
  let b := ∑p∈B,(p+1).factorization 2
  let V := ∑p∈C,(p+1).factorization 2
  change 2^V < 17^J ∧ 17^J < 2^(V+1) ∧ 4*J≤V
  have sub : B⊆P := by
    intro q hq
    obtain ⟨mq,r,prime,r2,r17,root,path⟩ := mem_filter.mp hq
    have props : q.Prime ∧ q≠2 ∧ q≠17 := by
      induction path with
      | refl => exact ⟨prime,r2,r17⟩
      | tail _ ed _ => exact ⟨ed.1,ed.2.1,ed.2.2.1⟩
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨props.2.1,mq⟩,by simpa using props.2.2⟩
  have m17 : 17∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,
    (dvd_pow_self 17 (by decide : 2≠0)).trans ((rep 17).mpr rfl).2.2,hn.2.ne'⟩
  have simpval (q) (h:q∈n.primeFactors) (q2:q≠2) (q17:q≠17) : n.factorization q=1 := by
    have pr := Nat.prime_of_mem_primeFactors h
    have lo := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors h)
    have hi : ¬2≤n.factorization q := fun v => q17 ((rep q).mp ⟨pr,q2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr v⟩)
    omega
  obtain ⟨prime,bal⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn m17 (by decide) simpval
  rw [Nat.factorization_def n Nat.prime_two,←aeq] at bal
  change (2^a+1)*(1+17^e)*(∏p∈P,(p+1))=2^(a+1)*17^e*(∏p∈P,p) at bal
  have dy : a=∑p∈P,(p+1).factorization 2 := dyadic_balance pos prime bal
  rw [←sum_sdiff sub] at dy
  change a=V+b at dy
  let MB := ∏p∈B,p
  let WB := ∏p∈B,(p+1)
  let MC := ∏p∈C,p
  let WC := ∏p∈C,(p+1)
  have EB := exact_product hn rep aeq pos
  change (2^a+1)*WB=2^b*17^J*MB at EB
  have mbp : 0<MB := prod_pos (fun p h => (prime p (sub h)).1.pos)
  have mcp : 0<MC := prod_pos (fun p h => (prime p (mem_sdiff.mp h).1).1.pos)
  have bW : MB≤WB := prod_le_prod (fun _ _ => Nat.zero_le _) (fun p _ => Nat.le_succ p)
  have cW : MC≤WC := prod_le_prod (fun _ _ => Nat.zero_le _) (fun p _ => Nat.le_succ p)
  have lower : 2^V < 17^J := by
    have h : 2^b*2^V*MB < 2^b*17^J*MB := calc
      _ = 2^a*MB := by rw [dy,pow_add]; ring
      _ < (2^a+1)*MB := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) mbp
      _ ≤ (2^a+1)*WB := Nat.mul_le_mul_left _ bW
      _ = _ := EB
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_right h)
  rw [←prod_sdiff sub,←prod_sdiff sub] at bal
  change (2^a+1)*(1+17^e)*(WC*WB)=2^(a+1)*17^e*(MC*MB) at bal
  have higher : 17^J < 2^(V+1) := by
    have key : (2^b*17^J)*((1+17^e)*WC)*MB=2^(a+1)*(17^e*MC)*MB := calc
      _ = ((2^b*17^J)*MB)*((1+17^e)*WC) := by ring
      _ = ((2^a+1)*WB)*((1+17^e)*WC) := by rw [EB]
      _ = _ := by linear_combination bal
    have key' := Nat.eq_of_mul_eq_mul_right mbp key
    have extra : 17^e*MC < (1+17^e)*WC := calc
      _ < (1+17^e)*MC := Nat.mul_lt_mul_of_pos_right (by omega) mcp
      _ ≤ _ := Nat.mul_le_mul_left _ cW
    have lt1 : 2^b*17^J*(17^e*MC) < 2^(a+1)*(17^e*MC) :=
      (Nat.mul_lt_mul_of_pos_left extra (by positivity)).trans_eq key'
    have lt2 := Nat.lt_of_mul_lt_mul_right lt1
    rw [show a+1=b+(V+1) by omega,pow_add (2:ℕ) b (V+1)] at lt2
    exact Nat.lt_of_mul_lt_mul_left lt2
  have threshold : 2^(4*J) < 2^(V+1) := calc
    _ = (16:ℕ)^J := by rw [pow_mul]; norm_num
    _ ≤ 17^J := Nat.pow_le_pow_left (by decide : 16≤17) J
    _ < _ := higher
  have exactExp := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp threshold
  exact ⟨lower,higher,by omega⟩


end OMA.BinaryForest

/- Immediate odd prime factors of a square plus one contribute one factor of two in their shifts. -/
namespace OMA.SecondaryCount
open Finset
theorem root_weight {b e p : ℕ} (even : Even e) (hp : p.Prime) (h2 : p ≠ 2)
    (root : p ∣ b^e+1) : (p+1).factorization 2 = 1 := by
  obtain ⟨k,hk⟩ := even
  have d : p ∣ (b^k)^(2^1) + 1 := by
    rw [←pow_mul, pow_one, Nat.mul_two, ←hk]
    exact root
  obtain ⟨t,ht⟩ := Nat.pow_pow_add_primeFactors_one_lt hp h2 d
  have upper : ¬ 2≤(p+1).factorization 2 := by
    intro h
    have dd := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr h
    norm_num at ht dd
    omega
  have low : 0 < (p+1).factorization 2 := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero p) (show 2∣p+1 by
    obtain ⟨j,h⟩ := hp.odd_of_ne_two h2
    omega)
  omega

theorem count_roots {b e : ℕ} {C : Finset ℕ} (even : Even e)
    (spec : ∀p∈C,p.Prime ∧ p≠2) :
    (∑ p∈C,(p+1).factorization 2) ≤
    (b^e+1).primeFactors.card + ∑ p∈C.filter (fun p => ¬p∣b^e+1),(p+1).factorization 2 := by
  have split := Finset.sum_filter_add_sum_filter_not C (fun p=>p∣b^e+1)
    (fun p=>(p+1).factorization 2)
  rw [←split]
  apply Nat.add_le_add_right
  have sub : C.filter (fun p=>p∣b^e+1) ⊆ (b^e+1).primeFactors := by
    intro p hp
    obtain ⟨mem,d⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(spec p mem).1,d,by positivity⟩
  rw [Finset.sum_congr rfl (g:=fun _=>1) (by
    intro p hp
    obtain ⟨mem,d⟩ := mem_filter.mp hp
    exact root_weight even (spec p mem).1 (spec p mem).2 d)]
  simpa using Finset.card_le_card sub

end OMA.SecondaryCount
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H4_R1_H1_R1_H2_R1
open Finset
open scoped Classical

/-- The three additional simple primes forced by the large-exponent search and small-exponent exclusions. -/
def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 64 = 0 →
    padicValNat 2 n % 8 = 4 →
    ¬ 5 ∣ n →
    (∀ q ∈ ({3, 7, 11, 13, 31} : Finset ℕ), q ∣ n) →
    43 ∣ n → 61 ∣ n →
    67∣n ∧ 103∣n ∧ 127∣n

/-- Uniform bound on the number of different prime factors in the repeated-prime component shift. -/
def H2 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 64 = 0 →
    padicValNat 2 n % 8 = 4 →
    ¬ 5 ∣ n →
    (∀ q ∈ ({3, 7, 11, 13, 31} : Finset ℕ), q ∣ n) →
    43 ∣ n → 61 ∣ n →
    67∣n → 103∣n → 127∣n → (17^n.factorization 17+1).primeFactors.card ≤ K

/-- Complementary 2-adic contribution beyond the immediate factors of the repeated-prime shift. -/
def H3 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 64 = 0 →
    padicValNat 2 n % 8 = 4 →
    ¬ 5 ∣ n →
    (∀ q ∈ ({3, 7, 11, 13, 31} : Finset ℕ), q ∣ n) →
    43 ∣ n → 61 ∣ n →
    67∣n → 103∣n → 127∣n →
    let B := n.primeFactors.filter (fun q : ℕ => ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r≠17 ∧ r∣2^(padicValNat 2 n)+1 ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y≠2 ∧ y≠17 ∧ y∣x+1) r q)
    let C := ((n.primeFactors.erase 2).filter (fun r => ¬r∈({17}:Finset ℕ))) \ B
    (∑ p∈C.filter (fun p=>¬p∣17^n.factorization 17+1), (p+1).factorization 2) ≤ K

private theorem positive_of_mod {a : ℕ} (h : a%8=4) : 0<a := by omega
private theorem even_of_mod {e : ℕ} (h : e%64=0) : Even e := by rw [even_iff_two_dvd]; omega
private theorem quarter {a b c v k l : ℕ} (h : a≤b) (d : 4*(c+b)≤v) (g : v≤k+l) : c+a≤(k+l)/4 := by omega

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H4_R1_H1_R1.H2 := by
  classical
  intro triple
  rintro ⟨K, roots⟩ ⟨L, rest⟩
  refine ⟨(K+L)/4,?_⟩
  intro n hn rep he res no5 core n43 n61 T sub paths
  obtain ⟨n67,n103,n127⟩ := triple n hn rep he res no5 core n43 n61
  have smallroots := roots n hn rep he res no5 core n43 n61 n67 n103 n127
  have smallrest := rest n hn rep he res no5 core n43 n61 n67 n103 n127
  let a := padicValNat 2 n
  let B := n.primeFactors.filter (fun q : ℕ => ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r≠17 ∧ r∣2^(padicValNat 2 n)+1 ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y≠2 ∧ y≠17 ∧ y∣x+1) r q)
  let C := ((n.primeFactors.erase 2).filter (fun r => ¬r∈({17}:Finset ℕ))) \ B
  have apos : 0<a := positive_of_mod res
  have dual := (OMA.BinaryForest.complement_budget hn rep (a:=a) rfl apos).2.2
  change 4*((2^a+1).factorization 17+∑ p∈B,(p+1).factorization 17) ≤ ∑p∈C,(p+1).factorization 2 at dual
  change (∑ p∈C.filter (fun p=>¬p∣17^n.factorization 17+1), (p+1).factorization 2) ≤ L at smallrest
  have spec (q) (hq : q∈C) : q.Prime ∧ q≠2 := by
    obtain ⟨hm,_⟩ := mem_sdiff.mp hq
    obtain ⟨hp,_⟩ := mem_filter.mp hm
    obtain ⟨ne,mem⟩ := mem_erase.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors mem,ne⟩
  have ev : Even (n.factorization 17) := even_of_mod he
  have cost := (OMA.SecondaryCount.count_roots (b:=17) ev spec).trans (Nat.add_le_add smallroots smallrest)
  have tb : T⊆B := fun q hq => Finset.mem_filter.mpr ⟨sub hq,paths q hq⟩
  have t_le := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p:ℕ=>(p+1).factorization 17) tb
    (fun _ _ _ => Nat.zero_le _)
  change (2^a+1).factorization 17 + ∑ p∈T,(p+1).factorization 17 ≤ _
  exact quarter t_le dual cost
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H4_R1_H1_R1_H2_R1
