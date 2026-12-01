import OMAReductions.R_oeis_a067730_R1
import Mathlib.Data.Nat.ModEq

/-! Local Euler factors at the first seven odd primes distinguish the
four-prime successor case from larger supports. The geometric-series bound
and sigma lower bound used here are those of parent PR 8908 (@Iraeeee).
The finite split over disjoint prime sets and the square-class argument
give necessary conditions for the two remaining families. -/

namespace OMA.R_oeis_a067730_R1_H2_R1
open ArithmeticFunction Finset OMA.OddSigmaHelpers

/-- Bound the abundancy of an odd integer by its actual small prime divisors. -/
def H1 : Prop := ∀ m k : ℕ, Odd m → m.primeFactors.card≤k →
  (sigma 1 m : ℚ)≤ (m:ℚ)*(23/22:ℚ)^k * (fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) (m.primeFactors∩({3,5,7,11,13,17,19} : Finset ℕ))

/-- With four distinct prime factors on the right the even center has no
odd prime divisor below 29, and one of two specific neighbor shapes occurs. -/
def H2 : Prop := ∀ n : ℕ, 470<n → Even n → (n-1).primeFactors.card≤3 → (n+1).primeFactors.card=4 →
  (¬4∣n) → (∀ q : ℕ, q.Prime → 2<q → q≤23 → ¬q∣n) →
  ((∃ t : ℕ, n-1=5*t^2 ∧ 11∣n+1 ∧ 13∣n+1) ∨ (3∣n+1 ∧ 5∣n+1 ∧ (7∣n-1 ∨ 7∣n+1))) →
  sigma 1 (n-1)+sigma 1 (n+1)≠sigma 1 (2*n)

/-- Larger supports satisfy a local abundancy test at every divisor of 2n.
For five and six prime factors this also constrains the two-adic valuation. -/
def H3 : Prop := ∀ n : ℕ, 470<n → Even n → (n-1).primeFactors.card≤3 →
  let k := (n+1).primeFactors.card
  5≤k →
  (k=5 → (¬8∣n) ∧ (3∣n-1 ∨ 3∣n+1) ∧ (5∣n-1 ∨ 5∣n+1)) →
  (k=6 → ¬16∣n) →
  (∀ d : ℕ, d∣2*n → 942*(sigma 1 d:ℚ) ≤ 472*d*((23/22:ℚ)^3*(fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) ((n-1).primeFactors∩({3,5,7,11,13,17,19} : Finset ℕ))+(23/22:ℚ)^k*(fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) ((n+1).primeFactors∩({3,5,7,11,13,17,19} : Finset ℕ)))) →
  sigma 1 (n-1)+sigma 1 (n+1)≠sigma 1 (2*n)

lemma sparse {m k : ℕ} (hm : Odd m) (card : m.primeFactors.card≤k) :
    (sigma 1 m : ℚ) ≤ (m:ℚ) * (23/22:ℚ)^k * (fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) (m.primeFactors ∩ ({3,5,7,11,13,17,19} : Finset ℕ)) := by
  have nz : m≠0 := by rintro rfl;simp at hm
  let c := fun (p : ℕ) => (23/22:ℚ)*(if p∈({3,5,7,11,13,17,19} : Finset ℕ) then (22*p)/(23*((p:ℚ)-1)) else 1)
  have bound := sigma_upper nz c (by
    intro p h
    have pr := Nat.prime_of_mem_primeFactors h
    have p2 : p≠2 := by intro e; exact hm.not_two_dvd_nat (e ▸ Nat.dvd_of_mem_primeFactors h)
    by_cases sm : p∈({3,5,7,11,13,17,19} : Finset ℕ)
    · simp only [mem_insert,mem_singleton] at sm
      rcases sm with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [c]
    · have large : 23≤p := by
        by_contra! no
        interval_cases p <;> contradiction
      have largeq : (23:ℚ)≤p := by exact_mod_cast large
      simp only [c,if_neg sm,mul_one]
      constructor <;> linarith)
  have wnon : 0 ≤ (fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) (m.primeFactors ∩ ({3,5,7,11,13,17,19} : Finset ℕ)) := by
    apply prod_nonneg
    intro p h
    have mmp := Nat.prime_of_mem_primeFactors (mem_inter.mp h).1
    have l : (2:ℚ)≤p := by exact_mod_cast mmp.two_le
    exact div_nonneg (by positivity) (by linarith)
  simp only [c,prod_mul_distrib,prod_const,←prod_filter] at bound
  have eq : m.primeFactors.filter (·∈({3,5,7,11,13,17,19} : Finset ℕ)) = m.primeFactors ∩ ({3,5,7,11,13,17,19} : Finset ℕ) := by ext; simp
  rw [eq] at bound
  change (sigma 1 m:ℚ)≤((23/22:ℚ)^m.primeFactors.card * (fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) (m.primeFactors∩({3,5,7,11,13,17,19} : Finset ℕ)))*(m:ℚ) at bound
  have e := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤23/22) card
  calc
    _ ≤ ((23/22:ℚ)^m.primeFactors.card * (fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) (m.primeFactors∩({3,5,7,11,13,17,19} : Finset ℕ)))*(m:ℚ) := bound
    _ ≤ ((23/22:ℚ)^k * (fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) (m.primeFactors∩({3,5,7,11,13,17,19} : Finset ℕ)))*(m:ℚ) := by gcongr
    _ = _ := by ring

lemma combined (boundSmall : H1) {n k : ℕ} (hn : 470<n) (he : Even n) (hX : (n-1).primeFactors.card≤3)
    (hY : (n+1).primeFactors.card≤k) :
    let A := (n-1).primeFactors∩({3,5,7,11,13,17,19} : Finset ℕ)
    let B := (n+1).primeFactors∩({3,5,7,11,13,17,19} : Finset ℕ)
    (sigma 1 (n-1):ℚ)+sigma 1 (n+1)≤ ((n:ℚ)+1)*((23/22:ℚ)^3*(fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) A+(23/22:ℚ)^k*(fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) B) := by
  dsimp only
  obtain ⟨u,hu⟩ := he
  have X := boundSmall (n-1) 3 (by exact ⟨u-1,by omega⟩) hX
  have Y := boundSmall (n+1) k (by exact ⟨u,by omega⟩) hY
  have weight {m : ℕ} : 0 ≤ (fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) (m.primeFactors ∩ ({3,5,7,11,13,17,19} : Finset ℕ)) := by
    apply prod_nonneg
    intro p h
    have mmp := Nat.prime_of_mem_primeFactors (mem_inter.mp h).1
    have l : (2:ℚ)≤p := by exact_mod_cast mmp.two_le
    exact div_nonneg (by positivity) (by linarith)
  have cmp : ((n-1:ℕ):ℚ) ≤ (n:ℚ)+1 := by exact_mod_cast (show n-1≤n+1 by omega)
  push_cast at Y
  have X' : (sigma 1 (n-1):ℚ)≤((n:ℚ)+1)*(23/22:ℚ)^3*(fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) ((n-1).primeFactors∩({3,5,7,11,13,17,19} : Finset ℕ)) := by
    refine X.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cmp (by positivity)) weight
  linarith only [X',Y]

lemma classify (boundSmall : H1) {n k : ℕ} (hn : 470<n) (he : Even n) (hX : (n-1).primeFactors.card≤3)
    (hY : (n+1).primeFactors.card≤k) (eq : sigma 1 (n-1)+sigma 1 (n+1)=sigma 1 (2*n)) :
    let A := (n-1).primeFactors∩({3,5,7,11,13,17,19} : Finset ℕ)
    let B := (n+1).primeFactors∩({3,5,7,11,13,17,19} : Finset ℕ)
    A∈({3,5,7,11,13,17,19} : Finset ℕ).powerset ∧ B∈({3,5,7,11,13,17,19} : Finset ℕ).powerset ∧ Disjoint A B ∧ A.card≤3 ∧ B.card≤k ∧
    471*7 ≤ 944*((23/22:ℚ)^3*(fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) A+(23/22:ℚ)^k*(fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) B) := by
  dsimp only
  have dis : Disjoint ((n-1).primeFactors ∩ ({3,5,7,11,13,17,19} : Finset ℕ)) ((n+1).primeFactors ∩ ({3,5,7,11,13,17,19} : Finset ℕ)) := by
    rw [disjoint_left]; intro p x y
    have h := (mem_inter.mp x).2
    have dl := Nat.dvd_of_mem_primeFactors (mem_inter.mp x).1
    have dr := Nat.dvd_of_mem_primeFactors (mem_inter.mp y).1
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  refine ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right,dis,
    (card_le_card inter_subset_left).trans hX,(card_le_card inter_subset_left).trans hY,?_⟩
  have up := combined boundSmall hn he hX hY
  let U := (23/22:ℚ)^3*(fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) ((n-1).primeFactors∩({3,5,7,11,13,17,19} : Finset ℕ))+(23/22:ℚ)^k*(fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) ((n+1).primeFactors∩({3,5,7,11,13,17,19} : Finset ℕ))
  change _≤((n:ℚ)+1)*U at up
  have low := sigma_double (by omega : 0<n) he
  have lowQ : 7*(n:ℚ) ≤ 2*((sigma 1 (n-1):ℚ)+sigma 1 (n+1)) := by exact_mod_cast (eq ▸ low : _)
  change 471*7≤944*U
  have np : (471:ℚ)≤n := by exact_mod_cast (show 471≤n by omega)
  by_contra! h
  nlinarith only [lowQ,up,h,np,mul_nonneg (sub_nonneg.mpr np) (sub_nonneg.mpr (show U≤7/2 by linarith))]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem four_table : ∀ A ∈ ({3,5,7,11,13,17,19} : Finset ℕ).powerset, ∀ B ∈ (({3,5,7,11,13,17,19} : Finset ℕ) \ A).powerset, A.card≤3 → B.card≤4 →
    let U := (23/22:ℚ)^3*(fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) A+(23/22:ℚ)^4*(fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) B
    U≤12515/3456 ∧ (471*7≤944*U →
      (3∈A ∧ 5∈A ∧ 7∈A ∧ 11∈B ∧ 13∈B) ∨ (3∈B ∧ 5∈B ∧ (7∈A ∨ 7∈B))) := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem five_table : ∀ A ∈ ({3,5,7,11,13,17,19} : Finset ℕ).powerset, ∀ B ∈ (({3,5,7,11,13,17,19} : Finset ℕ) \ A).powerset, A.card≤3 → B.card≤5 →
    let U := (23/22:ℚ)^3*(fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) A+(23/22:ℚ)^5*(fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) B
    U≤47891/12672 ∧ (471*7≤944*U → (3∈A ∨ 3∈B) ∧ (5∈A ∨ 5∈B)) := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem six_table : ∀ A ∈ ({3,5,7,11,13,17,19} : Finset ℕ).powerset, ∀ B ∈ (({3,5,7,11,13,17,19} : Finset ℕ) \ A).powerset, A.card≤3 → B.card≤6 →
    (23/22:ℚ)^3*(fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) A+(23/22:ℚ)^6*(fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) B ≤ 8750227/2230272 := by decide +kernel

/- The divisor-image argument is the one in Mathlib's
Nat.abundancyIndex_le_of_dvd, written with integer cross products. -/
lemma mono_divisor {N d : ℕ} (pos : N≠0) (dvd : d∣N) : N*sigma 1 d ≤ d*sigma 1 N := by
  obtain ⟨k,rfl⟩ := dvd
  have kn : k≠0 := by rintro rfl;simp at pos
  have sub : d.divisors.image (fun i=>i*k) ⊆ (d*k).divisors := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors hi) (dvd_refl k),pos⟩
  have s := (sum_image (f:=fun i : ℕ=>i) (mul_left_injective₀ kn).injOn).symm.trans_le (sum_le_sum_of_subset sub)
  rw [sigma_one_apply,sigma_one_apply]
  apply le_of_eq_of_le (show d*k*(∑i∈d.divisors,i)=d*((∑i∈d.divisors,i)*k) by ring)
  refine Nat.mul_le_mul_left _ ?_
  rwa [Finset.sum_mul]

lemma access (boundSmall : H1) {n k : ℕ} (hn : 470<n) (he : Even n) (hx : (n-1).primeFactors.card≤3)
    (hy : (n+1).primeFactors.card≤k) (eq : sigma 1 (n-1)+sigma 1 (n+1)=sigma 1 (2*n)) :
    let A := (n-1).primeFactors∩({3,5,7,11,13,17,19} : Finset ℕ)
    let B := (n+1).primeFactors∩({3,5,7,11,13,17,19} : Finset ℕ)
    A∈({3,5,7,11,13,17,19} : Finset ℕ).powerset ∧ B∈(({3,5,7,11,13,17,19} : Finset ℕ)\A).powerset ∧ A.card≤3 ∧ B.card≤k ∧
    471*7≤944*((23/22:ℚ)^3*(fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) A+(23/22:ℚ)^k*(fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) B) := by
  obtain ⟨a,b,dis,x,y,z⟩ := classify boundSmall hn he hx hy eq
  exact ⟨a,mem_powerset.mpr (fun q h => mem_sdiff.mpr ⟨(mem_powerset.mp b) h,fun h' => disjoint_left.mp dis h' h⟩),x,y,z⟩

lemma scale (boundSmall : H1) {n k d : ℕ} {C : ℚ} (hn : 470<n) (he : Even n) (hx : (n-1).primeFactors.card≤3)
    (hy : (n+1).primeFactors.card≤k) (eq : sigma 1 (n-1)+sigma 1 (n+1)=sigma 1 (2*n))
    (cap : (23/22:ℚ)^3*(fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) ((n-1).primeFactors∩({3,5,7,11,13,17,19} : Finset ℕ))+(23/22:ℚ)^k*(fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) ((n+1).primeFactors∩({3,5,7,11,13,17,19} : Finset ℕ))≤C)
    (div : d∣2*n) : 942*(sigma 1 d:ℚ) ≤ 472*d*C := by
  have z := combined boundSmall hn he hx hy
  have hi := z.trans (mul_le_mul_of_nonneg_left cap (by positivity))
  have e : (sigma 1 (n-1):ℚ)+sigma 1 (n+1)=sigma 1 (2*n) := by exact_mod_cast eq
  rw [e] at hi
  have lo : (2*(n:ℚ))*(sigma 1 d:ℚ) ≤ (d:ℚ)*(sigma 1 (2*n):ℚ) := by exact_mod_cast mono_divisor (N:=2*n) (by positivity) div
  have full := lo.trans (mul_le_mul_of_nonneg_left hi (by positivity : 0≤(d:ℚ)))
  have large : (471:ℚ)≤n := by exact_mod_cast (show 471≤n by omega)
  by_contra! fail
  have cpos : 0≤C := by
    by_contra! neg
    have h := mul_neg_of_pos_of_neg (show (0:ℚ)<n+1 by positivity) neg
    linarith only [hi,h,Nat.cast_nonneg (α:=ℚ) (sigma 1 (2*n))]
  have diff : (d:ℚ)*C ≤ 2*(sigma 1 d:ℚ) := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℚ) d) cpos]
  nlinarith only [full,fail,mul_nonneg (sub_nonneg.mpr large) (sub_nonneg.mpr diff)]

lemma four (boundSmall : H1) {n : ℕ} (hn : 470<n) (he : Even n) (hx : (n-1).primeFactors.card≤3)
    (hy : (n+1).primeFactors.card≤4) (eq : sigma 1 (n-1)+sigma 1 (n+1)=sigma 1 (2*n)) :
    ¬4∣n ∧ ((3∣n-1 ∧ 5∣n-1 ∧ 7∣n-1 ∧ 11∣n+1 ∧ 13∣n+1) ∨ (3∣n+1 ∧ 5∣n+1 ∧ (7∣n-1 ∨ 7∣n+1))) := by
  obtain ⟨a,b,x,y,z⟩ := access boundSmall hn he hx hy eq
  obtain ⟨cap,table⟩ := four_table _ a _ b x y
  refine ⟨?_,?_⟩
  · intro d
    have h := scale boundSmall hn he hx hy eq cap (Nat.mul_dvd_mul_left 2 d)
    norm_num [show sigma 1 (2*4)=15 by decide] at h
  · have conv {p m : ℕ} (h : p∈m.primeFactors∩({3,5,7,11,13,17,19} : Finset ℕ)) := Nat.dvd_of_mem_primeFactors (mem_inter.mp h).1
    rcases table z with ⟨u,v,w,r,s⟩ | ⟨u,v,w|w⟩
    · exact Or.inl ⟨conv u,conv v,conv w,conv r,conv s⟩
    · exact Or.inr ⟨conv u,conv v,Or.inl (conv w)⟩
    · exact Or.inr ⟨conv u,conv v,Or.inr (conv w)⟩

lemma four_rough (boundSmall : H1) {n : ℕ} (hn : 470<n) (he : Even n) (hx : (n-1).primeFactors.card≤3)
    (hy : (n+1).primeFactors.card≤4) (eq : sigma 1 (n-1)+sigma 1 (n+1)=sigma 1 (2*n)) :
    ∀q : ℕ, q.Prime → 2<q → q≤23 → ¬q∣n := by
  obtain ⟨a,b,x,y,_⟩ := access boundSmall hn he hx hy eq
  have cap := (four_table _ a _ b x y).1
  intro q qp large small div
  have co : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two qp).mpr (by omega)
  have de : 2*q∣n := co.mul_dvd_of_dvd_of_dvd he.two_dvd div
  have db : (2*2)*q∣2*n := by simpa only [mul_assoc] using Nat.mul_dvd_mul_left 2 de
  have sq : sigma 1 q=q+1 := by
    simpa [sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) qp
  have sv : sigma 1 ((2*2)*q)=7*(q+1) := by
    rw [(isMultiplicative_sigma (k:=1)).map_mul_of_coprime (co.pow_left 2),sq]
    rfl
  have estimate := scale boundSmall hn he hx hy eq cap db
  rw [sv] at estimate
  push_cast at estimate
  have qbound : (q:ℚ)≤23 := by exact_mod_cast small
  linarith

private lemma color4_of_even {n : ℕ} (hn : 470<n) (he : Even n) (h : ¬4∣n) : (n-1)%4=1 := by
  obtain ⟨x,hx⟩ := he
  omega

private lemma color11_of_dvd {n : ℕ} (hn : 470<n) (h : 11∣n+1) : (n-1)%11=9 := by omega
private lemma color13_of_dvd {n : ℕ} (hn : 470<n) (h : 13∣n+1) : (n-1)%13=11 := by omega

set_option maxHeartbeats 1500000 in
private lemma determine {n d t : ℕ} (hn : 470<n) (he : Even n) (no4 : ¬4∣n) (h11 : 11∣n+1) (h13 : 13∣n+1)
    (choices : d∈([1,3,5,7,15,21,35,105]:List ℕ)) (square : n-1=d*t^2) : d=5 := by
  have tab : ∀ u∈([1,3,5,7,15,21,35,105]:List ℕ), ∀ v : Fin 572,
      (u*v.val^2)%4=1 → (u*v.val^2)%11=9 → (u*v.val^2)%13=11 → u=5 := by decide +kernel
  let V : Fin 572 := ⟨t%572,Nat.mod_lt _ (by decide)⟩
  have reduce {k : ℕ} (hd : k∣572) : d*V.val^2 ≡ d*t^2 [MOD k] :=
    (Nat.ModEq.refl d).mul (((Nat.mod_modEq t 572).of_dvd hd).pow 2)
  have color4 : d*t^2%4=1 := by rw [←square]; exact color4_of_even hn he no4
  have color11 : d*t^2%11=9 := by rw [←square]; exact color11_of_dvd hn h11
  have color13 : d*t^2%13=11 := by rw [←square]; exact color13_of_dvd hn h13
  exact tab d choices V (Eq.trans (reduce (by decide : 4∣572)) color4) (Eq.trans (reduce (by decide : 11∣572)) color11) (Eq.trans (reduce (by decide : 13∣572)) color13)

lemma core245 (boundSmall : H1) {n : ℕ} (hn : 470<n) (he : Even n) (hx : (n-1).primeFactors.card≤3)
    (hy : (n+1).primeFactors.card≤4) (eq : sigma 1 (n-1)+sigma 1 (n+1)=sigma 1 (2*n)) :
    (∃t : ℕ, n-1=5*t^2 ∧ 11∣n+1 ∧ 13∣n+1) ∨ (3∣n+1 ∧ 5∣n+1 ∧ (7∣n-1 ∨ 7∣n+1)) := by
  obtain ⟨no4,lh|rh⟩ := four boundSmall hn he hx hy eq
  · obtain ⟨h3,h5,h7,h11,h13⟩ := lh
    have nz : n-1≠0 := by omega
    have support : (n-1).primeFactors={3,5,7} := by
      apply (eq_of_subset_of_card_le (s:={3,5,7}) (t:=(n-1).primeFactors) ?_ ?_).symm
      · intro p pp
        simp only [mem_insert,mem_singleton] at pp
        rcases pp with rfl|rfl|rfl <;> exact Nat.mem_primeFactors.mpr ⟨by decide,by assumption,nz⟩
      · simpa using hx
    have decomp := Nat.prod_primeFactors_pow_factorization nz
    rw [support] at decomp
    simp only [prod_insert (by decide : (3:ℕ)∉({5,7}:Finset ℕ)),prod_insert (by decide : (5:ℕ)∉({7}:Finset ℕ)),prod_singleton] at decomp
    let a := (n-1).factorization 3
    let b := (n-1).factorization 5
    let c := (n-1).factorization 7
    change n-1=3^a*(5^b*7^c) at decomp
    let d:=3^(a%2)*(5^(b%2)*7^(c%2))
    let t:=3^(a/2)*(5^(b/2)*7^(c/2))
    have splitpow (p e : ℕ) : p^e=p^(e%2)*(p^(e/2))^2 := by
      rw [←pow_mul,←pow_add]
      congr 1
      omega
    have square : n-1=d*t^2 := by
      rw [decomp,splitpow 3 a,splitpow 5 b,splitpow 7 c]
      dsimp only [d,t]
      ring
    have choices : d∈([1,3,5,7,15,21,35,105]:List ℕ) := by
      dsimp only [d]
      have hA : a%2=0 ∨ a%2=1 := by omega
      have hB : b%2=0 ∨ b%2=1 := by omega
      have hC : c%2=0 ∨ c%2=1 := by omega
      rcases hA with hA|hA <;> rcases hB with hB|hB <;> rcases hC with hC|hC <;> rw [hA,hB,hC] <;> decide
    have ud := determine hn he no4 h11 h13 choices square
    exact Or.inl ⟨t,by rwa [ud] at square,h11,h13⟩
  · exact Or.inr rh

lemma high (boundSmall : H1) {n : ℕ} (hn : 470<n) (he : Even n) (hx : (n-1).primeFactors.card≤3)
    (eq : sigma 1 (n-1)+sigma 1 (n+1)=sigma 1 (2*n)) :
    let k := (n+1).primeFactors.card
    (k=5 → (¬8∣n) ∧ (3∣n-1 ∨ 3∣n+1) ∧ (5∣n-1 ∨ 5∣n+1)) ∧ (k=6 → ¬16∣n) ∧
    ∀ d : ℕ, d∣2*n → 942*(sigma 1 d:ℚ) ≤ 472*d*((23/22:ℚ)^3*(fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) ((n-1).primeFactors∩({3,5,7,11,13,17,19} : Finset ℕ))+(23/22:ℚ)^k*(fun (S : Finset ℕ) => ∏ p ∈ S, (22*(p:ℚ))/(23*((p:ℚ)-1))) ((n+1).primeFactors∩({3,5,7,11,13,17,19} : Finset ℕ))) := by
  dsimp only
  refine ⟨?_,?_,fun _ div => scale boundSmall hn he hx (le_refl _) eq le_rfl div⟩
  · intro fk
    obtain ⟨a,b,x,y,z⟩ := access boundSmall hn he hx fk.le eq
    obtain ⟨cap,cond⟩ := five_table _ a _ b x y
    obtain ⟨l,r⟩ := cond z
    refine ⟨?_,l.imp (fun h=>Nat.dvd_of_mem_primeFactors (mem_inter.mp h).1) (fun h=>Nat.dvd_of_mem_primeFactors (mem_inter.mp h).1),
      r.imp (fun h=>Nat.dvd_of_mem_primeFactors (mem_inter.mp h).1) (fun h=>Nat.dvd_of_mem_primeFactors (mem_inter.mp h).1)⟩
    intro dvd
    have e := scale boundSmall hn he hx fk.le eq cap (Nat.mul_dvd_mul_left 2 dvd)
    norm_num [show sigma 1 (2*8)=31 by decide] at e
  · intro sk dvd
    obtain ⟨a,b,x,y,_⟩ := access boundSmall hn he hx sk.le eq
    have cap := six_table _ a _ b x y
    have e := scale boundSmall hn he hx sk.le eq cap (Nat.mul_dvd_mul_left 2 dvd)
    norm_num [show sigma 1 (2*16)=63 by decide] at e

theorem main : H1 → H2 → H3 → OMA.R_oeis_a067730_R1.H2 := by
  intro small fourCase highCase n hn he hx hy eq
  by_cases fk : (n+1).primeFactors.card=4
  · exact fourCase n hn he hx fk (four small hn he hx fk.le eq).1
      (four_rough small hn he hx fk.le eq) (core245 small hn he hx fk.le eq) eq
  · obtain ⟨p,q,r⟩ := high small hn he hx eq
    exact highCase n hn he hx (by omega) p q r eq

theorem converse (h : OMA.R_oeis_a067730_R1.H2) : H1 ∧ H2 ∧ H3 := by
  refine ⟨fun _ _ => sparse,?_,?_⟩
  · intro n hn he hx count _ _ _
    exact h n hn he hx count.ge
  · intro n hn he hx
    dsimp only
    intro count _ _ _
    exact h n hn he hx (by omega)

end OMA.R_oeis_a067730_R1_H2_R1
