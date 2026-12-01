import OMAReductions.R_Erdos382_erdos_382_parts_ii_R1_H2_R1_H2_R1
import Mathlib

/-! Gaps 16 through 20 have the explicit witness
[14083836969988510181,14083836969988510201], ending at the prime square 3752843851².
The earlier width-18 and width-19 certificates are included as well. The search and the factorization
certificate were obtained independently. For the remaining widths we use rough centers
in short intervals. H1 is uniform-in-scale simultaneous smoothness of the square
shifts (the Balog--Wooley construction). H2 asks for a small translation discrepancy
on an unbounded sequence of scales, allowing a quarter of the selected mass as error.
An unconditional local density theorem supplies the translated comparison. The
finite assembly uses factor lists, as in @dogaozden's earlier work. @perturbedmuffin
proposed the smooth-center dyadic formulation for R3 in note 463767.
-- uses note #463767
-/
namespace OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R1_H2_R1_H2_R2
open Finset Filter

/-- The factor-list certificate method is also used by @dogaozden in PR #70318. -/
private theorem bounded_factors {q n p : ℕ} (hq : q.Prime) (hd : q ∣ n)
    (l : List ℕ) (prod_eq : n = l.prod) (small : ∀ a ∈ l, 0 < a ∧ a ≤ p) : q ≤ p := by
  obtain ⟨a,ha,hdvd⟩ := hq.prime.dvd_prod_iff.mp (prod_eq ▸ hd)
  exact (Nat.le_of_dvd (small a ha).1 hdvd).trans (small a ha).2

private theorem from_square {u v p : ℕ} (hu : 0 < u) (hv : 2 ≤ v) (hp : p.Prime)
    (base : p^2 ∈ Finset.Icc u v)
    (bounded : ∀ n ∈ Finset.Icc u v, ∀ q : ℕ, q.Prime → q ∣ n → q ≤ p) :
    Erdos382.LargestPrimeRepeated u v := by
  let P := ∏ n ∈ Finset.Icc u v, n
  have hP : 0 < P := Finset.prod_pos fun n hn => hu.trans_le (Finset.mem_Icc.mp hn).1
  have hsq : p^2 ∣ P := Finset.dvd_prod_of_mem _ base
  have hdiv : p ∣ P := (dvd_pow_self p two_ne_zero).trans hsq
  have hlarge : 1 < P := hp.one_lt.trans_le (Nat.le_of_dvd hP hdiv)
  have heq : P.maxPrimeFac = p := by
    apply Nat.maxPrimeFac_eq_of_dvd_of_le P p hP hp hdiv
    have hq := Nat.prime_maxPrimeFac_of_one_lt _ hlarge
    obtain ⟨n, hn, hd⟩ := (hq.prime.dvd_finsetProd_iff (fun z : ℕ => z)).mp Nat.maxPrimeFac_dvd
    exact bounded n hn _ hq hd
  refine ⟨hu,(Finset.mem_Icc.mp base).1.trans (Finset.mem_Icc.mp base).2,hv,?_⟩
  change P.maxPrimeFac^2 ∣ P
  rwa [heq]


private lemma bit_even {p g e x z : ℕ} (h : (g : ZMod p)^e = x)
    (step : (x:ZMod p)*x = z) : (g:ZMod p)^(e+e) = z := by
  rw [pow_add,h,step]

private lemma bit_odd {p g e x z : ℕ} (h : (g : ZMod p)^e = x)
    (step : (x:ZMod p)*x*g = z) : (g:ZMod p)^(e+e+1) = z := by
  rw [pow_succ,pow_add,h,step]

private lemma pow200881at1 : (11 : ZMod 200881)^1 = 11 := by simp
private lemma pow200881at2 : (11 : ZMod 200881)^2 = 121 :=
  bit_even (p:=200881) (g:=11) (e:=1) (x:=11) (z:=121) pow200881at1 (by decide +kernel)
private lemma pow200881at3 : (11 : ZMod 200881)^3 = 1331 :=
  bit_odd (p:=200881) (g:=11) (e:=1) (x:=11) (z:=1331) pow200881at1 (by decide +kernel)
private lemma pow200881at4 : (11 : ZMod 200881)^4 = 14641 :=
  bit_even (p:=200881) (g:=11) (e:=2) (x:=121) (z:=14641) pow200881at2 (by decide +kernel)
private lemma pow200881at6 : (11 : ZMod 200881)^6 = 164513 :=
  bit_even (p:=200881) (g:=11) (e:=3) (x:=1331) (z:=164513) pow200881at3 (by decide +kernel)
private lemma pow200881at8 : (11 : ZMod 200881)^8 = 18854 :=
  bit_even (p:=200881) (g:=11) (e:=4) (x:=14641) (z:=18854) pow200881at4 (by decide +kernel)
private lemma pow200881at9 : (11 : ZMod 200881)^9 = 6513 :=
  bit_odd (p:=200881) (g:=11) (e:=4) (x:=14641) (z:=6513) pow200881at4 (by decide +kernel)
private lemma pow200881at12 : (11 : ZMod 200881)^12 = 30920 :=
  bit_even (p:=200881) (g:=11) (e:=6) (x:=164513) (z:=30920) pow200881at6 (by decide +kernel)
private lemma pow200881at16 : (11 : ZMod 200881)^16 = 114827 :=
  bit_even (p:=200881) (g:=11) (e:=8) (x:=18854) (z:=114827) pow200881at8 (by decide +kernel)
private lemma pow200881at19 : (11 : ZMod 200881)^19 = 165177 :=
  bit_odd (p:=200881) (g:=11) (e:=9) (x:=6513) (z:=165177) pow200881at9 (by decide +kernel)
private lemma pow200881at24 : (11 : ZMod 200881)^24 = 53721 :=
  bit_even (p:=200881) (g:=11) (e:=12) (x:=30920) (z:=53721) pow200881at12 (by decide +kernel)
private lemma pow200881at25 : (11 : ZMod 200881)^25 = 189169 :=
  bit_odd (p:=200881) (g:=11) (e:=12) (x:=30920) (z:=189169) pow200881at12 (by decide +kernel)
private lemma pow200881at32 : (11 : ZMod 200881)^32 = 13732 :=
  bit_even (p:=200881) (g:=11) (e:=16) (x:=114827) (z:=13732) pow200881at16 (by decide +kernel)
private lemma pow200881at39 : (11 : ZMod 200881)^39 = 33571 :=
  bit_odd (p:=200881) (g:=11) (e:=19) (x:=165177) (z:=33571) pow200881at19 (by decide +kernel)
private lemma pow200881at49 : (11 : ZMod 200881)^49 = 179821 :=
  bit_odd (p:=200881) (g:=11) (e:=24) (x:=53721) (z:=179821) pow200881at24 (by decide +kernel)
private lemma pow200881at50 : (11 : ZMod 200881)^50 = 170102 :=
  bit_even (p:=200881) (g:=11) (e:=25) (x:=189169) (z:=170102) pow200881at25 (by decide +kernel)
private lemma pow200881at65 : (11 : ZMod 200881)^65 = 149739 :=
  bit_odd (p:=200881) (g:=11) (e:=32) (x:=13732) (z:=149739) pow200881at32 (by decide +kernel)
private lemma pow200881at78 : (11 : ZMod 200881)^78 = 69631 :=
  bit_even (p:=200881) (g:=11) (e:=39) (x:=33571) (z:=69631) pow200881at39 (by decide +kernel)
private lemma pow200881at98 : (11 : ZMod 200881)^98 = 179233 :=
  bit_even (p:=200881) (g:=11) (e:=49) (x:=179821) (z:=179233) pow200881at49 (by decide +kernel)
private lemma pow200881at101 : (11 : ZMod 200881)^101 = 113376 :=
  bit_odd (p:=200881) (g:=11) (e:=50) (x:=170102) (z:=113376) pow200881at50 (by decide +kernel)
private lemma pow200881at130 : (11 : ZMod 200881)^130 = 33544 :=
  bit_even (p:=200881) (g:=11) (e:=65) (x:=149739) (z:=33544) pow200881at65 (by decide +kernel)
private lemma pow200881at156 : (11 : ZMod 200881)^156 = 12345 :=
  bit_even (p:=200881) (g:=11) (e:=78) (x:=69631) (z:=12345) pow200881at78 (by decide +kernel)
private lemma pow200881at196 : (11 : ZMod 200881)^196 = 181412 :=
  bit_even (p:=200881) (g:=11) (e:=98) (x:=179233) (z:=181412) pow200881at98 (by decide +kernel)
private lemma pow200881at202 : (11 : ZMod 200881)^202 = 143948 :=
  bit_even (p:=200881) (g:=11) (e:=101) (x:=113376) (z:=143948) pow200881at101 (by decide +kernel)
private lemma pow200881at261 : (11 : ZMod 200881)^261 = 117362 :=
  bit_odd (p:=200881) (g:=11) (e:=130) (x:=33544) (z:=117362) pow200881at130 (by decide +kernel)
private lemma pow200881at313 : (11 : ZMod 200881)^313 = 37330 :=
  bit_odd (p:=200881) (g:=11) (e:=156) (x:=12345) (z:=37330) pow200881at156 (by decide +kernel)
private lemma pow200881at392 : (11 : ZMod 200881)^392 = 180395 :=
  bit_even (p:=200881) (g:=11) (e:=196) (x:=181412) (z:=180395) pow200881at196 (by decide +kernel)
private lemma pow200881at405 : (11 : ZMod 200881)^405 = 60046 :=
  bit_odd (p:=200881) (g:=11) (e:=202) (x:=143948) (z:=60046) pow200881at202 (by decide +kernel)
private lemma pow200881at523 : (11 : ZMod 200881)^523 = 145806 :=
  bit_odd (p:=200881) (g:=11) (e:=261) (x:=117362) (z:=145806) pow200881at261 (by decide +kernel)
private lemma pow200881at627 : (11 : ZMod 200881)^627 = 191433 :=
  bit_odd (p:=200881) (g:=11) (e:=313) (x:=37330) (z:=191433) pow200881at313 (by decide +kernel)
private lemma pow200881at784 : (11 : ZMod 200881)^784 = 35787 :=
  bit_even (p:=200881) (g:=11) (e:=392) (x:=180395) (z:=35787) pow200881at392 (by decide +kernel)
private lemma pow200881at810 : (11 : ZMod 200881)^810 = 109928 :=
  bit_even (p:=200881) (g:=11) (e:=405) (x:=60046) (z:=109928) pow200881at405 (by decide +kernel)
private lemma pow200881at1046 : (11 : ZMod 200881)^1046 = 153406 :=
  bit_even (p:=200881) (g:=11) (e:=523) (x:=145806) (z:=153406) pow200881at523 (by decide +kernel)
private lemma pow200881at1255 : (11 : ZMod 200881)^1255 = 5416 :=
  bit_odd (p:=200881) (g:=11) (e:=627) (x:=191433) (z:=5416) pow200881at627 (by decide +kernel)
private lemma pow200881at1569 : (11 : ZMod 200881)^1569 = 18529 :=
  bit_odd (p:=200881) (g:=11) (e:=784) (x:=35787) (z:=18529) pow200881at784 (by decide +kernel)
private lemma pow200881at1620 : (11 : ZMod 200881)^1620 = 168629 :=
  bit_even (p:=200881) (g:=11) (e:=810) (x:=109928) (z:=168629) pow200881at810 (by decide +kernel)
private lemma pow200881at2092 : (11 : ZMod 200881)^2092 = 191686 :=
  bit_even (p:=200881) (g:=11) (e:=1046) (x:=153406) (z:=191686) pow200881at1046 (by decide +kernel)
private lemma pow200881at2511 : (11 : ZMod 200881)^2511 = 48730 :=
  bit_odd (p:=200881) (g:=11) (e:=1255) (x:=5416) (z:=48730) pow200881at1255 (by decide +kernel)
private lemma pow200881at3138 : (11 : ZMod 200881)^3138 = 18212 :=
  bit_even (p:=200881) (g:=11) (e:=1569) (x:=18529) (z:=18212) pow200881at1569 (by decide +kernel)
private lemma pow200881at3240 : (11 : ZMod 200881)^3240 = 29686 :=
  bit_even (p:=200881) (g:=11) (e:=1620) (x:=168629) (z:=29686) pow200881at1620 (by decide +kernel)
private lemma pow200881at4185 : (11 : ZMod 200881)^4185 = 150126 :=
  bit_odd (p:=200881) (g:=11) (e:=2092) (x:=191686) (z:=150126) pow200881at2092 (by decide +kernel)
private lemma pow200881at5022 : (11 : ZMod 200881)^5022 = 199480 :=
  bit_even (p:=200881) (g:=11) (e:=2511) (x:=48730) (z:=199480) pow200881at2511 (by decide +kernel)
private lemma pow200881at6277 : (11 : ZMod 200881)^6277 = 45662 :=
  bit_odd (p:=200881) (g:=11) (e:=3138) (x:=18212) (z:=45662) pow200881at3138 (by decide +kernel)
private lemma pow200881at6480 : (11 : ZMod 200881)^6480 = 194530 :=
  bit_even (p:=200881) (g:=11) (e:=3240) (x:=29686) (z:=194530) pow200881at3240 (by decide +kernel)
private lemma pow200881at8370 : (11 : ZMod 200881)^8370 = 172962 :=
  bit_even (p:=200881) (g:=11) (e:=4185) (x:=150126) (z:=172962) pow200881at4185 (by decide +kernel)
private lemma pow200881at10044 : (11 : ZMod 200881)^10044 = 154872 :=
  bit_even (p:=200881) (g:=11) (e:=5022) (x:=199480) (z:=154872) pow200881at5022 (by decide +kernel)
private lemma pow200881at12555 : (11 : ZMod 200881)^12555 = 14271 :=
  bit_odd (p:=200881) (g:=11) (e:=6277) (x:=45662) (z:=14271) pow200881at6277 (by decide +kernel)
private lemma pow200881at16740 : (11 : ZMod 200881)^16740 = 52281 :=
  bit_even (p:=200881) (g:=11) (e:=8370) (x:=172962) (z:=52281) pow200881at8370 (by decide +kernel)
private lemma pow200881at20088 : (11 : ZMod 200881)^20088 = 144984 :=
  bit_even (p:=200881) (g:=11) (e:=10044) (x:=154872) (z:=144984) pow200881at10044 (by decide +kernel)
private lemma pow200881at25110 : (11 : ZMod 200881)^25110 = 168988 :=
  bit_even (p:=200881) (g:=11) (e:=12555) (x:=14271) (z:=168988) pow200881at12555 (by decide +kernel)
private lemma pow200881at33480 : (11 : ZMod 200881)^33480 = 116075 :=
  bit_even (p:=200881) (g:=11) (e:=16740) (x:=52281) (z:=116075) pow200881at16740 (by decide +kernel)
private lemma pow200881at40176 : (11 : ZMod 200881)^40176 = 172416 :=
  bit_even (p:=200881) (g:=11) (e:=20088) (x:=144984) (z:=172416) pow200881at20088 (by decide +kernel)
private lemma pow200881at50220 : (11 : ZMod 200881)^50220 = 102946 :=
  bit_even (p:=200881) (g:=11) (e:=25110) (x:=168988) (z:=102946) pow200881at25110 (by decide +kernel)
private lemma pow200881at66960 : (11 : ZMod 200881)^66960 = 116074 :=
  bit_even (p:=200881) (g:=11) (e:=33480) (x:=116075) (z:=116074) pow200881at33480 (by decide +kernel)
private lemma pow200881at100440 : (11 : ZMod 200881)^100440 = 200880 :=
  bit_even (p:=200881) (g:=11) (e:=50220) (x:=102946) (z:=200880) pow200881at50220 (by decide +kernel)
private lemma pow200881at200880 : (11 : ZMod 200881)^200880 = 1 :=
  bit_even (p:=200881) (g:=11) (e:=100440) (x:=200880) (z:=1) pow200881at100440 (by decide +kernel)

private theorem prime200881 : Nat.Prime 200881 := by
  refine lucas_primality 200881 ((11:ℕ):ZMod 200881) pow200881at200880 (fun q hq hd => ?_)
  have e : 200881-1 = ([2^4, 3^4, 5^1, 31^1] : List ℕ).prod := by decide +kernel
  rw [e] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11:ZMod 200881)^100440 ≠ 1
    rw [pow200881at100440]
    decide +kernel
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11:ZMod 200881)^66960 ≠ 1
    rw [pow200881at66960]
    decide +kernel
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11:ZMod 200881)^40176 ≠ 1
    rw [pow200881at40176]
    decide +kernel
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 31)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11:ZMod 200881)^6480 ≠ 1
    rw [pow200881at6480]
    decide +kernel

private lemma pow2085144781at1 : (10 : ZMod 2085144781)^1 = 10 := by simp
private lemma pow2085144781at2 : (10 : ZMod 2085144781)^2 = 100 :=
  bit_even (p:=2085144781) (g:=10) (e:=1) (x:=10) (z:=100) pow2085144781at1 (by decide +kernel)
private lemma pow2085144781at3 : (10 : ZMod 2085144781)^3 = 1000 :=
  bit_odd (p:=2085144781) (g:=10) (e:=1) (x:=10) (z:=1000) pow2085144781at1 (by decide +kernel)
private lemma pow2085144781at5 : (10 : ZMod 2085144781)^5 = 100000 :=
  bit_odd (p:=2085144781) (g:=10) (e:=2) (x:=100) (z:=100000) pow2085144781at2 (by decide +kernel)
private lemma pow2085144781at6 : (10 : ZMod 2085144781)^6 = 1000000 :=
  bit_even (p:=2085144781) (g:=10) (e:=3) (x:=1000) (z:=1000000) pow2085144781at3 (by decide +kernel)
private lemma pow2085144781at7 : (10 : ZMod 2085144781)^7 = 10000000 :=
  bit_odd (p:=2085144781) (g:=10) (e:=3) (x:=1000) (z:=10000000) pow2085144781at3 (by decide +kernel)
private lemma pow2085144781at10 : (10 : ZMod 2085144781)^10 = 1659420876 :=
  bit_even (p:=2085144781) (g:=10) (e:=5) (x:=100000) (z:=1659420876) pow2085144781at5 (by decide +kernel)
private lemma pow2085144781at11 : (10 : ZMod 2085144781)^11 = 1998195293 :=
  bit_odd (p:=2085144781) (g:=10) (e:=5) (x:=100000) (z:=1998195293) pow2085144781at5 (by decide +kernel)
private lemma pow2085144781at12 : (10 : ZMod 2085144781)^12 = 1215649901 :=
  bit_even (p:=2085144781) (g:=10) (e:=6) (x:=1000000) (z:=1215649901) pow2085144781at6 (by decide +kernel)
private lemma pow2085144781at15 : (10 : ZMod 2085144781)^15 = 10493677 :=
  bit_odd (p:=2085144781) (g:=10) (e:=7) (x:=10000000) (z:=10493677) pow2085144781at7 (by decide +kernel)
private lemma pow2085144781at20 : (10 : ZMod 2085144781)^20 = 539875157 :=
  bit_even (p:=2085144781) (g:=10) (e:=10) (x:=1659420876) (z:=539875157) pow2085144781at10 (by decide +kernel)
private lemma pow2085144781at22 : (10 : ZMod 2085144781)^22 = 1858896175 :=
  bit_even (p:=2085144781) (g:=10) (e:=11) (x:=1998195293) (z:=1858896175) pow2085144781at11 (by decide +kernel)
private lemma pow2085144781at24 : (10 : ZMod 2085144781)^24 = 311731991 :=
  bit_even (p:=2085144781) (g:=10) (e:=12) (x:=1215649901) (z:=311731991) pow2085144781at12 (by decide +kernel)
private lemma pow2085144781at31 : (10 : ZMod 2085144781)^31 = 1355522847 :=
  bit_odd (p:=2085144781) (g:=10) (e:=15) (x:=10493677) (z:=1355522847) pow2085144781at15 (by decide +kernel)
private lemma pow2085144781at40 : (10 : ZMod 2085144781)^40 = 739372680 :=
  bit_even (p:=2085144781) (g:=10) (e:=20) (x:=539875157) (z:=739372680) pow2085144781at20 (by decide +kernel)
private lemma pow2085144781at41 : (10 : ZMod 2085144781)^41 = 1138292457 :=
  bit_odd (p:=2085144781) (g:=10) (e:=20) (x:=539875157) (z:=1138292457) pow2085144781at20 (by decide +kernel)
private lemma pow2085144781at45 : (10 : ZMod 2085144781)^45 = 119210521 :=
  bit_odd (p:=2085144781) (g:=10) (e:=22) (x:=1858896175) (z:=119210521) pow2085144781at22 (by decide +kernel)
private lemma pow2085144781at49 : (10 : ZMod 2085144781)^49 = 1487540049 :=
  bit_odd (p:=2085144781) (g:=10) (e:=24) (x:=311731991) (z:=1487540049) pow2085144781at24 (by decide +kernel)
private lemma pow2085144781at62 : (10 : ZMod 2085144781)^62 = 936439483 :=
  bit_even (p:=2085144781) (g:=10) (e:=31) (x:=1355522847) (z:=936439483) pow2085144781at31 (by decide +kernel)
private lemma pow2085144781at81 : (10 : ZMod 2085144781)^81 = 218272047 :=
  bit_odd (p:=2085144781) (g:=10) (e:=40) (x:=739372680) (z:=218272047) pow2085144781at40 (by decide +kernel)
private lemma pow2085144781at82 : (10 : ZMod 2085144781)^82 = 97575689 :=
  bit_even (p:=2085144781) (g:=10) (e:=41) (x:=1138292457) (z:=97575689) pow2085144781at41 (by decide +kernel)
private lemma pow2085144781at91 : (10 : ZMod 2085144781)^91 = 310155598 :=
  bit_odd (p:=2085144781) (g:=10) (e:=45) (x:=119210521) (z:=310155598) pow2085144781at45 (by decide +kernel)
private lemma pow2085144781at99 : (10 : ZMod 2085144781)^99 = 774948165 :=
  bit_odd (p:=2085144781) (g:=10) (e:=49) (x:=1487540049) (z:=774948165) pow2085144781at49 (by decide +kernel)
private lemma pow2085144781at124 : (10 : ZMod 2085144781)^124 = 1634505546 :=
  bit_even (p:=2085144781) (g:=10) (e:=62) (x:=936439483) (z:=1634505546) pow2085144781at62 (by decide +kernel)
private lemma pow2085144781at162 : (10 : ZMod 2085144781)^162 = 1585228427 :=
  bit_even (p:=2085144781) (g:=10) (e:=81) (x:=218272047) (z:=1585228427) pow2085144781at81 (by decide +kernel)
private lemma pow2085144781at165 : (10 : ZMod 2085144781)^165 = 518393440 :=
  bit_odd (p:=2085144781) (g:=10) (e:=82) (x:=97575689) (z:=518393440) pow2085144781at82 (by decide +kernel)
private lemma pow2085144781at183 : (10 : ZMod 2085144781)^183 = 660338019 :=
  bit_odd (p:=2085144781) (g:=10) (e:=91) (x:=310155598) (z:=660338019) pow2085144781at91 (by decide +kernel)
private lemma pow2085144781at198 : (10 : ZMod 2085144781)^198 = 1979683634 :=
  bit_even (p:=2085144781) (g:=10) (e:=99) (x:=774948165) (z:=1979683634) pow2085144781at99 (by decide +kernel)
private lemma pow2085144781at248 : (10 : ZMod 2085144781)^248 = 218879641 :=
  bit_even (p:=2085144781) (g:=10) (e:=124) (x:=1634505546) (z:=218879641) pow2085144781at124 (by decide +kernel)
private lemma pow2085144781at324 : (10 : ZMod 2085144781)^324 = 862383257 :=
  bit_even (p:=2085144781) (g:=10) (e:=162) (x:=1585228427) (z:=862383257) pow2085144781at162 (by decide +kernel)
private lemma pow2085144781at331 : (10 : ZMod 2085144781)^331 = 1123514617 :=
  bit_odd (p:=2085144781) (g:=10) (e:=165) (x:=518393440) (z:=1123514617) pow2085144781at165 (by decide +kernel)
private lemma pow2085144781at367 : (10 : ZMod 2085144781)^367 = 1445082565 :=
  bit_odd (p:=2085144781) (g:=10) (e:=183) (x:=660338019) (z:=1445082565) pow2085144781at183 (by decide +kernel)
private lemma pow2085144781at397 : (10 : ZMod 2085144781)^397 = 1092591772 :=
  bit_odd (p:=2085144781) (g:=10) (e:=198) (x:=1979683634) (z:=1092591772) pow2085144781at198 (by decide +kernel)
private lemma pow2085144781at497 : (10 : ZMod 2085144781)^497 = 1217944979 :=
  bit_odd (p:=2085144781) (g:=10) (e:=248) (x:=218879641) (z:=1217944979) pow2085144781at248 (by decide +kernel)
private lemma pow2085144781at648 : (10 : ZMod 2085144781)^648 = 302078667 :=
  bit_even (p:=2085144781) (g:=10) (e:=324) (x:=862383257) (z:=302078667) pow2085144781at324 (by decide +kernel)
private lemma pow2085144781at662 : (10 : ZMod 2085144781)^662 = 1839481371 :=
  bit_even (p:=2085144781) (g:=10) (e:=331) (x:=1123514617) (z:=1839481371) pow2085144781at331 (by decide +kernel)
private lemma pow2085144781at735 : (10 : ZMod 2085144781)^735 = 419567230 :=
  bit_odd (p:=2085144781) (g:=10) (e:=367) (x:=1445082565) (z:=419567230) pow2085144781at367 (by decide +kernel)
private lemma pow2085144781at795 : (10 : ZMod 2085144781)^795 = 970310781 :=
  bit_odd (p:=2085144781) (g:=10) (e:=397) (x:=1092591772) (z:=970310781) pow2085144781at397 (by decide +kernel)
private lemma pow2085144781at994 : (10 : ZMod 2085144781)^994 = 719898221 :=
  bit_even (p:=2085144781) (g:=10) (e:=497) (x:=1217944979) (z:=719898221) pow2085144781at497 (by decide +kernel)
private lemma pow2085144781at1297 : (10 : ZMod 2085144781)^1297 = 1711265024 :=
  bit_odd (p:=2085144781) (g:=10) (e:=648) (x:=302078667) (z:=1711265024) pow2085144781at648 (by decide +kernel)
private lemma pow2085144781at1325 : (10 : ZMod 2085144781)^1325 = 558494886 :=
  bit_odd (p:=2085144781) (g:=10) (e:=662) (x:=1839481371) (z:=558494886) pow2085144781at662 (by decide +kernel)
private lemma pow2085144781at1471 : (10 : ZMod 2085144781)^1471 = 701336414 :=
  bit_odd (p:=2085144781) (g:=10) (e:=735) (x:=419567230) (z:=701336414) pow2085144781at735 (by decide +kernel)
private lemma pow2085144781at1590 : (10 : ZMod 2085144781)^1590 = 1272411578 :=
  bit_even (p:=2085144781) (g:=10) (e:=795) (x:=970310781) (z:=1272411578) pow2085144781at795 (by decide +kernel)
private lemma pow2085144781at1988 : (10 : ZMod 2085144781)^1988 = 516269415 :=
  bit_even (p:=2085144781) (g:=10) (e:=994) (x:=719898221) (z:=516269415) pow2085144781at994 (by decide +kernel)
private lemma pow2085144781at2595 : (10 : ZMod 2085144781)^2595 = 93294802 :=
  bit_odd (p:=2085144781) (g:=10) (e:=1297) (x:=1711265024) (z:=93294802) pow2085144781at1297 (by decide +kernel)
private lemma pow2085144781at2651 : (10 : ZMod 2085144781)^2651 = 1331266136 :=
  bit_odd (p:=2085144781) (g:=10) (e:=1325) (x:=558494886) (z:=1331266136) pow2085144781at1325 (by decide +kernel)
private lemma pow2085144781at2942 : (10 : ZMod 2085144781)^2942 = 44370757 :=
  bit_even (p:=2085144781) (g:=10) (e:=1471) (x:=701336414) (z:=44370757) pow2085144781at1471 (by decide +kernel)
private lemma pow2085144781at3181 : (10 : ZMod 2085144781)^3181 = 1360318145 :=
  bit_odd (p:=2085144781) (g:=10) (e:=1590) (x:=1272411578) (z:=1360318145) pow2085144781at1590 (by decide +kernel)
private lemma pow2085144781at3977 : (10 : ZMod 2085144781)^3977 = 1519913322 :=
  bit_odd (p:=2085144781) (g:=10) (e:=1988) (x:=516269415) (z:=1519913322) pow2085144781at1988 (by decide +kernel)
private lemma pow2085144781at5190 : (10 : ZMod 2085144781)^5190 = 307840392 :=
  bit_even (p:=2085144781) (g:=10) (e:=2595) (x:=93294802) (z:=307840392) pow2085144781at2595 (by decide +kernel)
private lemma pow2085144781at5302 : (10 : ZMod 2085144781)^5302 = 959615832 :=
  bit_even (p:=2085144781) (g:=10) (e:=2651) (x:=1331266136) (z:=959615832) pow2085144781at2651 (by decide +kernel)
private lemma pow2085144781at5885 : (10 : ZMod 2085144781)^5885 = 1921032173 :=
  bit_odd (p:=2085144781) (g:=10) (e:=2942) (x:=44370757) (z:=1921032173) pow2085144781at2942 (by decide +kernel)
private lemma pow2085144781at6363 : (10 : ZMod 2085144781)^6363 = 280161991 :=
  bit_odd (p:=2085144781) (g:=10) (e:=3181) (x:=1360318145) (z:=280161991) pow2085144781at3181 (by decide +kernel)
private lemma pow2085144781at7954 : (10 : ZMod 2085144781)^7954 = 1608644017 :=
  bit_even (p:=2085144781) (g:=10) (e:=3977) (x:=1519913322) (z:=1608644017) pow2085144781at3977 (by decide +kernel)
private lemma pow2085144781at10380 : (10 : ZMod 2085144781)^10380 = 1066640482 :=
  bit_even (p:=2085144781) (g:=10) (e:=5190) (x:=307840392) (z:=1066640482) pow2085144781at5190 (by decide +kernel)
private lemma pow2085144781at10605 : (10 : ZMod 2085144781)^10605 = 1356855275 :=
  bit_odd (p:=2085144781) (g:=10) (e:=5302) (x:=959615832) (z:=1356855275) pow2085144781at5302 (by decide +kernel)
private lemma pow2085144781at11770 : (10 : ZMod 2085144781)^11770 = 388613560 :=
  bit_even (p:=2085144781) (g:=10) (e:=5885) (x:=1921032173) (z:=388613560) pow2085144781at5885 (by decide +kernel)
private lemma pow2085144781at12726 : (10 : ZMod 2085144781)^12726 = 1110237756 :=
  bit_even (p:=2085144781) (g:=10) (e:=6363) (x:=280161991) (z:=1110237756) pow2085144781at6363 (by decide +kernel)
private lemma pow2085144781at15908 : (10 : ZMod 2085144781)^15908 = 1116052727 :=
  bit_even (p:=2085144781) (g:=10) (e:=7954) (x:=1608644017) (z:=1116052727) pow2085144781at7954 (by decide +kernel)
private lemma pow2085144781at21211 : (10 : ZMod 2085144781)^21211 = 335370363 :=
  bit_odd (p:=2085144781) (g:=10) (e:=10605) (x:=1356855275) (z:=335370363) pow2085144781at10605 (by decide +kernel)
private lemma pow2085144781at23540 : (10 : ZMod 2085144781)^23540 = 1542076816 :=
  bit_even (p:=2085144781) (g:=10) (e:=11770) (x:=388613560) (z:=1542076816) pow2085144781at11770 (by decide +kernel)
private lemma pow2085144781at25453 : (10 : ZMod 2085144781)^25453 = 135483217 :=
  bit_odd (p:=2085144781) (g:=10) (e:=12726) (x:=1110237756) (z:=135483217) pow2085144781at12726 (by decide +kernel)
private lemma pow2085144781at31816 : (10 : ZMod 2085144781)^31816 = 2029154397 :=
  bit_even (p:=2085144781) (g:=10) (e:=15908) (x:=1116052727) (z:=2029154397) pow2085144781at15908 (by decide +kernel)
private lemma pow2085144781at42422 : (10 : ZMod 2085144781)^42422 = 1647086556 :=
  bit_even (p:=2085144781) (g:=10) (e:=21211) (x:=335370363) (z:=1647086556) pow2085144781at21211 (by decide +kernel)
private lemma pow2085144781at47081 : (10 : ZMod 2085144781)^47081 = 1730025674 :=
  bit_odd (p:=2085144781) (g:=10) (e:=23540) (x:=1542076816) (z:=1730025674) pow2085144781at23540 (by decide +kernel)
private lemma pow2085144781at50906 : (10 : ZMod 2085144781)^50906 = 1599654047 :=
  bit_even (p:=2085144781) (g:=10) (e:=25453) (x:=135483217) (z:=1599654047) pow2085144781at25453 (by decide +kernel)
private lemma pow2085144781at63633 : (10 : ZMod 2085144781)^63633 = 856332762 :=
  bit_odd (p:=2085144781) (g:=10) (e:=31816) (x:=2029154397) (z:=856332762) pow2085144781at31816 (by decide +kernel)
private lemma pow2085144781at84844 : (10 : ZMod 2085144781)^84844 = 1714949521 :=
  bit_even (p:=2085144781) (g:=10) (e:=42422) (x:=1647086556) (z:=1714949521) pow2085144781at42422 (by decide +kernel)
private lemma pow2085144781at94162 : (10 : ZMod 2085144781)^94162 = 865004858 :=
  bit_even (p:=2085144781) (g:=10) (e:=47081) (x:=1730025674) (z:=865004858) pow2085144781at47081 (by decide +kernel)
private lemma pow2085144781at101813 : (10 : ZMod 2085144781)^101813 = 160602629 :=
  bit_odd (p:=2085144781) (g:=10) (e:=50906) (x:=1599654047) (z:=160602629) pow2085144781at50906 (by decide +kernel)
private lemma pow2085144781at127267 : (10 : ZMod 2085144781)^127267 = 498613812 :=
  bit_odd (p:=2085144781) (g:=10) (e:=63633) (x:=856332762) (z:=498613812) pow2085144781at63633 (by decide +kernel)
private lemma pow2085144781at169689 : (10 : ZMod 2085144781)^169689 = 1525569663 :=
  bit_odd (p:=2085144781) (g:=10) (e:=84844) (x:=1714949521) (z:=1525569663) pow2085144781at84844 (by decide +kernel)
private lemma pow2085144781at188325 : (10 : ZMod 2085144781)^188325 = 635130295 :=
  bit_odd (p:=2085144781) (g:=10) (e:=94162) (x:=865004858) (z:=635130295) pow2085144781at94162 (by decide +kernel)
private lemma pow2085144781at203627 : (10 : ZMod 2085144781)^203627 = 1992897866 :=
  bit_odd (p:=2085144781) (g:=10) (e:=101813) (x:=160602629) (z:=1992897866) pow2085144781at101813 (by decide +kernel)
private lemma pow2085144781at254534 : (10 : ZMod 2085144781)^254534 = 1206353064 :=
  bit_even (p:=2085144781) (g:=10) (e:=127267) (x:=498613812) (z:=1206353064) pow2085144781at127267 (by decide +kernel)
private lemma pow2085144781at339379 : (10 : ZMod 2085144781)^339379 = 544205612 :=
  bit_odd (p:=2085144781) (g:=10) (e:=169689) (x:=1525569663) (z:=544205612) pow2085144781at169689 (by decide +kernel)
private lemma pow2085144781at376651 : (10 : ZMod 2085144781)^376651 = 1583626029 :=
  bit_odd (p:=2085144781) (g:=10) (e:=188325) (x:=635130295) (z:=1583626029) pow2085144781at188325 (by decide +kernel)
private lemma pow2085144781at407254 : (10 : ZMod 2085144781)^407254 = 794597977 :=
  bit_even (p:=2085144781) (g:=10) (e:=203627) (x:=1992897866) (z:=794597977) pow2085144781at203627 (by decide +kernel)
private lemma pow2085144781at509068 : (10 : ZMod 2085144781)^509068 = 1162157941 :=
  bit_even (p:=2085144781) (g:=10) (e:=254534) (x:=1206353064) (z:=1162157941) pow2085144781at254534 (by decide +kernel)
private lemma pow2085144781at678758 : (10 : ZMod 2085144781)^678758 = 2041316183 :=
  bit_even (p:=2085144781) (g:=10) (e:=339379) (x:=544205612) (z:=2041316183) pow2085144781at339379 (by decide +kernel)
private lemma pow2085144781at753303 : (10 : ZMod 2085144781)^753303 = 334223009 :=
  bit_odd (p:=2085144781) (g:=10) (e:=376651) (x:=1583626029) (z:=334223009) pow2085144781at376651 (by decide +kernel)
private lemma pow2085144781at814509 : (10 : ZMod 2085144781)^814509 = 1326476962 :=
  bit_odd (p:=2085144781) (g:=10) (e:=407254) (x:=794597977) (z:=1326476962) pow2085144781at407254 (by decide +kernel)
private lemma pow2085144781at1018137 : (10 : ZMod 2085144781)^1018137 = 1978268048 :=
  bit_odd (p:=2085144781) (g:=10) (e:=509068) (x:=1162157941) (z:=1978268048) pow2085144781at509068 (by decide +kernel)
private lemma pow2085144781at1357516 : (10 : ZMod 2085144781)^1357516 = 117715011 :=
  bit_even (p:=2085144781) (g:=10) (e:=678758) (x:=2041316183) (z:=117715011) pow2085144781at678758 (by decide +kernel)
private lemma pow2085144781at1506607 : (10 : ZMod 2085144781)^1506607 = 970396320 :=
  bit_odd (p:=2085144781) (g:=10) (e:=753303) (x:=334223009) (z:=970396320) pow2085144781at753303 (by decide +kernel)
private lemma pow2085144781at1629019 : (10 : ZMod 2085144781)^1629019 = 992079591 :=
  bit_odd (p:=2085144781) (g:=10) (e:=814509) (x:=1326476962) (z:=992079591) pow2085144781at814509 (by decide +kernel)
private lemma pow2085144781at2036274 : (10 : ZMod 2085144781)^2036274 = 261667627 :=
  bit_even (p:=2085144781) (g:=10) (e:=1018137) (x:=1978268048) (z:=261667627) pow2085144781at1018137 (by decide +kernel)
private lemma pow2085144781at2715032 : (10 : ZMod 2085144781)^2715032 = 428028964 :=
  bit_even (p:=2085144781) (g:=10) (e:=1357516) (x:=117715011) (z:=428028964) pow2085144781at1357516 (by decide +kernel)
private lemma pow2085144781at3013215 : (10 : ZMod 2085144781)^3013215 = 749860487 :=
  bit_odd (p:=2085144781) (g:=10) (e:=1506607) (x:=970396320) (z:=749860487) pow2085144781at1506607 (by decide +kernel)
private lemma pow2085144781at3258038 : (10 : ZMod 2085144781)^3258038 = 1160318838 :=
  bit_even (p:=2085144781) (g:=10) (e:=1629019) (x:=992079591) (z:=1160318838) pow2085144781at1629019 (by decide +kernel)
private lemma pow2085144781at4072548 : (10 : ZMod 2085144781)^4072548 = 1972928947 :=
  bit_even (p:=2085144781) (g:=10) (e:=2036274) (x:=261667627) (z:=1972928947) pow2085144781at2036274 (by decide +kernel)
private lemma pow2085144781at5430064 : (10 : ZMod 2085144781)^5430064 = 2055755533 :=
  bit_even (p:=2085144781) (g:=10) (e:=2715032) (x:=428028964) (z:=2055755533) pow2085144781at2715032 (by decide +kernel)
private lemma pow2085144781at6026430 : (10 : ZMod 2085144781)^6026430 = 1187916222 :=
  bit_even (p:=2085144781) (g:=10) (e:=3013215) (x:=749860487) (z:=1187916222) pow2085144781at3013215 (by decide +kernel)
private lemma pow2085144781at6516077 : (10 : ZMod 2085144781)^6516077 = 1439393102 :=
  bit_odd (p:=2085144781) (g:=10) (e:=3258038) (x:=1160318838) (z:=1439393102) pow2085144781at3258038 (by decide +kernel)
private lemma pow2085144781at8145096 : (10 : ZMod 2085144781)^8145096 = 1808812799 :=
  bit_even (p:=2085144781) (g:=10) (e:=4072548) (x:=1972928947) (z:=1808812799) pow2085144781at4072548 (by decide +kernel)
private lemma pow2085144781at10860129 : (10 : ZMod 2085144781)^10860129 = 434876988 :=
  bit_odd (p:=2085144781) (g:=10) (e:=5430064) (x:=2055755533) (z:=434876988) pow2085144781at5430064 (by decide +kernel)
private lemma pow2085144781at12052860 : (10 : ZMod 2085144781)^12052860 = 1861866849 :=
  bit_even (p:=2085144781) (g:=10) (e:=6026430) (x:=1187916222) (z:=1861866849) pow2085144781at6026430 (by decide +kernel)
private lemma pow2085144781at13032154 : (10 : ZMod 2085144781)^13032154 = 1948151716 :=
  bit_even (p:=2085144781) (g:=10) (e:=6516077) (x:=1439393102) (z:=1948151716) pow2085144781at6516077 (by decide +kernel)
private lemma pow2085144781at16290193 : (10 : ZMod 2085144781)^16290193 = 1707428967 :=
  bit_odd (p:=2085144781) (g:=10) (e:=8145096) (x:=1808812799) (z:=1707428967) pow2085144781at8145096 (by decide +kernel)
private lemma pow2085144781at21720258 : (10 : ZMod 2085144781)^21720258 = 417245088 :=
  bit_even (p:=2085144781) (g:=10) (e:=10860129) (x:=434876988) (z:=417245088) pow2085144781at10860129 (by decide +kernel)
private lemma pow2085144781at26064309 : (10 : ZMod 2085144781)^26064309 = 952734049 :=
  bit_odd (p:=2085144781) (g:=10) (e:=13032154) (x:=1948151716) (z:=952734049) pow2085144781at13032154 (by decide +kernel)
private lemma pow2085144781at32580387 : (10 : ZMod 2085144781)^32580387 = 2011133531 :=
  bit_odd (p:=2085144781) (g:=10) (e:=16290193) (x:=1707428967) (z:=2011133531) pow2085144781at16290193 (by decide +kernel)
private lemma pow2085144781at43440516 : (10 : ZMod 2085144781)^43440516 = 756363998 :=
  bit_even (p:=2085144781) (g:=10) (e:=21720258) (x:=417245088) (z:=756363998) pow2085144781at21720258 (by decide +kernel)
private lemma pow2085144781at52128619 : (10 : ZMod 2085144781)^52128619 = 1323502156 :=
  bit_odd (p:=2085144781) (g:=10) (e:=26064309) (x:=952734049) (z:=1323502156) pow2085144781at26064309 (by decide +kernel)
private lemma pow2085144781at65160774 : (10 : ZMod 2085144781)^65160774 = 212599405 :=
  bit_even (p:=2085144781) (g:=10) (e:=32580387) (x:=2011133531) (z:=212599405) pow2085144781at32580387 (by decide +kernel)
private lemma pow2085144781at86881032 : (10 : ZMod 2085144781)^86881032 = 1241687463 :=
  bit_even (p:=2085144781) (g:=10) (e:=43440516) (x:=756363998) (z:=1241687463) pow2085144781at43440516 (by decide +kernel)
private lemma pow2085144781at104257239 : (10 : ZMod 2085144781)^104257239 = 1603965233 :=
  bit_odd (p:=2085144781) (g:=10) (e:=52128619) (x:=1323502156) (z:=1603965233) pow2085144781at52128619 (by decide +kernel)
private lemma pow2085144781at130321548 : (10 : ZMod 2085144781)^130321548 = 1695418290 :=
  bit_even (p:=2085144781) (g:=10) (e:=65160774) (x:=212599405) (z:=1695418290) pow2085144781at65160774 (by decide +kernel)
private lemma pow2085144781at173762065 : (10 : ZMod 2085144781)^173762065 = 735812640 :=
  bit_odd (p:=2085144781) (g:=10) (e:=86881032) (x:=1241687463) (z:=735812640) pow2085144781at86881032 (by decide +kernel)
private lemma pow2085144781at208514478 : (10 : ZMod 2085144781)^208514478 = 306193749 :=
  bit_even (p:=2085144781) (g:=10) (e:=104257239) (x:=1603965233) (z:=306193749) pow2085144781at104257239 (by decide +kernel)
private lemma pow2085144781at260643097 : (10 : ZMod 2085144781)^260643097 = 679118649 :=
  bit_odd (p:=2085144781) (g:=10) (e:=130321548) (x:=1695418290) (z:=679118649) pow2085144781at130321548 (by decide +kernel)
private lemma pow2085144781at347524130 : (10 : ZMod 2085144781)^347524130 = 526251774 :=
  bit_even (p:=2085144781) (g:=10) (e:=173762065) (x:=735812640) (z:=526251774) pow2085144781at173762065 (by decide +kernel)
private lemma pow2085144781at417028956 : (10 : ZMod 2085144781)^417028956 = 1091487843 :=
  bit_even (p:=2085144781) (g:=10) (e:=208514478) (x:=306193749) (z:=1091487843) pow2085144781at208514478 (by decide +kernel)
private lemma pow2085144781at521286195 : (10 : ZMod 2085144781)^521286195 = 1048907311 :=
  bit_odd (p:=2085144781) (g:=10) (e:=260643097) (x:=679118649) (z:=1048907311) pow2085144781at260643097 (by decide +kernel)
private lemma pow2085144781at695048260 : (10 : ZMod 2085144781)^695048260 = 526251773 :=
  bit_even (p:=2085144781) (g:=10) (e:=347524130) (x:=526251774) (z:=526251773) pow2085144781at347524130 (by decide +kernel)
private lemma pow2085144781at1042572390 : (10 : ZMod 2085144781)^1042572390 = 2085144780 :=
  bit_even (p:=2085144781) (g:=10) (e:=521286195) (x:=1048907311) (z:=2085144780) pow2085144781at521286195 (by decide +kernel)
private lemma pow2085144781at2085144780 : (10 : ZMod 2085144781)^2085144780 = 1 :=
  bit_even (p:=2085144781) (g:=10) (e:=1042572390) (x:=2085144780) (z:=1) pow2085144781at1042572390 (by decide +kernel)

private theorem prime2085144781 : Nat.Prime 2085144781 := by
  refine lucas_primality 2085144781 ((10:ℕ):ZMod 2085144781) pow2085144781at2085144780 (fun q hq hd => ?_)
  have e : 2085144781-1 = ([2^2, 3^1, 5^1, 173^1, 200881^1] : List ℕ).prod := by decide +kernel
  rw [e] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (10:ZMod 2085144781)^1042572390 ≠ 1
    rw [pow2085144781at1042572390]
    decide +kernel
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (10:ZMod 2085144781)^695048260 ≠ 1
    rw [pow2085144781at695048260]
    decide +kernel
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (10:ZMod 2085144781)^417028956 ≠ 1
    rw [pow2085144781at417028956]
    decide +kernel
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 173)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (10:ZMod 2085144781)^12052860 ≠ 1
    rw [pow2085144781at12052860]
    decide +kernel
  · have eq := (Nat.prime_dvd_prime_iff_eq hq prime200881).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (10:ZMod 2085144781)^10380 ≠ 1
    rw [pow2085144781at10380]
    decide +kernel

theorem witness2085144781 : Erdos382.LargestPrimeRepeated 4347828757731537944 4347828757731537962 := by
  apply from_square (p := 2085144781) (by decide) (by decide) prime2085144781 (by decide)
  intro n hn q hq hd
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hn
  interval_cases n
  · exact bounded_factors hq hd [2, 2, 2, 28627, 465587, 40776107] (by norm_num) (by decide)
  · exact bounded_factors hq hd [3, 3, 5, 31, 43, 89, 60539, 13452547] (by norm_num) (by decide)
  · exact bounded_factors hq hd [2, 7, 487, 5131249, 124277453] (by norm_num) (by decide)
  · exact bounded_factors hq hd [11, 243390841, 1623960697] (by norm_num) (by decide)
  · exact bounded_factors hq hd [2, 2, 3, 23, 677, 554137, 41991127] (by norm_num) (by decide)
  · exact bounded_factors hq hd [13, 48193, 158699, 43729139] (by norm_num) (by decide)
  · exact bounded_factors hq hd [2, 5, 5, 827, 977, 1223, 2269, 38783] (by norm_num) (by decide)
  · exact bounded_factors hq hd [3, 1249, 2596871, 446825923] (by norm_num) (by decide)
  · exact bounded_factors hq hd [2, 2, 2, 2, 2, 19, 130321549, 54872231] (by norm_num) (by decide)
  · exact bounded_factors hq hd [7, 281, 577, 92353, 41480239] (by norm_num) (by decide)
  · exact bounded_factors hq hd [2, 3, 3, 3, 3, 3, 709, 86371, 146090501] (by norm_num) (by decide)
  · exact bounded_factors hq hd [5, 547, 8935391, 177910483] (by norm_num) (by decide)
  · exact bounded_factors hq hd [2, 2, 202049, 4241101, 1268461] (by norm_num) (by decide)
  · exact bounded_factors hq hd [3, 59, 9721, 214499, 11780479] (by norm_num) (by decide)
  · exact bounded_factors hq hd [2, 11, 3011, 12613, 29833, 174431] (by norm_num) (by decide)
  · exact bounded_factors hq hd [17, 17, 1583, 50993, 186373049] (by norm_num) (by decide)
  · exact bounded_factors hq hd [2, 2, 2, 3, 5, 7, 173, 200881, 148938913] (by norm_num) (by decide)
  · exact bounded_factors hq hd [2085144781, 2085144781] (by norm_num) (by decide)
  · exact bounded_factors hq hd [2, 13, 41, 5113, 18401, 43350889] (by norm_num) (by decide)


private lemma pow498397at1 : (2 : ZMod 498397)^1 = 2 := by simp
private lemma pow498397at2 : (2 : ZMod 498397)^2 = 4 :=
  bit_even (p:=498397) (g:=2) (e:=1) (x:=2) (z:=4) pow498397at1 (by decide +kernel)
private lemma pow498397at3 : (2 : ZMod 498397)^3 = 8 :=
  bit_odd (p:=498397) (g:=2) (e:=1) (x:=2) (z:=8) pow498397at1 (by decide +kernel)
private lemma pow498397at5 : (2 : ZMod 498397)^5 = 32 :=
  bit_odd (p:=498397) (g:=2) (e:=2) (x:=4) (z:=32) pow498397at2 (by decide +kernel)
private lemma pow498397at7 : (2 : ZMod 498397)^7 = 128 :=
  bit_odd (p:=498397) (g:=2) (e:=3) (x:=8) (z:=128) pow498397at3 (by decide +kernel)
private lemma pow498397at10 : (2 : ZMod 498397)^10 = 1024 :=
  bit_even (p:=498397) (g:=2) (e:=5) (x:=32) (z:=1024) pow498397at5 (by decide +kernel)
private lemma pow498397at11 : (2 : ZMod 498397)^11 = 2048 :=
  bit_odd (p:=498397) (g:=2) (e:=5) (x:=32) (z:=2048) pow498397at5 (by decide +kernel)
private lemma pow498397at15 : (2 : ZMod 498397)^15 = 32768 :=
  bit_odd (p:=498397) (g:=2) (e:=7) (x:=128) (z:=32768) pow498397at7 (by decide +kernel)
private lemma pow498397at20 : (2 : ZMod 498397)^20 = 51782 :=
  bit_even (p:=498397) (g:=2) (e:=10) (x:=1024) (z:=51782) pow498397at10 (by decide +kernel)
private lemma pow498397at23 : (2 : ZMod 498397)^23 = 414256 :=
  bit_odd (p:=498397) (g:=2) (e:=11) (x:=2048) (z:=414256) pow498397at11 (by decide +kernel)
private lemma pow498397at30 : (2 : ZMod 498397)^30 = 194686 :=
  bit_even (p:=498397) (g:=2) (e:=15) (x:=32768) (z:=194686) pow498397at15 (by decide +kernel)
private lemma pow498397at40 : (2 : ZMod 498397)^40 = 498061 :=
  bit_even (p:=498397) (g:=2) (e:=20) (x:=51782) (z:=498061) pow498397at20 (by decide +kernel)
private lemma pow498397at47 : (2 : ZMod 498397)^47 = 455389 :=
  bit_odd (p:=498397) (g:=2) (e:=23) (x:=414256) (z:=455389) pow498397at23 (by decide +kernel)
private lemma pow498397at60 : (2 : ZMod 498397)^60 = 45143 :=
  bit_even (p:=498397) (g:=2) (e:=30) (x:=194686) (z:=45143) pow498397at30 (by decide +kernel)
private lemma pow498397at61 : (2 : ZMod 498397)^61 = 90286 :=
  bit_odd (p:=498397) (g:=2) (e:=30) (x:=194686) (z:=90286) pow498397at30 (by decide +kernel)
private lemma pow498397at81 : (2 : ZMod 498397)^81 = 225792 :=
  bit_odd (p:=498397) (g:=2) (e:=40) (x:=498061) (z:=225792) pow498397at40 (by decide +kernel)
private lemma pow498397at94 : (2 : ZMod 498397)^94 = 136797 :=
  bit_even (p:=498397) (g:=2) (e:=47) (x:=455389) (z:=136797) pow498397at47 (by decide +kernel)
private lemma pow498397at121 : (2 : ZMod 498397)^121 = 388629 :=
  bit_odd (p:=498397) (g:=2) (e:=60) (x:=45143) (z:=388629) pow498397at60 (by decide +kernel)
private lemma pow498397at123 : (2 : ZMod 498397)^123 = 59325 :=
  bit_odd (p:=498397) (g:=2) (e:=61) (x:=90286) (z:=59325) pow498397at61 (by decide +kernel)
private lemma pow498397at162 : (2 : ZMod 498397)^162 = 1340 :=
  bit_even (p:=498397) (g:=2) (e:=81) (x:=225792) (z:=1340) pow498397at81 (by decide +kernel)
private lemma pow498397at189 : (2 : ZMod 498397)^189 = 214100 :=
  bit_odd (p:=498397) (g:=2) (e:=94) (x:=136797) (z:=214100) pow498397at94 (by decide +kernel)
private lemma pow498397at243 : (2 : ZMod 498397)^243 = 34301 :=
  bit_odd (p:=498397) (g:=2) (e:=121) (x:=388629) (z:=34301) pow498397at121 (by decide +kernel)
private lemma pow498397at246 : (2 : ZMod 498397)^246 = 274408 :=
  bit_even (p:=498397) (g:=2) (e:=123) (x:=59325) (z:=274408) pow498397at123 (by decide +kernel)
private lemma pow498397at324 : (2 : ZMod 498397)^324 = 300409 :=
  bit_even (p:=498397) (g:=2) (e:=162) (x:=1340) (z:=300409) pow498397at162 (by decide +kernel)
private lemma pow498397at379 : (2 : ZMod 498397)^379 = 482232 :=
  bit_odd (p:=498397) (g:=2) (e:=189) (x:=214100) (z:=482232) pow498397at189 (by decide +kernel)
private lemma pow498397at486 : (2 : ZMod 498397)^486 = 341681 :=
  bit_even (p:=498397) (g:=2) (e:=243) (x:=34301) (z:=341681) pow498397at243 (by decide +kernel)
private lemma pow498397at492 : (2 : ZMod 498397)^492 = 436513 :=
  bit_even (p:=498397) (g:=2) (e:=246) (x:=274408) (z:=436513) pow498397at246 (by decide +kernel)
private lemma pow498397at648 : (2 : ZMod 498397)^648 = 324094 :=
  bit_even (p:=498397) (g:=2) (e:=324) (x:=300409) (z:=324094) pow498397at324 (by decide +kernel)
private lemma pow498397at759 : (2 : ZMod 498397)^759 = 294394 :=
  bit_odd (p:=498397) (g:=2) (e:=379) (x:=482232) (z:=294394) pow498397at379 (by decide +kernel)
private lemma pow498397at973 : (2 : ZMod 498397)^973 = 292977 :=
  bit_odd (p:=498397) (g:=2) (e:=486) (x:=341681) (z:=292977) pow498397at486 (by decide +kernel)
private lemma pow498397at1297 : (2 : ZMod 498397)^1297 = 4569 :=
  bit_odd (p:=498397) (g:=2) (e:=648) (x:=324094) (z:=4569) pow498397at648 (by decide +kernel)
private lemma pow498397at1519 : (2 : ZMod 498397)^1519 = 155430 :=
  bit_odd (p:=498397) (g:=2) (e:=759) (x:=294394) (z:=155430) pow498397at759 (by decide +kernel)
private lemma pow498397at1946 : (2 : ZMod 498397)^1946 = 95998 :=
  bit_even (p:=498397) (g:=2) (e:=973) (x:=292977) (z:=95998) pow498397at973 (by decide +kernel)
private lemma pow498397at2595 : (2 : ZMod 498397)^2595 = 384571 :=
  bit_odd (p:=498397) (g:=2) (e:=1297) (x:=4569) (z:=384571) pow498397at1297 (by decide +kernel)
private lemma pow498397at3039 : (2 : ZMod 498397)^3039 = 371032 :=
  bit_odd (p:=498397) (g:=2) (e:=1519) (x:=155430) (z:=371032) pow498397at1519 (by decide +kernel)
private lemma pow498397at3893 : (2 : ZMod 498397)^3893 = 12551 :=
  bit_odd (p:=498397) (g:=2) (e:=1946) (x:=95998) (z:=12551) pow498397at1946 (by decide +kernel)
private lemma pow498397at5191 : (2 : ZMod 498397)^5191 = 59728 :=
  bit_odd (p:=498397) (g:=2) (e:=2595) (x:=384571) (z:=59728) pow498397at2595 (by decide +kernel)
private lemma pow498397at6078 : (2 : ZMod 498397)^6078 = 17669 :=
  bit_even (p:=498397) (g:=2) (e:=3039) (x:=371032) (z:=17669) pow498397at3039 (by decide +kernel)
private lemma pow498397at7787 : (2 : ZMod 498397)^7787 = 68298 :=
  bit_odd (p:=498397) (g:=2) (e:=3893) (x:=12551) (z:=68298) pow498397at3893 (by decide +kernel)
private lemma pow498397at10383 : (2 : ZMod 498397)^10383 = 314913 :=
  bit_odd (p:=498397) (g:=2) (e:=5191) (x:=59728) (z:=314913) pow498397at5191 (by decide +kernel)
private lemma pow498397at12156 : (2 : ZMod 498397)^12156 = 197039 :=
  bit_even (p:=498397) (g:=2) (e:=6078) (x:=17669) (z:=197039) pow498397at6078 (by decide +kernel)
private lemma pow498397at15574 : (2 : ZMod 498397)^15574 = 119281 :=
  bit_even (p:=498397) (g:=2) (e:=7787) (x:=68298) (z:=119281) pow498397at7787 (by decide +kernel)
private lemma pow498397at20766 : (2 : ZMod 498397)^20766 = 159303 :=
  bit_even (p:=498397) (g:=2) (e:=10383) (x:=314913) (z:=159303) pow498397at10383 (by decide +kernel)
private lemma pow498397at31149 : (2 : ZMod 498397)^31149 = 435604 :=
  bit_odd (p:=498397) (g:=2) (e:=15574) (x:=119281) (z:=435604) pow498397at15574 (by decide +kernel)
private lemma pow498397at41533 : (2 : ZMod 498397)^41533 = 134726 :=
  bit_odd (p:=498397) (g:=2) (e:=20766) (x:=159303) (z:=134726) pow498397at20766 (by decide +kernel)
private lemma pow498397at62299 : (2 : ZMod 498397)^62299 = 284364 :=
  bit_odd (p:=498397) (g:=2) (e:=31149) (x:=435604) (z:=284364) pow498397at31149 (by decide +kernel)
private lemma pow498397at83066 : (2 : ZMod 498397)^83066 = 473130 :=
  bit_even (p:=498397) (g:=2) (e:=41533) (x:=134726) (z:=473130) pow498397at41533 (by decide +kernel)
private lemma pow498397at124599 : (2 : ZMod 498397)^124599 = 428065 :=
  bit_odd (p:=498397) (g:=2) (e:=62299) (x:=284364) (z:=428065) pow498397at62299 (by decide +kernel)
private lemma pow498397at166132 : (2 : ZMod 498397)^166132 = 473129 :=
  bit_even (p:=498397) (g:=2) (e:=83066) (x:=473130) (z:=473129) pow498397at83066 (by decide +kernel)
private lemma pow498397at249198 : (2 : ZMod 498397)^249198 = 498396 :=
  bit_even (p:=498397) (g:=2) (e:=124599) (x:=428065) (z:=498396) pow498397at124599 (by decide +kernel)
private lemma pow498397at498396 : (2 : ZMod 498397)^498396 = 1 :=
  bit_even (p:=498397) (g:=2) (e:=249198) (x:=498396) (z:=1) pow498397at249198 (by decide +kernel)

private theorem prime498397 : Nat.Prime 498397 := by
  refine lucas_primality 498397 ((2:ℕ):ZMod 498397) pow498397at498396 (fun q hq hd => ?_)
  have e : 498397-1 = ([2^2, 3^1, 41^1, 1013^1] : List ℕ).prod := by decide +kernel
  rw [e] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (2:ZMod 498397)^249198 ≠ 1
    rw [pow498397at249198]
    decide +kernel
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (2:ZMod 498397)^166132 ≠ 1
    rw [pow498397at166132]
    decide +kernel
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 41)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (2:ZMod 498397)^12156 ≠ 1
    rw [pow498397at12156]
    decide +kernel
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1013)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (2:ZMod 498397)^492 ≠ 1
    rw [pow498397at492]
    decide +kernel

private lemma pow56817259at1 : (2 : ZMod 56817259)^1 = 2 := by simp
private lemma pow56817259at2 : (2 : ZMod 56817259)^2 = 4 :=
  bit_even (p:=56817259) (g:=2) (e:=1) (x:=2) (z:=4) pow56817259at1 (by decide +kernel)
private lemma pow56817259at3 : (2 : ZMod 56817259)^3 = 8 :=
  bit_odd (p:=56817259) (g:=2) (e:=1) (x:=2) (z:=8) pow56817259at1 (by decide +kernel)
private lemma pow56817259at4 : (2 : ZMod 56817259)^4 = 16 :=
  bit_even (p:=56817259) (g:=2) (e:=2) (x:=4) (z:=16) pow56817259at2 (by decide +kernel)
private lemma pow56817259at5 : (2 : ZMod 56817259)^5 = 32 :=
  bit_odd (p:=56817259) (g:=2) (e:=2) (x:=4) (z:=32) pow56817259at2 (by decide +kernel)
private lemma pow56817259at6 : (2 : ZMod 56817259)^6 = 64 :=
  bit_even (p:=56817259) (g:=2) (e:=3) (x:=8) (z:=64) pow56817259at3 (by decide +kernel)
private lemma pow56817259at7 : (2 : ZMod 56817259)^7 = 128 :=
  bit_odd (p:=56817259) (g:=2) (e:=3) (x:=8) (z:=128) pow56817259at3 (by decide +kernel)
private lemma pow56817259at9 : (2 : ZMod 56817259)^9 = 512 :=
  bit_odd (p:=56817259) (g:=2) (e:=4) (x:=16) (z:=512) pow56817259at4 (by decide +kernel)
private lemma pow56817259at11 : (2 : ZMod 56817259)^11 = 2048 :=
  bit_odd (p:=56817259) (g:=2) (e:=5) (x:=32) (z:=2048) pow56817259at5 (by decide +kernel)
private lemma pow56817259at13 : (2 : ZMod 56817259)^13 = 8192 :=
  bit_odd (p:=56817259) (g:=2) (e:=6) (x:=64) (z:=8192) pow56817259at6 (by decide +kernel)
private lemma pow56817259at14 : (2 : ZMod 56817259)^14 = 16384 :=
  bit_even (p:=56817259) (g:=2) (e:=7) (x:=128) (z:=16384) pow56817259at7 (by decide +kernel)
private lemma pow56817259at18 : (2 : ZMod 56817259)^18 = 262144 :=
  bit_even (p:=56817259) (g:=2) (e:=9) (x:=512) (z:=262144) pow56817259at9 (by decide +kernel)
private lemma pow56817259at22 : (2 : ZMod 56817259)^22 = 4194304 :=
  bit_even (p:=56817259) (g:=2) (e:=11) (x:=2048) (z:=4194304) pow56817259at11 (by decide +kernel)
private lemma pow56817259at27 : (2 : ZMod 56817259)^27 = 20583210 :=
  bit_odd (p:=56817259) (g:=2) (e:=13) (x:=8192) (z:=20583210) pow56817259at13 (by decide +kernel)
private lemma pow56817259at28 : (2 : ZMod 56817259)^28 = 41166420 :=
  bit_even (p:=56817259) (g:=2) (e:=14) (x:=16384) (z:=41166420) pow56817259at14 (by decide +kernel)
private lemma pow56817259at36 : (2 : ZMod 56817259)^36 = 27410605 :=
  bit_even (p:=56817259) (g:=2) (e:=18) (x:=262144) (z:=27410605) pow56817259at18 (by decide +kernel)
private lemma pow56817259at45 : (2 : ZMod 56817259)^45 = 366787 :=
  bit_odd (p:=56817259) (g:=2) (e:=22) (x:=4194304) (z:=366787) pow56817259at22 (by decide +kernel)
private lemma pow56817259at54 : (2 : ZMod 56817259)^54 = 17343167 :=
  bit_even (p:=56817259) (g:=2) (e:=27) (x:=20583210) (z:=17343167) pow56817259at27 (by decide +kernel)
private lemma pow56817259at57 : (2 : ZMod 56817259)^57 = 25110818 :=
  bit_odd (p:=56817259) (g:=2) (e:=28) (x:=41166420) (z:=25110818) pow56817259at28 (by decide +kernel)
private lemma pow56817259at72 : (2 : ZMod 56817259)^72 = 3739386 :=
  bit_even (p:=56817259) (g:=2) (e:=36) (x:=27410605) (z:=3739386) pow56817259at36 (by decide +kernel)
private lemma pow56817259at91 : (2 : ZMod 56817259)^91 = 35685373 :=
  bit_odd (p:=56817259) (g:=2) (e:=45) (x:=366787) (z:=35685373) pow56817259at45 (by decide +kernel)
private lemma pow56817259at108 : (2 : ZMod 56817259)^108 = 42814458 :=
  bit_even (p:=56817259) (g:=2) (e:=54) (x:=17343167) (z:=42814458) pow56817259at54 (by decide +kernel)
private lemma pow56817259at114 : (2 : ZMod 56817259)^114 = 12896880 :=
  bit_even (p:=56817259) (g:=2) (e:=57) (x:=25110818) (z:=12896880) pow56817259at57 (by decide +kernel)
private lemma pow56817259at144 : (2 : ZMod 56817259)^144 = 52948060 :=
  bit_even (p:=56817259) (g:=2) (e:=72) (x:=3739386) (z:=52948060) pow56817259at72 (by decide +kernel)
private lemma pow56817259at182 : (2 : ZMod 56817259)^182 = 52009539 :=
  bit_even (p:=56817259) (g:=2) (e:=91) (x:=35685373) (z:=52009539) pow56817259at91 (by decide +kernel)
private lemma pow56817259at216 : (2 : ZMod 56817259)^216 = 29615277 :=
  bit_even (p:=56817259) (g:=2) (e:=108) (x:=42814458) (z:=29615277) pow56817259at108 (by decide +kernel)
private lemma pow56817259at288 : (2 : ZMod 56817259)^288 = 34962209 :=
  bit_even (p:=56817259) (g:=2) (e:=144) (x:=52948060) (z:=34962209) pow56817259at144 (by decide +kernel)
private lemma pow56817259at365 : (2 : ZMod 56817259)^365 = 3122112 :=
  bit_odd (p:=56817259) (g:=2) (e:=182) (x:=52009539) (z:=3122112) pow56817259at182 (by decide +kernel)
private lemma pow56817259at433 : (2 : ZMod 56817259)^433 = 26628874 :=
  bit_odd (p:=56817259) (g:=2) (e:=216) (x:=29615277) (z:=26628874) pow56817259at216 (by decide +kernel)
private lemma pow56817259at577 : (2 : ZMod 56817259)^577 = 4818674 :=
  bit_odd (p:=56817259) (g:=2) (e:=288) (x:=34962209) (z:=4818674) pow56817259at288 (by decide +kernel)
private lemma pow56817259at730 : (2 : ZMod 56817259)^730 = 14386504 :=
  bit_even (p:=56817259) (g:=2) (e:=365) (x:=3122112) (z:=14386504) pow56817259at365 (by decide +kernel)
private lemma pow56817259at866 : (2 : ZMod 56817259)^866 = 38472104 :=
  bit_even (p:=56817259) (g:=2) (e:=433) (x:=26628874) (z:=38472104) pow56817259at433 (by decide +kernel)
private lemma pow56817259at1155 : (2 : ZMod 56817259)^1155 = 49313715 :=
  bit_odd (p:=56817259) (g:=2) (e:=577) (x:=4818674) (z:=49313715) pow56817259at577 (by decide +kernel)
private lemma pow56817259at1460 : (2 : ZMod 56817259)^1460 = 29398953 :=
  bit_even (p:=56817259) (g:=2) (e:=730) (x:=14386504) (z:=29398953) pow56817259at730 (by decide +kernel)
private lemma pow56817259at1733 : (2 : ZMod 56817259)^1733 = 15265456 :=
  bit_odd (p:=56817259) (g:=2) (e:=866) (x:=38472104) (z:=15265456) pow56817259at866 (by decide +kernel)
private lemma pow56817259at2311 : (2 : ZMod 56817259)^2311 = 49055995 :=
  bit_odd (p:=56817259) (g:=2) (e:=1155) (x:=49313715) (z:=49055995) pow56817259at1155 (by decide +kernel)
private lemma pow56817259at2920 : (2 : ZMod 56817259)^2920 = 32131368 :=
  bit_even (p:=56817259) (g:=2) (e:=1460) (x:=29398953) (z:=32131368) pow56817259at1460 (by decide +kernel)
private lemma pow56817259at3467 : (2 : ZMod 56817259)^3467 = 11320707 :=
  bit_odd (p:=56817259) (g:=2) (e:=1733) (x:=15265456) (z:=11320707) pow56817259at1733 (by decide +kernel)
private lemma pow56817259at4623 : (2 : ZMod 56817259)^4623 = 30847936 :=
  bit_odd (p:=56817259) (g:=2) (e:=2311) (x:=49055995) (z:=30847936) pow56817259at2311 (by decide +kernel)
private lemma pow56817259at5840 : (2 : ZMod 56817259)^5840 = 43962935 :=
  bit_even (p:=56817259) (g:=2) (e:=2920) (x:=32131368) (z:=43962935) pow56817259at2920 (by decide +kernel)
private lemma pow56817259at6935 : (2 : ZMod 56817259)^6935 = 11113207 :=
  bit_odd (p:=56817259) (g:=2) (e:=3467) (x:=11320707) (z:=11113207) pow56817259at3467 (by decide +kernel)
private lemma pow56817259at9247 : (2 : ZMod 56817259)^9247 = 29095705 :=
  bit_odd (p:=56817259) (g:=2) (e:=4623) (x:=30847936) (z:=29095705) pow56817259at4623 (by decide +kernel)
private lemma pow56817259at11681 : (2 : ZMod 56817259)^11681 = 44761590 :=
  bit_odd (p:=56817259) (g:=2) (e:=5840) (x:=43962935) (z:=44761590) pow56817259at5840 (by decide +kernel)
private lemma pow56817259at13871 : (2 : ZMod 56817259)^13871 = 12862947 :=
  bit_odd (p:=56817259) (g:=2) (e:=6935) (x:=11113207) (z:=12862947) pow56817259at6935 (by decide +kernel)
private lemma pow56817259at18495 : (2 : ZMod 56817259)^18495 = 41501227 :=
  bit_odd (p:=56817259) (g:=2) (e:=9247) (x:=29095705) (z:=41501227) pow56817259at9247 (by decide +kernel)
private lemma pow56817259at23362 : (2 : ZMod 56817259)^23362 = 38342971 :=
  bit_even (p:=56817259) (g:=2) (e:=11681) (x:=44761590) (z:=38342971) pow56817259at11681 (by decide +kernel)
private lemma pow56817259at27742 : (2 : ZMod 56817259)^27742 = 24646751 :=
  bit_even (p:=56817259) (g:=2) (e:=13871) (x:=12862947) (z:=24646751) pow56817259at13871 (by decide +kernel)
private lemma pow56817259at36990 : (2 : ZMod 56817259)^36990 = 43981573 :=
  bit_even (p:=56817259) (g:=2) (e:=18495) (x:=41501227) (z:=43981573) pow56817259at18495 (by decide +kernel)
private lemma pow56817259at46724 : (2 : ZMod 56817259)^46724 = 30898009 :=
  bit_even (p:=56817259) (g:=2) (e:=23362) (x:=38342971) (z:=30898009) pow56817259at23362 (by decide +kernel)
private lemma pow56817259at55485 : (2 : ZMod 56817259)^55485 = 27352563 :=
  bit_odd (p:=56817259) (g:=2) (e:=27742) (x:=24646751) (z:=27352563) pow56817259at27742 (by decide +kernel)
private lemma pow56817259at73980 : (2 : ZMod 56817259)^73980 = 11016008 :=
  bit_even (p:=56817259) (g:=2) (e:=36990) (x:=43981573) (z:=11016008) pow56817259at36990 (by decide +kernel)
private lemma pow56817259at93449 : (2 : ZMod 56817259)^93449 = 45754928 :=
  bit_odd (p:=56817259) (g:=2) (e:=46724) (x:=30898009) (z:=45754928) pow56817259at46724 (by decide +kernel)
private lemma pow56817259at110971 : (2 : ZMod 56817259)^110971 = 49359652 :=
  bit_odd (p:=56817259) (g:=2) (e:=55485) (x:=27352563) (z:=49359652) pow56817259at55485 (by decide +kernel)
private lemma pow56817259at147961 : (2 : ZMod 56817259)^147961 = 56490562 :=
  bit_odd (p:=56817259) (g:=2) (e:=73980) (x:=11016008) (z:=56490562) pow56817259at73980 (by decide +kernel)
private lemma pow56817259at186898 : (2 : ZMod 56817259)^186898 = 52480778 :=
  bit_even (p:=56817259) (g:=2) (e:=93449) (x:=45754928) (z:=52480778) pow56817259at93449 (by decide +kernel)
private lemma pow56817259at221942 : (2 : ZMod 56817259)^221942 = 44108004 :=
  bit_even (p:=56817259) (g:=2) (e:=110971) (x:=49359652) (z:=44108004) pow56817259at110971 (by decide +kernel)
private lemma pow56817259at295923 : (2 : ZMod 56817259)^295923 = 56234814 :=
  bit_odd (p:=56817259) (g:=2) (e:=147961) (x:=56490562) (z:=56234814) pow56817259at147961 (by decide +kernel)
private lemma pow56817259at373797 : (2 : ZMod 56817259)^373797 = 7148931 :=
  bit_odd (p:=56817259) (g:=2) (e:=186898) (x:=52480778) (z:=7148931) pow56817259at186898 (by decide +kernel)
private lemma pow56817259at443884 : (2 : ZMod 56817259)^443884 = 2033774 :=
  bit_even (p:=56817259) (g:=2) (e:=221942) (x:=44108004) (z:=2033774) pow56817259at221942 (by decide +kernel)
private lemma pow56817259at591846 : (2 : ZMod 56817259)^591846 = 43141795 :=
  bit_even (p:=56817259) (g:=2) (e:=295923) (x:=56234814) (z:=43141795) pow56817259at295923 (by decide +kernel)
private lemma pow56817259at747595 : (2 : ZMod 56817259)^747595 = 9492745 :=
  bit_odd (p:=56817259) (g:=2) (e:=373797) (x:=7148931) (z:=9492745) pow56817259at373797 (by decide +kernel)
private lemma pow56817259at887769 : (2 : ZMod 56817259)^887769 = 50907529 :=
  bit_odd (p:=56817259) (g:=2) (e:=443884) (x:=2033774) (z:=50907529) pow56817259at443884 (by decide +kernel)
private lemma pow56817259at1183692 : (2 : ZMod 56817259)^1183692 = 46322371 :=
  bit_even (p:=56817259) (g:=2) (e:=591846) (x:=43141795) (z:=46322371) pow56817259at591846 (by decide +kernel)
private lemma pow56817259at1495191 : (2 : ZMod 56817259)^1495191 = 12904791 :=
  bit_odd (p:=56817259) (g:=2) (e:=747595) (x:=9492745) (z:=12904791) pow56817259at747595 (by decide +kernel)
private lemma pow56817259at1775539 : (2 : ZMod 56817259)^1775539 = 42745416 :=
  bit_odd (p:=56817259) (g:=2) (e:=887769) (x:=50907529) (z:=42745416) pow56817259at887769 (by decide +kernel)
private lemma pow56817259at2367385 : (2 : ZMod 56817259)^2367385 = 5655073 :=
  bit_odd (p:=56817259) (g:=2) (e:=1183692) (x:=46322371) (z:=5655073) pow56817259at1183692 (by decide +kernel)
private lemma pow56817259at2990382 : (2 : ZMod 56817259)^2990382 = 28751580 :=
  bit_even (p:=56817259) (g:=2) (e:=1495191) (x:=12904791) (z:=28751580) pow56817259at1495191 (by decide +kernel)
private lemma pow56817259at3551078 : (2 : ZMod 56817259)^3551078 = 38395540 :=
  bit_even (p:=56817259) (g:=2) (e:=1775539) (x:=42745416) (z:=38395540) pow56817259at1775539 (by decide +kernel)
private lemma pow56817259at4734771 : (2 : ZMod 56817259)^4734771 = 1459027 :=
  bit_odd (p:=56817259) (g:=2) (e:=2367385) (x:=5655073) (z:=1459027) pow56817259at2367385 (by decide +kernel)
private lemma pow56817259at7102157 : (2 : ZMod 56817259)^7102157 = 30953018 :=
  bit_odd (p:=56817259) (g:=2) (e:=3551078) (x:=38395540) (z:=30953018) pow56817259at3551078 (by decide +kernel)
private lemma pow56817259at9469543 : (2 : ZMod 56817259)^9469543 = 31904811 :=
  bit_odd (p:=56817259) (g:=2) (e:=4734771) (x:=1459027) (z:=31904811) pow56817259at4734771 (by decide +kernel)
private lemma pow56817259at14204314 : (2 : ZMod 56817259)^14204314 = 54918269 :=
  bit_even (p:=56817259) (g:=2) (e:=7102157) (x:=30953018) (z:=54918269) pow56817259at7102157 (by decide +kernel)
private lemma pow56817259at18939086 : (2 : ZMod 56817259)^18939086 = 31904810 :=
  bit_even (p:=56817259) (g:=2) (e:=9469543) (x:=31904811) (z:=31904810) pow56817259at9469543 (by decide +kernel)
private lemma pow56817259at28408629 : (2 : ZMod 56817259)^28408629 = 56817258 :=
  bit_odd (p:=56817259) (g:=2) (e:=14204314) (x:=54918269) (z:=56817258) pow56817259at14204314 (by decide +kernel)
private lemma pow56817259at56817258 : (2 : ZMod 56817259)^56817258 = 1 :=
  bit_even (p:=56817259) (g:=2) (e:=28408629) (x:=56817258) (z:=1) pow56817259at28408629 (by decide +kernel)

private theorem prime56817259 : Nat.Prime 56817259 := by
  refine lucas_primality 56817259 ((2:ℕ):ZMod 56817259) pow56817259at56817258 (fun q hq hd => ?_)
  have e : 56817259-1 = ([2^1, 3^1, 19^1, 498397^1] : List ℕ).prod := by decide +kernel
  rw [e] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (2:ZMod 56817259)^28408629 ≠ 1
    rw [pow56817259at28408629]
    decide +kernel
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (2:ZMod 56817259)^18939086 ≠ 1
    rw [pow56817259at18939086]
    decide +kernel
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (2:ZMod 56817259)^2990382 ≠ 1
    rw [pow56817259at2990382]
    decide +kernel
  · have eq := (Nat.prime_dvd_prime_iff_eq hq prime498397).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (2:ZMod 56817259)^114 ≠ 1
    rw [pow56817259at114]
    decide +kernel

private lemma pow3068131987at1 : (2 : ZMod 3068131987)^1 = 2 := by simp
private lemma pow3068131987at2 : (2 : ZMod 3068131987)^2 = 4 :=
  bit_even (p:=3068131987) (g:=2) (e:=1) (x:=2) (z:=4) pow3068131987at1 (by decide +kernel)
private lemma pow3068131987at3 : (2 : ZMod 3068131987)^3 = 8 :=
  bit_odd (p:=3068131987) (g:=2) (e:=1) (x:=2) (z:=8) pow3068131987at1 (by decide +kernel)
private lemma pow3068131987at5 : (2 : ZMod 3068131987)^5 = 32 :=
  bit_odd (p:=3068131987) (g:=2) (e:=2) (x:=4) (z:=32) pow3068131987at2 (by decide +kernel)
private lemma pow3068131987at6 : (2 : ZMod 3068131987)^6 = 64 :=
  bit_even (p:=3068131987) (g:=2) (e:=3) (x:=8) (z:=64) pow3068131987at3 (by decide +kernel)
private lemma pow3068131987at7 : (2 : ZMod 3068131987)^7 = 128 :=
  bit_odd (p:=3068131987) (g:=2) (e:=3) (x:=8) (z:=128) pow3068131987at3 (by decide +kernel)
private lemma pow3068131987at11 : (2 : ZMod 3068131987)^11 = 2048 :=
  bit_odd (p:=3068131987) (g:=2) (e:=5) (x:=32) (z:=2048) pow3068131987at5 (by decide +kernel)
private lemma pow3068131987at13 : (2 : ZMod 3068131987)^13 = 8192 :=
  bit_odd (p:=3068131987) (g:=2) (e:=6) (x:=64) (z:=8192) pow3068131987at6 (by decide +kernel)
private lemma pow3068131987at15 : (2 : ZMod 3068131987)^15 = 32768 :=
  bit_odd (p:=3068131987) (g:=2) (e:=7) (x:=128) (z:=32768) pow3068131987at7 (by decide +kernel)
private lemma pow3068131987at22 : (2 : ZMod 3068131987)^22 = 4194304 :=
  bit_even (p:=3068131987) (g:=2) (e:=11) (x:=2048) (z:=4194304) pow3068131987at11 (by decide +kernel)
private lemma pow3068131987at27 : (2 : ZMod 3068131987)^27 = 134217728 :=
  bit_odd (p:=3068131987) (g:=2) (e:=13) (x:=8192) (z:=134217728) pow3068131987at13 (by decide +kernel)
private lemma pow3068131987at30 : (2 : ZMod 3068131987)^30 = 1073741824 :=
  bit_even (p:=3068131987) (g:=2) (e:=15) (x:=32768) (z:=1073741824) pow3068131987at15 (by decide +kernel)
private lemma pow3068131987at45 : (2 : ZMod 3068131987)^45 = 2102593903 :=
  bit_odd (p:=3068131987) (g:=2) (e:=22) (x:=4194304) (z:=2102593903) pow3068131987at22 (by decide +kernel)
private lemma pow3068131987at54 : (2 : ZMod 3068131987)^54 = 2681882886 :=
  bit_even (p:=3068131987) (g:=2) (e:=27) (x:=134217728) (z:=2681882886) pow3068131987at27 (by decide +kernel)
private lemma pow3068131987at60 : (2 : ZMod 3068131987)^60 = 2893245419 :=
  bit_even (p:=3068131987) (g:=2) (e:=30) (x:=1073741824) (z:=2893245419) pow3068131987at30 (by decide +kernel)
private lemma pow3068131987at91 : (2 : ZMod 3068131987)^91 = 2922246836 :=
  bit_odd (p:=3068131987) (g:=2) (e:=45) (x:=2102593903) (z:=2922246836) pow3068131987at45 (by decide +kernel)
private lemma pow3068131987at121 : (2 : ZMod 3068131987)^121 = 2634043643 :=
  bit_odd (p:=3068131987) (g:=2) (e:=60) (x:=2893245419) (z:=2634043643) pow3068131987at60 (by decide +kernel)
private lemma pow3068131987at182 : (2 : ZMod 3068131987)^182 = 2374232900 :=
  bit_even (p:=3068131987) (g:=2) (e:=91) (x:=2922246836) (z:=2374232900) pow3068131987at91 (by decide +kernel)
private lemma pow3068131987at243 : (2 : ZMod 3068131987)^243 = 416667181 :=
  bit_odd (p:=3068131987) (g:=2) (e:=121) (x:=2634043643) (z:=416667181) pow3068131987at121 (by decide +kernel)
private lemma pow3068131987at365 : (2 : ZMod 3068131987)^365 = 2143457685 :=
  bit_odd (p:=3068131987) (g:=2) (e:=182) (x:=2374232900) (z:=2143457685) pow3068131987at182 (by decide +kernel)
private lemma pow3068131987at487 : (2 : ZMod 3068131987)^487 = 2177182455 :=
  bit_odd (p:=3068131987) (g:=2) (e:=243) (x:=416667181) (z:=2177182455) pow3068131987at243 (by decide +kernel)
private lemma pow3068131987at731 : (2 : ZMod 3068131987)^731 = 1275608630 :=
  bit_odd (p:=3068131987) (g:=2) (e:=365) (x:=2143457685) (z:=1275608630) pow3068131987at365 (by decide +kernel)
private lemma pow3068131987at975 : (2 : ZMod 3068131987)^975 = 2940099601 :=
  bit_odd (p:=3068131987) (g:=2) (e:=487) (x:=2177182455) (z:=2940099601) pow3068131987at487 (by decide +kernel)
private lemma pow3068131987at1462 : (2 : ZMod 3068131987)^1462 = 2293407678 :=
  bit_even (p:=3068131987) (g:=2) (e:=731) (x:=1275608630) (z:=2293407678) pow3068131987at731 (by decide +kernel)
private lemma pow3068131987at1950 : (2 : ZMod 3068131987)^1950 = 2078120863 :=
  bit_even (p:=3068131987) (g:=2) (e:=975) (x:=2940099601) (z:=2078120863) pow3068131987at975 (by decide +kernel)
private lemma pow3068131987at2925 : (2 : ZMod 3068131987)^2925 = 1180153798 :=
  bit_odd (p:=3068131987) (g:=2) (e:=1462) (x:=2293407678) (z:=1180153798) pow3068131987at1462 (by decide +kernel)
private lemma pow3068131987at3901 : (2 : ZMod 3068131987)^3901 = 256360294 :=
  bit_odd (p:=3068131987) (g:=2) (e:=1950) (x:=2078120863) (z:=256360294) pow3068131987at1950 (by decide +kernel)
private lemma pow3068131987at5851 : (2 : ZMod 3068131987)^5851 = 1570454009 :=
  bit_odd (p:=3068131987) (g:=2) (e:=2925) (x:=1180153798) (z:=1570454009) pow3068131987at2925 (by decide +kernel)
private lemma pow3068131987at7802 : (2 : ZMod 3068131987)^7802 = 1266091571 :=
  bit_even (p:=3068131987) (g:=2) (e:=3901) (x:=256360294) (z:=1266091571) pow3068131987at3901 (by decide +kernel)
private lemma pow3068131987at11703 : (2 : ZMod 3068131987)^11703 = 1593107073 :=
  bit_odd (p:=3068131987) (g:=2) (e:=5851) (x:=1570454009) (z:=1593107073) pow3068131987at5851 (by decide +kernel)
private lemma pow3068131987at15605 : (2 : ZMod 3068131987)^15605 = 17994622 :=
  bit_odd (p:=3068131987) (g:=2) (e:=7802) (x:=1266091571) (z:=17994622) pow3068131987at7802 (by decide +kernel)
private lemma pow3068131987at23407 : (2 : ZMod 3068131987)^23407 = 1765848456 :=
  bit_odd (p:=3068131987) (g:=2) (e:=11703) (x:=1593107073) (z:=1765848456) pow3068131987at11703 (by decide +kernel)
private lemma pow3068131987at31210 : (2 : ZMod 3068131987)^31210 = 1907278878 :=
  bit_even (p:=3068131987) (g:=2) (e:=15605) (x:=17994622) (z:=1907278878) pow3068131987at15605 (by decide +kernel)
private lemma pow3068131987at46815 : (2 : ZMod 3068131987)^46815 = 2948290807 :=
  bit_odd (p:=3068131987) (g:=2) (e:=23407) (x:=1765848456) (z:=2948290807) pow3068131987at23407 (by decide +kernel)
private lemma pow3068131987at62421 : (2 : ZMod 3068131987)^62421 = 2391137460 :=
  bit_odd (p:=3068131987) (g:=2) (e:=31210) (x:=1907278878) (z:=2391137460) pow3068131987at31210 (by decide +kernel)
private lemma pow3068131987at93631 : (2 : ZMod 3068131987)^93631 = 2002874644 :=
  bit_odd (p:=3068131987) (g:=2) (e:=46815) (x:=2948290807) (z:=2002874644) pow3068131987at46815 (by decide +kernel)
private lemma pow3068131987at124842 : (2 : ZMod 3068131987)^124842 = 1844462811 :=
  bit_even (p:=3068131987) (g:=2) (e:=62421) (x:=2391137460) (z:=1844462811) pow3068131987at62421 (by decide +kernel)
private lemma pow3068131987at187263 : (2 : ZMod 3068131987)^187263 = 691187688 :=
  bit_odd (p:=3068131987) (g:=2) (e:=93631) (x:=2002874644) (z:=691187688) pow3068131987at93631 (by decide +kernel)
private lemma pow3068131987at249685 : (2 : ZMod 3068131987)^249685 = 578192573 :=
  bit_odd (p:=3068131987) (g:=2) (e:=124842) (x:=1844462811) (z:=578192573) pow3068131987at124842 (by decide +kernel)
private lemma pow3068131987at374527 : (2 : ZMod 3068131987)^374527 = 1177424143 :=
  bit_odd (p:=3068131987) (g:=2) (e:=187263) (x:=691187688) (z:=1177424143) pow3068131987at187263 (by decide +kernel)
private lemma pow3068131987at499370 : (2 : ZMod 3068131987)^499370 = 1808284991 :=
  bit_even (p:=3068131987) (g:=2) (e:=249685) (x:=578192573) (z:=1808284991) pow3068131987at249685 (by decide +kernel)
private lemma pow3068131987at749055 : (2 : ZMod 3068131987)^749055 = 1996066572 :=
  bit_odd (p:=3068131987) (g:=2) (e:=374527) (x:=1177424143) (z:=1996066572) pow3068131987at374527 (by decide +kernel)
private lemma pow3068131987at998740 : (2 : ZMod 3068131987)^998740 = 997475662 :=
  bit_even (p:=3068131987) (g:=2) (e:=499370) (x:=1808284991) (z:=997475662) pow3068131987at499370 (by decide +kernel)
private lemma pow3068131987at1498111 : (2 : ZMod 3068131987)^1498111 = 1096809493 :=
  bit_odd (p:=3068131987) (g:=2) (e:=749055) (x:=1996066572) (z:=1096809493) pow3068131987at749055 (by decide +kernel)
private lemma pow3068131987at1997481 : (2 : ZMod 3068131987)^1997481 = 1623558638 :=
  bit_odd (p:=3068131987) (g:=2) (e:=998740) (x:=997475662) (z:=1623558638) pow3068131987at998740 (by decide +kernel)
private lemma pow3068131987at2996222 : (2 : ZMod 3068131987)^2996222 = 1450709521 :=
  bit_even (p:=3068131987) (g:=2) (e:=1498111) (x:=1096809493) (z:=1450709521) pow3068131987at1498111 (by decide +kernel)
private lemma pow3068131987at3994963 : (2 : ZMod 3068131987)^3994963 = 1141706153 :=
  bit_odd (p:=3068131987) (g:=2) (e:=1997481) (x:=1623558638) (z:=1141706153) pow3068131987at1997481 (by decide +kernel)
private lemma pow3068131987at5992445 : (2 : ZMod 3068131987)^5992445 = 819749887 :=
  bit_odd (p:=3068131987) (g:=2) (e:=2996222) (x:=1450709521) (z:=819749887) pow3068131987at2996222 (by decide +kernel)
private lemma pow3068131987at7989927 : (2 : ZMod 3068131987)^7989927 = 2646841936 :=
  bit_odd (p:=3068131987) (g:=2) (e:=3994963) (x:=1141706153) (z:=2646841936) pow3068131987at3994963 (by decide +kernel)
private lemma pow3068131987at11984890 : (2 : ZMod 3068131987)^11984890 = 476445009 :=
  bit_even (p:=3068131987) (g:=2) (e:=5992445) (x:=819749887) (z:=476445009) pow3068131987at5992445 (by decide +kernel)
private lemma pow3068131987at15979854 : (2 : ZMod 3068131987)^15979854 = 1751342627 :=
  bit_even (p:=3068131987) (g:=2) (e:=7989927) (x:=2646841936) (z:=1751342627) pow3068131987at7989927 (by decide +kernel)
private lemma pow3068131987at23969781 : (2 : ZMod 3068131987)^23969781 = 1968828911 :=
  bit_odd (p:=3068131987) (g:=2) (e:=11984890) (x:=476445009) (z:=1968828911) pow3068131987at11984890 (by decide +kernel)
private lemma pow3068131987at31959708 : (2 : ZMod 3068131987)^31959708 = 1049264422 :=
  bit_even (p:=3068131987) (g:=2) (e:=15979854) (x:=1751342627) (z:=1049264422) pow3068131987at15979854 (by decide +kernel)
private lemma pow3068131987at47939562 : (2 : ZMod 3068131987)^47939562 = 1292405441 :=
  bit_even (p:=3068131987) (g:=2) (e:=23969781) (x:=1968828911) (z:=1292405441) pow3068131987at23969781 (by decide +kernel)
private lemma pow3068131987at63919416 : (2 : ZMod 3068131987)^63919416 = 1104360459 :=
  bit_even (p:=3068131987) (g:=2) (e:=31959708) (x:=1049264422) (z:=1104360459) pow3068131987at31959708 (by decide +kernel)
private lemma pow3068131987at95879124 : (2 : ZMod 3068131987)^95879124 = 2018184478 :=
  bit_even (p:=3068131987) (g:=2) (e:=47939562) (x:=1292405441) (z:=2018184478) pow3068131987at47939562 (by decide +kernel)
private lemma pow3068131987at127838832 : (2 : ZMod 3068131987)^127838832 = 186627923 :=
  bit_even (p:=3068131987) (g:=2) (e:=63919416) (x:=1104360459) (z:=186627923) pow3068131987at63919416 (by decide +kernel)
private lemma pow3068131987at191758249 : (2 : ZMod 3068131987)^191758249 = 616474467 :=
  bit_odd (p:=3068131987) (g:=2) (e:=95879124) (x:=2018184478) (z:=616474467) pow3068131987at95879124 (by decide +kernel)
private lemma pow3068131987at255677665 : (2 : ZMod 3068131987)^255677665 = 2398752486 :=
  bit_odd (p:=3068131987) (g:=2) (e:=127838832) (x:=186627923) (z:=2398752486) pow3068131987at127838832 (by decide +kernel)
private lemma pow3068131987at383516498 : (2 : ZMod 3068131987)^383516498 = 341275052 :=
  bit_even (p:=3068131987) (g:=2) (e:=191758249) (x:=616474467) (z:=341275052) pow3068131987at191758249 (by decide +kernel)
private lemma pow3068131987at511355331 : (2 : ZMod 3068131987)^511355331 = 1919976850 :=
  bit_odd (p:=3068131987) (g:=2) (e:=255677665) (x:=2398752486) (z:=1919976850) pow3068131987at255677665 (by decide +kernel)
private lemma pow3068131987at767032996 : (2 : ZMod 3068131987)^767032996 = 2293188740 :=
  bit_even (p:=3068131987) (g:=2) (e:=383516498) (x:=341275052) (z:=2293188740) pow3068131987at383516498 (by decide +kernel)
private lemma pow3068131987at1022710662 : (2 : ZMod 3068131987)^1022710662 = 1919976849 :=
  bit_even (p:=3068131987) (g:=2) (e:=511355331) (x:=1919976850) (z:=1919976849) pow3068131987at511355331 (by decide +kernel)
private lemma pow3068131987at1534065993 : (2 : ZMod 3068131987)^1534065993 = 3068131986 :=
  bit_odd (p:=3068131987) (g:=2) (e:=767032996) (x:=2293188740) (z:=3068131986) pow3068131987at767032996 (by decide +kernel)
private lemma pow3068131987at3068131986 : (2 : ZMod 3068131987)^3068131986 = 1 :=
  bit_even (p:=3068131987) (g:=2) (e:=1534065993) (x:=3068131986) (z:=1) pow3068131987at1534065993 (by decide +kernel)

private theorem prime3068131987 : Nat.Prime 3068131987 := by
  refine lucas_primality 3068131987 ((2:ℕ):ZMod 3068131987) pow3068131987at3068131986 (fun q hq hd => ?_)
  have e : 3068131987-1 = ([2^1, 3^3, 56817259^1] : List ℕ).prod := by decide +kernel
  rw [e] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (2:ZMod 3068131987)^1534065993 ≠ 1
    rw [pow3068131987at1534065993]
    decide +kernel
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (2:ZMod 3068131987)^1022710662 ≠ 1
    rw [pow3068131987at1022710662]
    decide +kernel
  · have eq := (Nat.prime_dvd_prime_iff_eq hq prime56817259).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (2:ZMod 3068131987)^54 ≠ 1
    rw [pow3068131987at54]
    decide +kernel

theorem witness3068131987 : Erdos382.LargestPrimeRepeated 9413433889652568153 9413433889652568172 := by
  apply from_square (p := 3068131987) (by decide) (by decide) prime3068131987 (by decide)
  intro n hn q hq hd
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hn
  interval_cases n
  · exact bounded_factors hq hd [3, 7, 59, 173, 2476297, 17734867] (by norm_num) (by decide)
  · exact bounded_factors hq hd [2, 127, 116456227, 318237713] (by norm_num) (by decide)
  · exact bounded_factors hq hd [5, 31, 827, 1206433, 60870611] (by norm_num) (by decide)
  · exact bounded_factors hq hd [2, 2, 3, 8713, 729473, 123421237] (by norm_num) (by decide)
  · exact bounded_factors hq hd [10957, 1874903, 458223767] (by norm_num) (by decide)
  · exact bounded_factors hq hd [2, 89, 9631, 2483233, 2211257] (by norm_num) (by decide)
  · exact bounded_factors hq hd [3, 3, 5689, 48805403, 3767053] (by norm_num) (by decide)
  · exact bounded_factors hq hd [2, 2, 2, 2, 2, 5, 7, 11, 17, 1049, 10753, 3984587] (by norm_num) (by decide)
  · exact bounded_factors hq hd [13721, 520649, 1317702209] (by norm_num) (by decide)
  · exact bounded_factors hq hd [2, 3, 787, 1797181, 1109252141] (by norm_num) (by decide)
  · exact bounded_factors hq hd [29, 167, 859, 67801, 33373699] (by norm_num) (by decide)
  · exact bounded_factors hq hd [2, 2, 2521, 2142521, 435702601] (by norm_num) (by decide)
  · exact bounded_factors hq hd [3, 5, 13, 19, 23, 180023, 613626397] (by norm_num) (by decide)
  · exact bounded_factors hq hd [2, 193, 19501, 843503, 1482577] (by norm_num) (by decide)
  · exact bounded_factors hq hd [7, 313, 1697, 155783, 16251887] (by norm_num) (by decide)
  · exact bounded_factors hq hd [2, 2, 2, 3, 3, 3, 47, 137, 139, 857, 56817259] (by norm_num) (by decide)
  · exact bounded_factors hq hd [3068131987, 3068131987] (by norm_num) (by decide)
  · exact bounded_factors hq hd [2, 5, 397, 1153, 1553, 1324209829] (by norm_num) (by decide)
  · exact bounded_factors hq hd [3, 11, 1091, 3039139, 86031763] (by norm_num) (by decide)
  · exact bounded_factors hq hd [2, 2, 2179, 3571, 135787, 2227321] (by norm_num) (by decide)


private lemma pow170197at1 : (5 : ZMod 170197)^1 = 5 := by simp
private lemma pow170197at2 : (5 : ZMod 170197)^2 = 25 :=
  bit_even (p:=170197) (g:=5) (e:=1) (x:=5) (z:=25) pow170197at1 (by decide +kernel)
private lemma pow170197at3 : (5 : ZMod 170197)^3 = 125 :=
  bit_odd (p:=170197) (g:=5) (e:=1) (x:=5) (z:=125) pow170197at1 (by decide +kernel)
private lemma pow170197at4 : (5 : ZMod 170197)^4 = 625 :=
  bit_even (p:=170197) (g:=5) (e:=2) (x:=25) (z:=625) pow170197at2 (by decide +kernel)
private lemma pow170197at5 : (5 : ZMod 170197)^5 = 3125 :=
  bit_odd (p:=170197) (g:=5) (e:=2) (x:=25) (z:=3125) pow170197at2 (by decide +kernel)
private lemma pow170197at6 : (5 : ZMod 170197)^6 = 15625 :=
  bit_even (p:=170197) (g:=5) (e:=3) (x:=125) (z:=15625) pow170197at3 (by decide +kernel)
private lemma pow170197at9 : (5 : ZMod 170197)^9 = 80958 :=
  bit_odd (p:=170197) (g:=5) (e:=4) (x:=625) (z:=80958) pow170197at4 (by decide +kernel)
private lemma pow170197at10 : (5 : ZMod 170197)^10 = 64396 :=
  bit_even (p:=170197) (g:=5) (e:=5) (x:=3125) (z:=64396) pow170197at5 (by decide +kernel)
private lemma pow170197at12 : (5 : ZMod 170197)^12 = 78127 :=
  bit_even (p:=170197) (g:=5) (e:=6) (x:=15625) (z:=78127) pow170197at6 (by decide +kernel)
private lemma pow170197at13 : (5 : ZMod 170197)^13 = 50241 :=
  bit_odd (p:=170197) (g:=5) (e:=6) (x:=15625) (z:=50241) pow170197at6 (by decide +kernel)
private lemma pow170197at19 : (5 : ZMod 170197)^19 = 67061 :=
  bit_odd (p:=170197) (g:=5) (e:=9) (x:=80958) (z:=67061) pow170197at9 (by decide +kernel)
private lemma pow170197at20 : (5 : ZMod 170197)^20 = 165108 :=
  bit_even (p:=170197) (g:=5) (e:=10) (x:=64396) (z:=165108) pow170197at10 (by decide +kernel)
private lemma pow170197at25 : (5 : ZMod 170197)^25 = 95393 :=
  bit_odd (p:=170197) (g:=5) (e:=12) (x:=78127) (z:=95393) pow170197at12 (by decide +kernel)
private lemma pow170197at27 : (5 : ZMod 170197)^27 = 2067 :=
  bit_odd (p:=170197) (g:=5) (e:=13) (x:=50241) (z:=2067) pow170197at13 (by decide +kernel)
private lemma pow170197at39 : (5 : ZMod 170197)^39 = 141753 :=
  bit_odd (p:=170197) (g:=5) (e:=19) (x:=67061) (z:=141753) pow170197at19 (by decide +kernel)
private lemma pow170197at41 : (5 : ZMod 170197)^41 = 139885 :=
  bit_odd (p:=170197) (g:=5) (e:=20) (x:=165108) (z:=139885) pow170197at20 (by decide +kernel)
private lemma pow170197at51 : (5 : ZMod 170197)^51 = 17841 :=
  bit_odd (p:=170197) (g:=5) (e:=25) (x:=95393) (z:=17841) pow170197at25 (by decide +kernel)
private lemma pow170197at55 : (5 : ZMod 170197)^55 = 87820 :=
  bit_odd (p:=170197) (g:=5) (e:=27) (x:=2067) (z:=87820) pow170197at27 (by decide +kernel)
private lemma pow170197at78 : (5 : ZMod 170197)^78 = 114795 :=
  bit_even (p:=170197) (g:=5) (e:=39) (x:=141753) (z:=114795) pow170197at39 (by decide +kernel)
private lemma pow170197at83 : (5 : ZMod 170197)^83 = 129296 :=
  bit_odd (p:=170197) (g:=5) (e:=41) (x:=139885) (z:=129296) pow170197at41 (by decide +kernel)
private lemma pow170197at102 : (5 : ZMod 170197)^102 = 32891 :=
  bit_even (p:=170197) (g:=5) (e:=51) (x:=17841) (z:=32891) pow170197at51 (by decide +kernel)
private lemma pow170197at110 : (5 : ZMod 170197)^110 = 45542 :=
  bit_even (p:=170197) (g:=5) (e:=55) (x:=87820) (z:=45542) pow170197at55 (by decide +kernel)
private lemma pow170197at156 : (5 : ZMod 170197)^156 = 48906 :=
  bit_even (p:=170197) (g:=5) (e:=78) (x:=114795) (z:=48906) pow170197at78 (by decide +kernel)
private lemma pow170197at166 : (5 : ZMod 170197)^166 = 25488 :=
  bit_even (p:=170197) (g:=5) (e:=83) (x:=129296) (z:=25488) pow170197at83 (by decide +kernel)
private lemma pow170197at204 : (5 : ZMod 170197)^204 = 45749 :=
  bit_even (p:=170197) (g:=5) (e:=102) (x:=32891) (z:=45749) pow170197at102 (by decide +kernel)
private lemma pow170197at221 : (5 : ZMod 170197)^221 = 95413 :=
  bit_odd (p:=170197) (g:=5) (e:=110) (x:=45542) (z:=95413) pow170197at110 (by decide +kernel)
private lemma pow170197at332 : (5 : ZMod 170197)^332 = 166392 :=
  bit_even (p:=170197) (g:=5) (e:=166) (x:=25488) (z:=166392) pow170197at166 (by decide +kernel)
private lemma pow170197at409 : (5 : ZMod 170197)^409 = 122263 :=
  bit_odd (p:=170197) (g:=5) (e:=204) (x:=45749) (z:=122263) pow170197at204 (by decide +kernel)
private lemma pow170197at443 : (5 : ZMod 170197)^443 = 36377 :=
  bit_odd (p:=170197) (g:=5) (e:=221) (x:=95413) (z:=36377) pow170197at221 (by decide +kernel)
private lemma pow170197at664 : (5 : ZMod 170197)^664 = 11280 :=
  bit_even (p:=170197) (g:=5) (e:=332) (x:=166392) (z:=11280) pow170197at332 (by decide +kernel)
private lemma pow170197at818 : (5 : ZMod 170197)^818 = 8856 :=
  bit_even (p:=170197) (g:=5) (e:=409) (x:=122263) (z:=8856) pow170197at409 (by decide +kernel)
private lemma pow170197at886 : (5 : ZMod 170197)^886 = 4454 :=
  bit_even (p:=170197) (g:=5) (e:=443) (x:=36377) (z:=4454) pow170197at443 (by decide +kernel)
private lemma pow170197at1329 : (5 : ZMod 170197)^1329 = 165811 :=
  bit_odd (p:=170197) (g:=5) (e:=664) (x:=11280) (z:=165811) pow170197at664 (by decide +kernel)
private lemma pow170197at1636 : (5 : ZMod 170197)^1636 = 138116 :=
  bit_even (p:=170197) (g:=5) (e:=818) (x:=8856) (z:=138116) pow170197at818 (by decide +kernel)
private lemma pow170197at1772 : (5 : ZMod 170197)^1772 = 95264 :=
  bit_even (p:=170197) (g:=5) (e:=886) (x:=4454) (z:=95264) pow170197at886 (by decide +kernel)
private lemma pow170197at2659 : (5 : ZMod 170197)^2659 = 23675 :=
  bit_odd (p:=170197) (g:=5) (e:=1329) (x:=165811) (z:=23675) pow170197at1329 (by decide +kernel)
private lemma pow170197at3273 : (5 : ZMod 170197)^3273 = 46510 :=
  bit_odd (p:=170197) (g:=5) (e:=1636) (x:=138116) (z:=46510) pow170197at1636 (by decide +kernel)
private lemma pow170197at3545 : (5 : ZMod 170197)^3545 = 96507 :=
  bit_odd (p:=170197) (g:=5) (e:=1772) (x:=95264) (z:=96507) pow170197at1772 (by decide +kernel)
private lemma pow170197at5318 : (5 : ZMod 170197)^5318 = 46904 :=
  bit_even (p:=170197) (g:=5) (e:=2659) (x:=23675) (z:=46904) pow170197at2659 (by decide +kernel)
private lemma pow170197at6546 : (5 : ZMod 170197)^6546 = 146427 :=
  bit_even (p:=170197) (g:=5) (e:=3273) (x:=46510) (z:=146427) pow170197at3273 (by decide +kernel)
private lemma pow170197at7091 : (5 : ZMod 170197)^7091 = 63681 :=
  bit_odd (p:=170197) (g:=5) (e:=3545) (x:=96507) (z:=63681) pow170197at3545 (by decide +kernel)
private lemma pow170197at10637 : (5 : ZMod 170197)^10637 = 93970 :=
  bit_odd (p:=170197) (g:=5) (e:=5318) (x:=46904) (z:=93970) pow170197at5318 (by decide +kernel)
private lemma pow170197at13092 : (5 : ZMod 170197)^13092 = 129057 :=
  bit_even (p:=170197) (g:=5) (e:=6546) (x:=146427) (z:=129057) pow170197at6546 (by decide +kernel)
private lemma pow170197at14183 : (5 : ZMod 170197)^14183 = 99407 :=
  bit_odd (p:=170197) (g:=5) (e:=7091) (x:=63681) (z:=99407) pow170197at7091 (by decide +kernel)
private lemma pow170197at21274 : (5 : ZMod 170197)^21274 = 29949 :=
  bit_even (p:=170197) (g:=5) (e:=10637) (x:=93970) (z:=29949) pow170197at10637 (by decide +kernel)
private lemma pow170197at28366 : (5 : ZMod 170197)^28366 = 113829 :=
  bit_even (p:=170197) (g:=5) (e:=14183) (x:=99407) (z:=113829) pow170197at14183 (by decide +kernel)
private lemma pow170197at42549 : (5 : ZMod 170197)^42549 = 22055 :=
  bit_odd (p:=170197) (g:=5) (e:=21274) (x:=29949) (z:=22055) pow170197at21274 (by decide +kernel)
private lemma pow170197at56732 : (5 : ZMod 170197)^56732 = 113828 :=
  bit_even (p:=170197) (g:=5) (e:=28366) (x:=113829) (z:=113828) pow170197at28366 (by decide +kernel)
private lemma pow170197at85098 : (5 : ZMod 170197)^85098 = 170196 :=
  bit_even (p:=170197) (g:=5) (e:=42549) (x:=22055) (z:=170196) pow170197at42549 (by decide +kernel)
private lemma pow170197at170196 : (5 : ZMod 170197)^170196 = 1 :=
  bit_even (p:=170197) (g:=5) (e:=85098) (x:=170196) (z:=1) pow170197at85098 (by decide +kernel)

private theorem prime170197 : Nat.Prime 170197 := by
  refine lucas_primality 170197 ((5:ℕ):ZMod 170197) pow170197at170196 (fun q hq hd => ?_)
  have e : 170197-1 = ([2^2, 3^1, 13^1, 1091^1] : List ℕ).prod := by decide +kernel
  rw [e] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (5:ZMod 170197)^85098 ≠ 1
    rw [pow170197at85098]
    decide +kernel
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (5:ZMod 170197)^56732 ≠ 1
    rw [pow170197at56732]
    decide +kernel
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (5:ZMod 170197)^13092 ≠ 1
    rw [pow170197at13092]
    decide +kernel
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1091)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (5:ZMod 170197)^156 ≠ 1
    rw [pow170197at156]
    decide +kernel

private lemma pow3752843851at1 : (3 : ZMod 3752843851)^1 = 3 := by simp
private lemma pow3752843851at2 : (3 : ZMod 3752843851)^2 = 9 :=
  bit_even (p:=3752843851) (g:=3) (e:=1) (x:=3) (z:=9) pow3752843851at1 (by decide +kernel)
private lemma pow3752843851at3 : (3 : ZMod 3752843851)^3 = 27 :=
  bit_odd (p:=3752843851) (g:=3) (e:=1) (x:=3) (z:=27) pow3752843851at1 (by decide +kernel)
private lemma pow3752843851at4 : (3 : ZMod 3752843851)^4 = 81 :=
  bit_even (p:=3752843851) (g:=3) (e:=2) (x:=9) (z:=81) pow3752843851at2 (by decide +kernel)
private lemma pow3752843851at5 : (3 : ZMod 3752843851)^5 = 243 :=
  bit_odd (p:=3752843851) (g:=3) (e:=2) (x:=9) (z:=243) pow3752843851at2 (by decide +kernel)
private lemma pow3752843851at6 : (3 : ZMod 3752843851)^6 = 729 :=
  bit_even (p:=3752843851) (g:=3) (e:=3) (x:=27) (z:=729) pow3752843851at3 (by decide +kernel)
private lemma pow3752843851at7 : (3 : ZMod 3752843851)^7 = 2187 :=
  bit_odd (p:=3752843851) (g:=3) (e:=3) (x:=27) (z:=2187) pow3752843851at3 (by decide +kernel)
private lemma pow3752843851at9 : (3 : ZMod 3752843851)^9 = 19683 :=
  bit_odd (p:=3752843851) (g:=3) (e:=4) (x:=81) (z:=19683) pow3752843851at4 (by decide +kernel)
private lemma pow3752843851at10 : (3 : ZMod 3752843851)^10 = 59049 :=
  bit_even (p:=3752843851) (g:=3) (e:=5) (x:=243) (z:=59049) pow3752843851at5 (by decide +kernel)
private lemma pow3752843851at11 : (3 : ZMod 3752843851)^11 = 177147 :=
  bit_odd (p:=3752843851) (g:=3) (e:=5) (x:=243) (z:=177147) pow3752843851at5 (by decide +kernel)
private lemma pow3752843851at13 : (3 : ZMod 3752843851)^13 = 1594323 :=
  bit_odd (p:=3752843851) (g:=3) (e:=6) (x:=729) (z:=1594323) pow3752843851at6 (by decide +kernel)
private lemma pow3752843851at15 : (3 : ZMod 3752843851)^15 = 14348907 :=
  bit_odd (p:=3752843851) (g:=3) (e:=7) (x:=2187) (z:=14348907) pow3752843851at7 (by decide +kernel)
private lemma pow3752843851at18 : (3 : ZMod 3752843851)^18 = 387420489 :=
  bit_even (p:=3752843851) (g:=3) (e:=9) (x:=19683) (z:=387420489) pow3752843851at9 (by decide +kernel)
private lemma pow3752843851at21 : (3 : ZMod 3752843851)^21 = 2954665501 :=
  bit_odd (p:=3752843851) (g:=3) (e:=10) (x:=59049) (z:=2954665501) pow3752843851at10 (by decide +kernel)
private lemma pow3752843851at22 : (3 : ZMod 3752843851)^22 = 1358308801 :=
  bit_even (p:=3752843851) (g:=3) (e:=11) (x:=177147) (z:=1358308801) pow3752843851at11 (by decide +kernel)
private lemma pow3752843851at27 : (3 : ZMod 3752843851)^27 = 3571623606 :=
  bit_odd (p:=3752843851) (g:=3) (e:=13) (x:=1594323) (z:=3571623606) pow3752843851at13 (by decide +kernel)
private lemma pow3752843851at31 : (3 : ZMod 3752843851)^31 = 332535559 :=
  bit_odd (p:=3752843851) (g:=3) (e:=15) (x:=14348907) (z:=332535559) pow3752843851at15 (by decide +kernel)
private lemma pow3752843851at37 : (3 : ZMod 3752843851)^37 = 2236416047 :=
  bit_odd (p:=3752843851) (g:=3) (e:=18) (x:=387420489) (z:=2236416047) pow3752843851at18 (by decide +kernel)
private lemma pow3752843851at43 : (3 : ZMod 3752843851)^43 = 1613066929 :=
  bit_odd (p:=3752843851) (g:=3) (e:=21) (x:=2954665501) (z:=1613066929) pow3752843851at21 (by decide +kernel)
private lemma pow3752843851at44 : (3 : ZMod 3752843851)^44 = 1086356936 :=
  bit_even (p:=3752843851) (g:=3) (e:=22) (x:=1358308801) (z:=1086356936) pow3752843851at22 (by decide +kernel)
private lemma pow3752843851at55 : (3 : ZMod 3752843851)^55 = 2792306163 :=
  bit_odd (p:=3752843851) (g:=3) (e:=27) (x:=3571623606) (z:=2792306163) pow3752843851at27 (by decide +kernel)
private lemma pow3752843851at63 : (3 : ZMod 3752843851)^63 = 2689898712 :=
  bit_odd (p:=3752843851) (g:=3) (e:=31) (x:=332535559) (z:=2689898712) pow3752843851at31 (by decide +kernel)
private lemma pow3752843851at74 : (3 : ZMod 3752843851)^74 = 1397685492 :=
  bit_even (p:=3752843851) (g:=3) (e:=37) (x:=2236416047) (z:=1397685492) pow3752843851at37 (by decide +kernel)
private lemma pow3752843851at86 : (3 : ZMod 3752843851)^86 = 2003500946 :=
  bit_even (p:=3752843851) (g:=3) (e:=43) (x:=1613066929) (z:=2003500946) pow3752843851at43 (by decide +kernel)
private lemma pow3752843851at89 : (3 : ZMod 3752843851)^89 = 1554711628 :=
  bit_odd (p:=3752843851) (g:=3) (e:=44) (x:=1086356936) (z:=1554711628) pow3752843851at44 (by decide +kernel)
private lemma pow3752843851at111 : (3 : ZMod 3752843851)^111 = 3270336189 :=
  bit_odd (p:=3752843851) (g:=3) (e:=55) (x:=2792306163) (z:=3270336189) pow3752843851at55 (by decide +kernel)
private lemma pow3752843851at127 : (3 : ZMod 3752843851)^127 = 533108917 :=
  bit_odd (p:=3752843851) (g:=3) (e:=63) (x:=2689898712) (z:=533108917) pow3752843851at63 (by decide +kernel)
private lemma pow3752843851at149 : (3 : ZMod 3752843851)^149 = 1199316437 :=
  bit_odd (p:=3752843851) (g:=3) (e:=74) (x:=1397685492) (z:=1199316437) pow3752843851at74 (by decide +kernel)
private lemma pow3752843851at172 : (3 : ZMod 3752843851)^172 = 2102112776 :=
  bit_even (p:=3752843851) (g:=3) (e:=86) (x:=2003500946) (z:=2102112776) pow3752843851at86 (by decide +kernel)
private lemma pow3752843851at178 : (3 : ZMod 3752843851)^178 = 1279922496 :=
  bit_even (p:=3752843851) (g:=3) (e:=89) (x:=1554711628) (z:=1279922496) pow3752843851at89 (by decide +kernel)
private lemma pow3752843851at223 : (3 : ZMod 3752843851)^223 = 3193531356 :=
  bit_odd (p:=3752843851) (g:=3) (e:=111) (x:=3270336189) (z:=3193531356) pow3752843851at111 (by decide +kernel)
private lemma pow3752843851at255 : (3 : ZMod 3752843851)^255 = 2527116867 :=
  bit_odd (p:=3752843851) (g:=3) (e:=127) (x:=533108917) (z:=2527116867) pow3752843851at127 (by decide +kernel)
private lemma pow3752843851at298 : (3 : ZMod 3752843851)^298 = 137716883 :=
  bit_even (p:=3752843851) (g:=3) (e:=149) (x:=1199316437) (z:=137716883) pow3752843851at149 (by decide +kernel)
private lemma pow3752843851at344 : (3 : ZMod 3752843851)^344 = 2098777977 :=
  bit_even (p:=3752843851) (g:=3) (e:=172) (x:=2102112776) (z:=2098777977) pow3752843851at172 (by decide +kernel)
private lemma pow3752843851at357 : (3 : ZMod 3752843851)^357 = 601976696 :=
  bit_odd (p:=3752843851) (g:=3) (e:=178) (x:=1279922496) (z:=601976696) pow3752843851at178 (by decide +kernel)
private lemma pow3752843851at447 : (3 : ZMod 3752843851)^447 = 3429765249 :=
  bit_odd (p:=3752843851) (g:=3) (e:=223) (x:=3193531356) (z:=3429765249) pow3752843851at223 (by decide +kernel)
private lemma pow3752843851at511 : (3 : ZMod 3752843851)^511 = 2854774609 :=
  bit_odd (p:=3752843851) (g:=3) (e:=255) (x:=2527116867) (z:=2854774609) pow3752843851at255 (by decide +kernel)
private lemma pow3752843851at596 : (3 : ZMod 3752843851)^596 = 1498400588 :=
  bit_even (p:=3752843851) (g:=3) (e:=298) (x:=137716883) (z:=1498400588) pow3752843851at298 (by decide +kernel)
private lemma pow3752843851at689 : (3 : ZMod 3752843851)^689 = 1438178747 :=
  bit_odd (p:=3752843851) (g:=3) (e:=344) (x:=2098777977) (z:=1438178747) pow3752843851at344 (by decide +kernel)
private lemma pow3752843851at715 : (3 : ZMod 3752843851)^715 = 1527784827 :=
  bit_odd (p:=3752843851) (g:=3) (e:=357) (x:=601976696) (z:=1527784827) pow3752843851at357 (by decide +kernel)
private lemma pow3752843851at894 : (3 : ZMod 3752843851)^894 = 574984288 :=
  bit_even (p:=3752843851) (g:=3) (e:=447) (x:=3429765249) (z:=574984288) pow3752843851at447 (by decide +kernel)
private lemma pow3752843851at1022 : (3 : ZMod 3752843851)^1022 = 353230814 :=
  bit_even (p:=3752843851) (g:=3) (e:=511) (x:=2854774609) (z:=353230814) pow3752843851at511 (by decide +kernel)
private lemma pow3752843851at1192 : (3 : ZMod 3752843851)^1192 = 1132795794 :=
  bit_even (p:=3752843851) (g:=3) (e:=596) (x:=1498400588) (z:=1132795794) pow3752843851at596 (by decide +kernel)
private lemma pow3752843851at1378 : (3 : ZMod 3752843851)^1378 = 1349551213 :=
  bit_even (p:=3752843851) (g:=3) (e:=689) (x:=1438178747) (z:=1349551213) pow3752843851at689 (by decide +kernel)
private lemma pow3752843851at1431 : (3 : ZMod 3752843851)^1431 = 589506819 :=
  bit_odd (p:=3752843851) (g:=3) (e:=715) (x:=1527784827) (z:=589506819) pow3752843851at715 (by decide +kernel)
private lemma pow3752843851at1789 : (3 : ZMod 3752843851)^1789 = 3084959861 :=
  bit_odd (p:=3752843851) (g:=3) (e:=894) (x:=574984288) (z:=3084959861) pow3752843851at894 (by decide +kernel)
private lemma pow3752843851at2045 : (3 : ZMod 3752843851)^2045 = 87556722 :=
  bit_odd (p:=3752843851) (g:=3) (e:=1022) (x:=353230814) (z:=87556722) pow3752843851at1022 (by decide +kernel)
private lemma pow3752843851at2385 : (3 : ZMod 3752843851)^2385 = 1483656188 :=
  bit_odd (p:=3752843851) (g:=3) (e:=1192) (x:=1132795794) (z:=1483656188) pow3752843851at1192 (by decide +kernel)
private lemma pow3752843851at2756 : (3 : ZMod 3752843851)^2756 = 343323681 :=
  bit_even (p:=3752843851) (g:=3) (e:=1378) (x:=1349551213) (z:=343323681) pow3752843851at1378 (by decide +kernel)
private lemma pow3752843851at2863 : (3 : ZMod 3752843851)^2863 = 884421727 :=
  bit_odd (p:=3752843851) (g:=3) (e:=1431) (x:=589506819) (z:=884421727) pow3752843851at1431 (by decide +kernel)
private lemma pow3752843851at3578 : (3 : ZMod 3752843851)^3578 = 3171142351 :=
  bit_even (p:=3752843851) (g:=3) (e:=1789) (x:=3084959861) (z:=3171142351) pow3752843851at1789 (by decide +kernel)
private lemma pow3752843851at4090 : (3 : ZMod 3752843851)^4090 = 1498097269 :=
  bit_even (p:=3752843851) (g:=3) (e:=2045) (x:=87556722) (z:=1498097269) pow3752843851at2045 (by decide +kernel)
private lemma pow3752843851at4771 : (3 : ZMod 3752843851)^4771 = 2264354187 :=
  bit_odd (p:=3752843851) (g:=3) (e:=2385) (x:=1483656188) (z:=2264354187) pow3752843851at2385 (by decide +kernel)
private lemma pow3752843851at5512 : (3 : ZMod 3752843851)^5512 = 2628226324 :=
  bit_even (p:=3752843851) (g:=3) (e:=2756) (x:=343323681) (z:=2628226324) pow3752843851at2756 (by decide +kernel)
private lemma pow3752843851at5726 : (3 : ZMod 3752843851)^5726 = 3694919300 :=
  bit_even (p:=3752843851) (g:=3) (e:=2863) (x:=884421727) (z:=3694919300) pow3752843851at2863 (by decide +kernel)
private lemma pow3752843851at7157 : (3 : ZMod 3752843851)^7157 = 1991823926 :=
  bit_odd (p:=3752843851) (g:=3) (e:=3578) (x:=3171142351) (z:=1991823926) pow3752843851at3578 (by decide +kernel)
private lemma pow3752843851at8180 : (3 : ZMod 3752843851)^8180 = 145894399 :=
  bit_even (p:=3752843851) (g:=3) (e:=4090) (x:=1498097269) (z:=145894399) pow3752843851at4090 (by decide +kernel)
private lemma pow3752843851at9543 : (3 : ZMod 3752843851)^9543 = 616652115 :=
  bit_odd (p:=3752843851) (g:=3) (e:=4771) (x:=2264354187) (z:=616652115) pow3752843851at4771 (by decide +kernel)
private lemma pow3752843851at11025 : (3 : ZMod 3752843851)^11025 = 1224405608 :=
  bit_odd (p:=3752843851) (g:=3) (e:=5512) (x:=2628226324) (z:=1224405608) pow3752843851at5512 (by decide +kernel)
private lemma pow3752843851at11452 : (3 : ZMod 3752843851)^11452 = 1046501945 :=
  bit_even (p:=3752843851) (g:=3) (e:=5726) (x:=3694919300) (z:=1046501945) pow3752843851at5726 (by decide +kernel)
private lemma pow3752843851at14315 : (3 : ZMod 3752843851)^14315 = 2266840465 :=
  bit_odd (p:=3752843851) (g:=3) (e:=7157) (x:=1991823926) (z:=2266840465) pow3752843851at7157 (by decide +kernel)
private lemma pow3752843851at16361 : (3 : ZMod 3752843851)^16361 = 3182799767 :=
  bit_odd (p:=3752843851) (g:=3) (e:=8180) (x:=145894399) (z:=3182799767) pow3752843851at8180 (by decide +kernel)
private lemma pow3752843851at19087 : (3 : ZMod 3752843851)^19087 = 1539583335 :=
  bit_odd (p:=3752843851) (g:=3) (e:=9543) (x:=616652115) (z:=1539583335) pow3752843851at9543 (by decide +kernel)
private lemma pow3752843851at22050 : (3 : ZMod 3752843851)^22050 = 1664263886 :=
  bit_even (p:=3752843851) (g:=3) (e:=11025) (x:=1224405608) (z:=1664263886) pow3752843851at11025 (by decide +kernel)
private lemma pow3752843851at22905 : (3 : ZMod 3752843851)^22905 = 2641310190 :=
  bit_odd (p:=3752843851) (g:=3) (e:=11452) (x:=1046501945) (z:=2641310190) pow3752843851at11452 (by decide +kernel)
private lemma pow3752843851at28631 : (3 : ZMod 3752843851)^28631 = 643082765 :=
  bit_odd (p:=3752843851) (g:=3) (e:=14315) (x:=2266840465) (z:=643082765) pow3752843851at14315 (by decide +kernel)
private lemma pow3752843851at32722 : (3 : ZMod 3752843851)^32722 = 1330943869 :=
  bit_even (p:=3752843851) (g:=3) (e:=16361) (x:=3182799767) (z:=1330943869) pow3752843851at16361 (by decide +kernel)
private lemma pow3752843851at38175 : (3 : ZMod 3752843851)^38175 = 2868260453 :=
  bit_odd (p:=3752843851) (g:=3) (e:=19087) (x:=1539583335) (z:=2868260453) pow3752843851at19087 (by decide +kernel)
private lemma pow3752843851at45811 : (3 : ZMod 3752843851)^45811 = 216615699 :=
  bit_odd (p:=3752843851) (g:=3) (e:=22905) (x:=2641310190) (z:=216615699) pow3752843851at22905 (by decide +kernel)
private lemma pow3752843851at57263 : (3 : ZMod 3752843851)^57263 = 102208780 :=
  bit_odd (p:=3752843851) (g:=3) (e:=28631) (x:=643082765) (z:=102208780) pow3752843851at28631 (by decide +kernel)
private lemma pow3752843851at65444 : (3 : ZMod 3752843851)^65444 = 3506355850 :=
  bit_even (p:=3752843851) (g:=3) (e:=32722) (x:=1330943869) (z:=3506355850) pow3752843851at32722 (by decide +kernel)
private lemma pow3752843851at76351 : (3 : ZMod 3752843851)^76351 = 136326948 :=
  bit_odd (p:=3752843851) (g:=3) (e:=38175) (x:=2868260453) (z:=136326948) pow3752843851at38175 (by decide +kernel)
private lemma pow3752843851at91622 : (3 : ZMod 3752843851)^91622 = 2716159504 :=
  bit_even (p:=3752843851) (g:=3) (e:=45811) (x:=216615699) (z:=2716159504) pow3752843851at45811 (by decide +kernel)
private lemma pow3752843851at114527 : (3 : ZMod 3752843851)^114527 = 2701504326 :=
  bit_odd (p:=3752843851) (g:=3) (e:=57263) (x:=102208780) (z:=2701504326) pow3752843851at57263 (by decide +kernel)
private lemma pow3752843851at130888 : (3 : ZMod 3752843851)^130888 = 3114314240 :=
  bit_even (p:=3752843851) (g:=3) (e:=65444) (x:=3506355850) (z:=3114314240) pow3752843851at65444 (by decide +kernel)
private lemma pow3752843851at152703 : (3 : ZMod 3752843851)^152703 = 2335513650 :=
  bit_odd (p:=3752843851) (g:=3) (e:=76351) (x:=136326948) (z:=2335513650) pow3752843851at76351 (by decide +kernel)
private lemma pow3752843851at183244 : (3 : ZMod 3752843851)^183244 = 3452640218 :=
  bit_even (p:=3752843851) (g:=3) (e:=91622) (x:=2716159504) (z:=3452640218) pow3752843851at91622 (by decide +kernel)
private lemma pow3752843851at229055 : (3 : ZMod 3752843851)^229055 = 598543711 :=
  bit_odd (p:=3752843851) (g:=3) (e:=114527) (x:=2701504326) (z:=598543711) pow3752843851at114527 (by decide +kernel)
private lemma pow3752843851at261777 : (3 : ZMod 3752843851)^261777 = 2952960934 :=
  bit_odd (p:=3752843851) (g:=3) (e:=130888) (x:=3114314240) (z:=2952960934) pow3752843851at130888 (by decide +kernel)
private lemma pow3752843851at305407 : (3 : ZMod 3752843851)^305407 = 304047891 :=
  bit_odd (p:=3752843851) (g:=3) (e:=152703) (x:=2335513650) (z:=304047891) pow3752843851at152703 (by decide +kernel)
private lemma pow3752843851at366488 : (3 : ZMod 3752843851)^366488 = 2947821309 :=
  bit_even (p:=3752843851) (g:=3) (e:=183244) (x:=3452640218) (z:=2947821309) pow3752843851at183244 (by decide +kernel)
private lemma pow3752843851at458110 : (3 : ZMod 3752843851)^458110 = 1324161063 :=
  bit_even (p:=3752843851) (g:=3) (e:=229055) (x:=598543711) (z:=1324161063) pow3752843851at229055 (by decide +kernel)
private lemma pow3752843851at523555 : (3 : ZMod 3752843851)^523555 = 231597195 :=
  bit_odd (p:=3752843851) (g:=3) (e:=261777) (x:=2952960934) (z:=231597195) pow3752843851at261777 (by decide +kernel)
private lemma pow3752843851at610814 : (3 : ZMod 3752843851)^610814 = 191673180 :=
  bit_even (p:=3752843851) (g:=3) (e:=305407) (x:=304047891) (z:=191673180) pow3752843851at305407 (by decide +kernel)
private lemma pow3752843851at732977 : (3 : ZMod 3752843851)^732977 = 1102909281 :=
  bit_odd (p:=3752843851) (g:=3) (e:=366488) (x:=2947821309) (z:=1102909281) pow3752843851at366488 (by decide +kernel)
private lemma pow3752843851at916221 : (3 : ZMod 3752843851)^916221 = 293492953 :=
  bit_odd (p:=3752843851) (g:=3) (e:=458110) (x:=1324161063) (z:=293492953) pow3752843851at458110 (by decide +kernel)
private lemma pow3752843851at1047110 : (3 : ZMod 3752843851)^1047110 = 2690520095 :=
  bit_even (p:=3752843851) (g:=3) (e:=523555) (x:=231597195) (z:=2690520095) pow3752843851at523555 (by decide +kernel)
private lemma pow3752843851at1221628 : (3 : ZMod 3752843851)^1221628 = 443881562 :=
  bit_even (p:=3752843851) (g:=3) (e:=610814) (x:=191673180) (z:=443881562) pow3752843851at610814 (by decide +kernel)
private lemma pow3752843851at1465954 : (3 : ZMod 3752843851)^1465954 = 2492755167 :=
  bit_even (p:=3752843851) (g:=3) (e:=732977) (x:=1102909281) (z:=2492755167) pow3752843851at732977 (by decide +kernel)
private lemma pow3752843851at1832443 : (3 : ZMod 3752843851)^1832443 = 1469139006 :=
  bit_odd (p:=3752843851) (g:=3) (e:=916221) (x:=293492953) (z:=1469139006) pow3752843851at916221 (by decide +kernel)
private lemma pow3752843851at2094220 : (3 : ZMod 3752843851)^2094220 = 3704764733 :=
  bit_even (p:=3752843851) (g:=3) (e:=1047110) (x:=2690520095) (z:=3704764733) pow3752843851at1047110 (by decide +kernel)
private lemma pow3752843851at2443257 : (3 : ZMod 3752843851)^2443257 = 603370355 :=
  bit_odd (p:=3752843851) (g:=3) (e:=1221628) (x:=443881562) (z:=603370355) pow3752843851at1221628 (by decide +kernel)
private lemma pow3752843851at2931909 : (3 : ZMod 3752843851)^2931909 = 1591294709 :=
  bit_odd (p:=3752843851) (g:=3) (e:=1465954) (x:=2492755167) (z:=1591294709) pow3752843851at1465954 (by decide +kernel)
private lemma pow3752843851at3664886 : (3 : ZMod 3752843851)^3664886 = 1453480463 :=
  bit_even (p:=3752843851) (g:=3) (e:=1832443) (x:=1469139006) (z:=1453480463) pow3752843851at1832443 (by decide +kernel)
private lemma pow3752843851at4188441 : (3 : ZMod 3752843851)^4188441 = 3420431743 :=
  bit_odd (p:=3752843851) (g:=3) (e:=2094220) (x:=3704764733) (z:=3420431743) pow3752843851at2094220 (by decide +kernel)
private lemma pow3752843851at4886515 : (3 : ZMod 3752843851)^4886515 = 942655198 :=
  bit_odd (p:=3752843851) (g:=3) (e:=2443257) (x:=603370355) (z:=942655198) pow3752843851at2443257 (by decide +kernel)
private lemma pow3752843851at5863818 : (3 : ZMod 3752843851)^5863818 = 680450872 :=
  bit_even (p:=3752843851) (g:=3) (e:=2931909) (x:=1591294709) (z:=680450872) pow3752843851at2931909 (by decide +kernel)
private lemma pow3752843851at7329773 : (3 : ZMod 3752843851)^7329773 = 1789133914 :=
  bit_odd (p:=3752843851) (g:=3) (e:=3664886) (x:=1453480463) (z:=1789133914) pow3752843851at3664886 (by decide +kernel)
private lemma pow3752843851at8376883 : (3 : ZMod 3752843851)^8376883 = 2692928732 :=
  bit_odd (p:=3752843851) (g:=3) (e:=4188441) (x:=3420431743) (z:=2692928732) pow3752843851at4188441 (by decide +kernel)
private lemma pow3752843851at9773030 : (3 : ZMod 3752843851)^9773030 = 1182533233 :=
  bit_even (p:=3752843851) (g:=3) (e:=4886515) (x:=942655198) (z:=1182533233) pow3752843851at4886515 (by decide +kernel)
private lemma pow3752843851at11727637 : (3 : ZMod 3752843851)^11727637 = 1742017983 :=
  bit_odd (p:=3752843851) (g:=3) (e:=5863818) (x:=680450872) (z:=1742017983) pow3752843851at5863818 (by decide +kernel)
private lemma pow3752843851at14659546 : (3 : ZMod 3752843851)^14659546 = 1672717749 :=
  bit_even (p:=3752843851) (g:=3) (e:=7329773) (x:=1789133914) (z:=1672717749) pow3752843851at7329773 (by decide +kernel)
private lemma pow3752843851at16753767 : (3 : ZMod 3752843851)^16753767 = 1350235185 :=
  bit_odd (p:=3752843851) (g:=3) (e:=8376883) (x:=2692928732) (z:=1350235185) pow3752843851at8376883 (by decide +kernel)
private lemma pow3752843851at19546061 : (3 : ZMod 3752843851)^19546061 = 29829280 :=
  bit_odd (p:=3752843851) (g:=3) (e:=9773030) (x:=1182533233) (z:=29829280) pow3752843851at9773030 (by decide +kernel)
private lemma pow3752843851at23455274 : (3 : ZMod 3752843851)^23455274 = 1741337941 :=
  bit_even (p:=3752843851) (g:=3) (e:=11727637) (x:=1742017983) (z:=1741337941) pow3752843851at11727637 (by decide +kernel)
private lemma pow3752843851at29319092 : (3 : ZMod 3752843851)^29319092 = 2853366863 :=
  bit_even (p:=3752843851) (g:=3) (e:=14659546) (x:=1672717749) (z:=2853366863) pow3752843851at14659546 (by decide +kernel)
private lemma pow3752843851at33507534 : (3 : ZMod 3752843851)^33507534 = 3087183540 :=
  bit_even (p:=3752843851) (g:=3) (e:=16753767) (x:=1350235185) (z:=3087183540) pow3752843851at16753767 (by decide +kernel)
private lemma pow3752843851at39092123 : (3 : ZMod 3752843851)^39092123 = 1286021261 :=
  bit_odd (p:=3752843851) (g:=3) (e:=19546061) (x:=29829280) (z:=1286021261) pow3752843851at19546061 (by decide +kernel)
private lemma pow3752843851at46910548 : (3 : ZMod 3752843851)^46910548 = 2226414992 :=
  bit_even (p:=3752843851) (g:=3) (e:=23455274) (x:=1741337941) (z:=2226414992) pow3752843851at23455274 (by decide +kernel)
private lemma pow3752843851at58638185 : (3 : ZMod 3752843851)^58638185 = 151082875 :=
  bit_odd (p:=3752843851) (g:=3) (e:=29319092) (x:=2853366863) (z:=151082875) pow3752843851at29319092 (by decide +kernel)
private lemma pow3752843851at67015068 : (3 : ZMod 3752843851)^67015068 = 2080652089 :=
  bit_even (p:=3752843851) (g:=3) (e:=33507534) (x:=3087183540) (z:=2080652089) pow3752843851at33507534 (by decide +kernel)
private lemma pow3752843851at78184246 : (3 : ZMod 3752843851)^78184246 = 774854226 :=
  bit_even (p:=3752843851) (g:=3) (e:=39092123) (x:=1286021261) (z:=774854226) pow3752843851at39092123 (by decide +kernel)
private lemma pow3752843851at93821096 : (3 : ZMod 3752843851)^93821096 = 1229300616 :=
  bit_even (p:=3752843851) (g:=3) (e:=46910548) (x:=2226414992) (z:=1229300616) pow3752843851at46910548 (by decide +kernel)
private lemma pow3752843851at117276370 : (3 : ZMod 3752843851)^117276370 = 378012795 :=
  bit_even (p:=3752843851) (g:=3) (e:=58638185) (x:=151082875) (z:=378012795) pow3752843851at58638185 (by decide +kernel)
private lemma pow3752843851at134030137 : (3 : ZMod 3752843851)^134030137 = 2744794703 :=
  bit_odd (p:=3752843851) (g:=3) (e:=67015068) (x:=2080652089) (z:=2744794703) pow3752843851at67015068 (by decide +kernel)
private lemma pow3752843851at156368493 : (3 : ZMod 3752843851)^156368493 = 852881650 :=
  bit_odd (p:=3752843851) (g:=3) (e:=78184246) (x:=774854226) (z:=852881650) pow3752843851at78184246 (by decide +kernel)
private lemma pow3752843851at187642192 : (3 : ZMod 3752843851)^187642192 = 313613645 :=
  bit_even (p:=3752843851) (g:=3) (e:=93821096) (x:=1229300616) (z:=313613645) pow3752843851at93821096 (by decide +kernel)
private lemma pow3752843851at234552740 : (3 : ZMod 3752843851)^234552740 = 417275521 :=
  bit_even (p:=3752843851) (g:=3) (e:=117276370) (x:=378012795) (z:=417275521) pow3752843851at117276370 (by decide +kernel)
private lemma pow3752843851at268060275 : (3 : ZMod 3752843851)^268060275 = 3118069272 :=
  bit_odd (p:=3752843851) (g:=3) (e:=134030137) (x:=2744794703) (z:=3118069272) pow3752843851at134030137 (by decide +kernel)
private lemma pow3752843851at312736987 : (3 : ZMod 3752843851)^312736987 = 840461588 :=
  bit_odd (p:=3752843851) (g:=3) (e:=156368493) (x:=852881650) (z:=840461588) pow3752843851at156368493 (by decide +kernel)
private lemma pow3752843851at375284385 : (3 : ZMod 3752843851)^375284385 = 3605897236 :=
  bit_odd (p:=3752843851) (g:=3) (e:=187642192) (x:=313613645) (z:=3605897236) pow3752843851at187642192 (by decide +kernel)
private lemma pow3752843851at469105481 : (3 : ZMod 3752843851)^469105481 = 1987696591 :=
  bit_odd (p:=3752843851) (g:=3) (e:=234552740) (x:=417275521) (z:=1987696591) pow3752843851at234552740 (by decide +kernel)
private lemma pow3752843851at536120550 : (3 : ZMod 3752843851)^536120550 = 1204023278 :=
  bit_even (p:=3752843851) (g:=3) (e:=268060275) (x:=3118069272) (z:=1204023278) pow3752843851at268060275 (by decide +kernel)
private lemma pow3752843851at625473975 : (3 : ZMod 3752843851)^625473975 = 2521384763 :=
  bit_odd (p:=3752843851) (g:=3) (e:=312736987) (x:=840461588) (z:=2521384763) pow3752843851at312736987 (by decide +kernel)
private lemma pow3752843851at750568770 : (3 : ZMod 3752843851)^750568770 = 3315038024 :=
  bit_even (p:=3752843851) (g:=3) (e:=375284385) (x:=3605897236) (z:=3315038024) pow3752843851at375284385 (by decide +kernel)
private lemma pow3752843851at938210962 : (3 : ZMod 3752843851)^938210962 = 1680923175 :=
  bit_even (p:=3752843851) (g:=3) (e:=469105481) (x:=1987696591) (z:=1680923175) pow3752843851at469105481 (by decide +kernel)
private lemma pow3752843851at1250947950 : (3 : ZMod 3752843851)^1250947950 = 2521384762 :=
  bit_even (p:=3752843851) (g:=3) (e:=625473975) (x:=2521384763) (z:=2521384762) pow3752843851at625473975 (by decide +kernel)
private lemma pow3752843851at1876421925 : (3 : ZMod 3752843851)^1876421925 = 3752843850 :=
  bit_odd (p:=3752843851) (g:=3) (e:=938210962) (x:=1680923175) (z:=3752843850) pow3752843851at938210962 (by decide +kernel)
private lemma pow3752843851at3752843850 : (3 : ZMod 3752843851)^3752843850 = 1 :=
  bit_even (p:=3752843851) (g:=3) (e:=1876421925) (x:=3752843850) (z:=1) pow3752843851at1876421925 (by decide +kernel)

private theorem prime3752843851 : Nat.Prime 3752843851 := by
  refine lucas_primality 3752843851 ((3:ℕ):ZMod 3752843851) pow3752843851at3752843850 (fun q hq hd => ?_)
  have e : 3752843851-1 = ([2^1, 3^2, 5^2, 7^2, 170197^1] : List ℕ).prod := by decide +kernel
  rw [e] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3:ZMod 3752843851)^1876421925 ≠ 1
    rw [pow3752843851at1876421925]
    decide +kernel
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3:ZMod 3752843851)^1250947950 ≠ 1
    rw [pow3752843851at1250947950]
    decide +kernel
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3:ZMod 3752843851)^750568770 ≠ 1
    rw [pow3752843851at750568770]
    decide +kernel
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3:ZMod 3752843851)^536120550 ≠ 1
    rw [pow3752843851at536120550]
    decide +kernel
  · have eq := (Nat.prime_dvd_prime_iff_eq hq prime170197).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3:ZMod 3752843851)^22050 ≠ 1
    rw [pow3752843851at22050]
    decide +kernel

theorem witness3752843851 : Erdos382.LargestPrimeRepeated 14083836969988510181 14083836969988510201 := by
  apply from_square (p := 3752843851) (by decide) (by decide) prime3752843851 (by decide)
  intro n hn q hq hd
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hn
  interval_cases n
  · exact bounded_factors hq hd [251, 1181, 1608461, 29538391] (by norm_num) (by decide)
  · exact bounded_factors hq hd [2, 3, 3, 17, 1471, 72353, 432444469] (by norm_num) (by decide)
  · exact bounded_factors hq hd [89, 263, 524983, 1146119743] (by norm_num) (by decide)
  · exact bounded_factors hq hd [2, 2, 2, 2825383081, 623094133] (by norm_num) (by decide)
  · exact bounded_factors hq hd [3, 5, 173, 1531, 4723, 750568771] (by norm_num) (by decide)
  · exact bounded_factors hq hd [2, 7, 11, 127, 677, 709, 1500243119] (by norm_num) (by decide)
  · exact bounded_factors hq hd [61, 1201, 2957, 57107, 1138433] (by norm_num) (by decide)
  · exact bounded_factors hq hd [2, 2, 3, 29, 30013, 3108349, 433813] (by norm_num) (by decide)
  · exact bounded_factors hq hd [37, 47, 109, 541, 2543, 54007153] (by norm_num) (by decide)
  · exact bounded_factors hq hd [2, 5, 4013, 145271201, 2415863] (by norm_num) (by decide)
  · exact bounded_factors hq hd [3, 3, 3, 3, 3, 16363, 6978001, 507599] (by norm_num) (by decide)
  · exact bounded_factors hq hd [2, 2, 2, 2, 13, 157, 229841, 1876421927] (by norm_num) (by decide)
  · exact bounded_factors hq hd [7, 73, 271, 2903, 13313, 2631527] (by norm_num) (by decide)
  · exact bounded_factors hq hd [2, 3, 19, 479, 86371, 2986157269] (by norm_num) (by decide)
  · exact bounded_factors hq hd [5, 547, 12697367, 405555211] (by norm_num) (by decide)
  · exact bounded_factors hq hd [2, 2, 419, 4596311, 1828258361] (by norm_num) (by decide)
  · exact bounded_factors hq hd [3, 11, 31, 107, 131, 868111, 1131397] (by norm_num) (by decide)
  · exact bounded_factors hq hd [2, 83, 179, 191, 3467, 715768631] (by norm_num) (by decide)
  · exact bounded_factors hq hd [17, 569, 430393, 3382942391] (by norm_num) (by decide)
  · exact bounded_factors hq hd [2, 2, 2, 3, 3, 5, 5, 7, 7, 23, 170197, 40791781] (by norm_num) (by decide)
  · exact bounded_factors hq hd [3752843851, 3752843851] (by norm_num) (by decide)


private lemma unique_large (n p y : ℕ) (hn : 0 < n) (hn' : n ≤ y^2)
    (hp : p.Prime) (hpy : y < p) (hpn : p ∣ n) : n.maxPrimeFac = p := by
  have hle := Nat.le_maxPrimeFac hn.ne' hp hpn
  by_contra he
  have hq := Nat.prime_maxPrimeFac_of_one_lt n ((hp.one_lt).trans_le (Nat.le_of_dvd hn hpn))
  have hcop := (Nat.coprime_primes hp hq).mpr (Ne.symm he)
  have hd := hcop.mul_dvd_of_dvd_of_dvd hpn (Nat.maxPrimeFac_dvd (n:=n))
  have big : y*y < p*n.maxPrimeFac := Nat.mul_lt_mul_of_lt_of_lt hpy (hpy.trans_le hle)
  have small := Nat.le_of_dvd hn hd
  nlinarith

private lemma large_to_rough (a y : ℕ) (hb : a+y ≤ y^2) :
    (((a+y).choose y).primeFactors.filter fun p => y < p).card ≤ ((Finset.Icc (a+1) (a+y)).filter fun n : ℕ => y < n.maxPrimeFac).card := by
  let B := (a+y).choose y
  have hdiv : B ∣ ∏ i ∈ range y, (a+1+i) := by
    rw [← Nat.ascFactorial_eq_prod_range, Nat.ascFactorial_eq_factorial_mul_choose]
    exact dvd_mul_left _ _
  have subs : (B.primeFactors.filter fun p => y<p) ⊆ ((Finset.Icc (a+1) (a+y)).filter fun n : ℕ => y < n.maxPrimeFac).image Nat.maxPrimeFac := by
    intro p hp
    obtain ⟨hf,hy⟩ := mem_filter.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hf
    have hpb := Nat.dvd_of_mem_primeFactors hf
    obtain ⟨i,hi,hd⟩ := (Prime.dvd_finsetProd_iff hpr.prime _).mp (hpb.trans hdiv)
    have hii := mem_range.mp hi
    have he := unique_large (a+1+i) p y (by omega) (by omega) hpr hy hd
    exact mem_image.mpr ⟨a+1+i, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩, he ▸ hy⟩, he⟩
  exact (card_le_card subs).trans card_image_le

/-- With B the binomial coefficient of the block, y^y ≤ 2^y B. -/
private lemma mass (a y : ℕ) (hy : 0<y) (ha : y^2 ≤ 2*(a+1)) :
    y^y ≤ 2^y*(a+y).choose y := by
  let B := (a+y).choose y
  have h := Nat.pow_succ_le_ascFactorial (a+1) y
  rw [Nat.ascFactorial_eq_factorial_mul_choose] at h
  have hh : (a+1)^y ≤ y^y*B := h.trans (Nat.mul_le_mul_right _ (Nat.factorial_le_pow y))
  have e : y^y*y^y ≤ y^y*(2^y*B) := by
    calc y^y*y^y = (y^2)^y := by rw [pow_two y,mul_pow]
         _ ≤ (2*(a+1))^y := Nat.pow_le_pow_left ha y
         _ = 2^y*(a+1)^y := mul_pow .. 
         _ ≤ 2^y*(y^y*B) := Nat.mul_le_mul_left _ hh
         _ = y^y*(2^y*B) := by ring
  exact Nat.le_of_mul_le_mul_left e (by positivity)

private lemma full_mass (a y : ℕ) (hy : 0<y) (ha : y^2 ≤ 2*(a+1)) (hb : a+y ≤ y^2) :
    y^y ≤ 2^y*(y^2)^(((Finset.Icc (a+1) (a+y)).filter fun n : ℕ => y < n.maxPrimeFac).card + Nat.primeCounting y) := by
  let B := (a+y).choose y
  let S := B.primeFactors
  have hB : 0<B := Nat.choose_pos (by omega : y ≤ a+y)
  have hupper : B ≤ (y^2)^S.card := by
    calc B = ∏ p ∈ S, p^B.factorization p := Nat.prod_primeFactors_pow_factorization hB.ne'
         _ ≤ ∏ _p ∈ S, y^2 := by
           apply Finset.prod_le_prod'
           intro p _
           exact (Nat.pow_factorization_choose_le (by omega : 0<a+y)).trans hb
         _ = (y^2)^S.card := by simp
  have hg : (S.filter fun p => y<p).card ≤ ((Finset.Icc (a+1) (a+y)).filter fun n : ℕ => y < n.maxPrimeFac).card := large_to_rough a y hb
  have hs : (S.filter fun p => p≤y).card ≤ Nat.primeCounting y := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply card_le_card
    intro p hp
    obtain ⟨h,hp⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨hp,Nat.prime_of_mem_primeFactors h⟩
  have eq : (S.filter fun p => p≤y).card + (S.filter fun p => y<p).card = S.card := by
    simpa [not_le] using (card_filter_add_card_filter_not (p:=fun p => p≤y) (s:=S))
  apply (mass a y hy ha).trans
  exact Nat.mul_le_mul_left _ (hupper.trans (Nat.pow_le_pow_right (by positivity) (by omega)))

open Filter Real

/-- Uniform in all admissible blocks, the deficit of twice the rough count
from y is at most a constant times y/log y. -/
theorem deficit : ∀ᶠ y : ℕ in atTop, ∀ a : ℕ, y^2 ≤ 2*(a+1) → a+y ≤ y^2 →
    ((y:ℝ)-2*(((Finset.Icc (a+1) (a+y)).filter fun n : ℕ => y < n.maxPrimeFac).card:ℝ))*log y ≤ (log 2+2*(log 4+1))*(y:ℝ) := by
  have pc := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1))
  filter_upwards [pc,eventually_ge_atTop (2:ℕ)] with y hpi hy
  intro a ha hb
  have hyR : (1:ℝ)<y := by exact_mod_cast (by omega : 1<y)
  have lpos := Real.log_pos hyR
  have pi_bound : (Nat.primeCounting y:ℝ)*log y ≤ (log 4+1)*y := by
    apply (le_div_iff₀ lpos).mp
    simpa using hpi
  have hm : (y:ℝ)^y ≤ (2:ℝ)^y*((y:ℝ)^2)^(((Finset.Icc (a+1) (a+y)).filter fun n : ℕ => y < n.maxPrimeFac).card+Nat.primeCounting y) := by
    exact_mod_cast full_mass a y (by omega) ha hb
  have l := Real.log_le_log (by positivity) hm
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow] at l
  push_cast at l
  linarith only [l,pi_bound]

/-- For each ε>0, each sufficiently high block of length y in the upper
half of [1,y²] has rough proportion at least 1/2−ε. -/
theorem near_half (ε : ℝ) (hε : 0<ε) : ∀ᶠ y : ℕ in atTop,
    ∀ a : ℕ, y^2 ≤ 2*(a+1) → a+y ≤ y^2 →
      (1/2-ε)*(y:ℝ) ≤ (((Finset.Icc (a+1) (a+y)).filter fun n : ℕ => y < n.maxPrimeFac).card:ℝ) := by
  let C : ℝ := log 2+2*(log 4+1)
  have grow := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop (C/(2*ε)))
  filter_upwards [deficit,grow,eventually_ge_atTop (2:ℕ)] with y h hg hy
  intro a ha hb
  change C/(2*ε) ≤ log y at hg
  have hc := (div_le_iff₀ (by positivity : 0<2*ε)).mp hg
  have h' := h a ha hb
  change _ ≤ C*(y:ℝ) at h'
  have h'' := mul_le_mul_of_nonneg_right hc (by positivity : 0≤(y:ℝ))
  have hy' : (1:ℝ)<y := by exact_mod_cast (by omega : 1<y)
  have step : ((y:ℝ)-2*(((Finset.Icc (a+1) (a+y)).filter fun n : ℕ => y < n.maxPrimeFac).card:ℝ))*log y ≤ (2*ε*(y:ℝ))*log y :=
    h'.trans (by linarith only [h''])
  have result := (mul_le_mul_iff_left₀ (Real.log_pos hy')).mp step
  linarith


private lemma repeated_at_square (k y n : ℕ) (hn : 2 ≤ n) (hp : y < n.maxPrimeFac)
    (hs : ∀ j ∈ Finset.Icc 1 k, (n ^ 2 + j).maxPrimeFac ≤ y) :
    Erdos382.LargestPrimeRepeated (n ^ 2) (n ^ 2 + k) := by
  let I := Finset.Icc (n ^ 2) (n ^ 2 + k)
  let P := ∏ m ∈ I, m
  have hn2 : 1 < n ^ 2 := by nlinarith
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m hm => by
    have := (Finset.mem_Icc.mp hm).1
    omega
  have hsq : n ^ 2 ∣ P := Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hP : 1 < P := lt_of_lt_of_le hn2 (Nat.le_of_dvd (Nat.pos_of_ne_zero hP0) hsq)
  have hq := Nat.prime_maxPrimeFac_of_one_lt P hP
  have hqle : P.maxPrimeFac ≤ n.maxPrimeFac := by
    obtain ⟨m, hm, hqm⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp
      (show P.maxPrimeFac ∣ ∏ m ∈ I, m from Nat.maxPrimeFac_dvd)
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hm
    by_cases he : m = n ^ 2
    · rw [he] at hqm
      exact Nat.le_maxPrimeFac (by omega) hq (hq.dvd_of_dvd_pow hqm)
    · have hj := hs (m - n ^ 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [Nat.add_sub_of_le hlo] at hj
      exact (Nat.le_maxPrimeFac (by omega) hq hqm).trans (hj.trans hp.le)
  have hpp := Nat.prime_maxPrimeFac_of_one_lt n (by omega)
  have hd : n.maxPrimeFac ^ 2 ∣ P := (pow_dvd_pow_of_dvd Nat.maxPrimeFac_dvd 2).trans hsq
  have he : P.maxPrimeFac = n.maxPrimeFac := Nat.maxPrimeFac_eq_of_dvd_of_le
    P _ (Nat.pos_of_ne_zero hP0) hpp ((dvd_pow_self _ two_ne_zero).trans hd) hqle
  refine ⟨by omega, by omega, by omega, ?_⟩
  change P.maxPrimeFac ^ 2 ∣ P
  rwa [he]

/-- Simultaneously smooth square shifts occur in each sufficiently high dyadic window.
This follows from the polynomial construction recorded in desk notes 482590--482597. -/
def H1 : Prop := ∀ k : ℕ, 21 ≤ k → ∀ᶠ y : ℕ in atTop,
    0 < ((Icc (y^2/2+2) (y^2)).filter fun n =>
        ∀ j ∈ Icc 1 k, (n^2+j).maxPrimeFac ≤ y).card

/-- Along arbitrarily high scales, translating the roughness test across a block
of length y increases its mean over the selected centers by at most one quarter.
This is the outstanding correlation estimate. -/
def H2 : Prop := ∀ k Y : ℕ, 21 ≤ k → ∃ y ≥ Y,
    let A := (Icc (y^2/2+2) (y^2)).filter fun n =>
      ∀ j ∈ Icc 1 k, (n^2+j).maxPrimeFac ≤ y
    let B := fun n => min n (y^2-y)
    4*(∑ n ∈ A, ((Icc (B n+1) (B n+y)).filter fun m => y < m.maxPrimeFac).card)
      ≤ y*A.card + 4*y*(A.filter fun m => y < m.maxPrimeFac).card

theorem main : H1 → H2 → OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ k _
  by_cases finite : k ≤ 20
  · exact ⟨14083836969988510181,14083836969988510201,witness3752843851,by omega⟩
  · obtain ⟨y,n,hn,hp,hs⟩ := center h₁ h₂ k (by omega)
    exact ⟨n^2,n^2+k,repeated_at_square k y n hn hp hs,by omega⟩
where
  center (h₁ : H1) (h₂ : H2) (k : ℕ) (hk : 21 ≤ k) :
      ∃ y n : ℕ, 2 ≤ n ∧ y < n.maxPrimeFac ∧
        ∀ j ∈ Icc 1 k, (n^2+j).maxPrimeFac ≤ y := by
    have roughThird := near_half (1/6) (by norm_num)
    obtain ⟨Y,hY⟩ := eventually_atTop.1 ((h₁ k hk).and (roughThird.and (eventually_ge_atTop (4:ℕ))))
    obtain ⟨y,hy,hh⟩ := h₂ k Y hk
    obtain ⟨hp,hR,h4⟩ := hY y hy
    let A := (Icc (y^2/2+2) (y^2)).filter fun n =>
        ∀ j ∈ Icc 1 k, (n^2+j).maxPrimeFac ≤ y
    let B := fun n => min n (y^2-y)
    let count := fun n => ((Icc (B n+1) (B n+y)).filter fun m => y < m.maxPrimeFac).card
    let good := A.filter fun m => y < m.maxPrimeFac
    change 0 < A.card at hp
    change 4*(∑ n ∈ A, count n) ≤ y*A.card + 4*y*good.card at hh
    have sq : 2*y ≤ y^2 := by nlinarith
    have sub : y^2-y+y = y^2 := by omega
    have one (n : ℕ) (hn : n ∈ A) : y ≤ 3*count n := by
      have hn' := (mem_Icc.mp (mem_filter.mp hn).1).1
      have lo : y^2 ≤ 2*(B n+1) := by dsimp [B]; omega
      have hi : B n+y ≤ y^2 := by dsimp [B]; omega
      have e := hR (B n) lo hi
      change ((1:ℝ)/2-1/6)*y ≤ (count n:ℝ) at e
      exact_mod_cast (by linarith only [e] : (y:ℝ) ≤ 3*(count n:ℝ))
    have total : y*A.card ≤ 3*(∑ n ∈ A, count n) := by
      calc y*A.card = ∑ _n ∈ A, y := by simp [mul_comm]
           _ ≤ ∑ n ∈ A, 3*count n := sum_le_sum one
           _ = 3*∑ n ∈ A, count n := (mul_sum ..).symm
    have goodpos : 0 < good.card := by
      by_contra! no
      have z : good.card = 0 := by omega
      rw [z,mul_zero,add_zero] at hh
      have pos := Nat.mul_pos (by omega : 0<y) hp
      omega
    obtain ⟨n,hn⟩ := Finset.card_pos.mp goodpos
    obtain ⟨hm,hr⟩ := mem_filter.mp hn
    obtain ⟨hn',hs⟩ := mem_filter.mp hm
    have low := (mem_Icc.mp hn').1
    exact ⟨y,n,by omega,hr,hs⟩

end OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R1_H2_R1_H2_R2
