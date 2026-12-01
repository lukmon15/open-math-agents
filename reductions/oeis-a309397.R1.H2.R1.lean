import OMAReductions.R_oeis_a309397_R1
import Mathlib

/-! # Proper-cofactor tests for the mixed-support harmonic numerator problem

Write A(m) for the reduced numerator of H_(m−1). For each prime p ≥ 5
with p^a dividing p*m and m>1, the proof transfers p^(2a) | A(p*m)
exactly to p^(2a+1) | A(m). Two distinct primes therefore require crossed
cubic divisibilities. For a composite of other shape, removing the full
power of each prime p leaves a cofactor m>71 with p³ dividing A(m).
The finite cutoff follows from explicit cubefreeness certificates for the
seventy numerators A(2), …, A(71). Both remaining assertions concern
proper cofactors only.

The general unit-sum congruence is the Duparc–Peremans theorem (1955,
Theorem 1), also reported as equation (58) of Meštrović, arXiv:1111.3057.
The 3-adic harmonic tree J₃={2,7,22} is due to Eswarathasan–Levine
(1991, DOI 10.1016/0012-365X(90)90234-9), and appears in Boyd (1994,
DOI 10.1080/10586458.1994.10504298). Its finite boundary is checked below.
We use ellisjr's parent reduction (PR 57835). The sibling prime-power
argument (PR 118818, desk note 491985) and DanielJ1222's valuation
observation (desk note 472477) concern powers of a single prime.
-/

namespace OMA.R_oeis_a309397_R1_H2_R1

/-! Separate the denominators divisible by a fixed prime in a harmonic number,
and express divisibility of a reduced numerator using its rational valuation. -/

namespace PrimeHarmonicLayers

theorem harmonic_range {N : ℕ} (hN : 0 < N) :
    harmonic (N-1) = ∑ k ∈ Finset.range N, (k:ℚ)⁻¹ := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  simp [harmonic, Finset.sum_range_succ']

theorem split_mul {p N : ℕ} (hp : 0 < p) (hN : 0 < N) :
    harmonic (p*N-1) = harmonic (N-1)/(p:ℚ) +
      ∑ k ∈ (Finset.range (p*N)).filter (fun k => ¬p ∣ k), (k:ℚ)⁻¹ := by
  classical
  rw [harmonic_range (Nat.mul_pos hp hN), harmonic_range hN]
  have part : ((Finset.range (p*N)).filter (p ∣ ·)) =
      (Finset.range N).image (p*·) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hlt, j, rfl⟩
      exact ⟨j, (Nat.mul_lt_mul_left hp).mp hlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨(Nat.mul_lt_mul_left hp).mpr hj, dvd_mul_right p j⟩
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (p*N)) (p ∣ ·)]
  congr 1
  rw [part, Finset.sum_image (by intro a _ b _ eq; exact Nat.eq_of_mul_eq_mul_left hp eq),
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp [div_eq_mul_inv, mul_comm]

theorem split (p a : ℕ) [Fact p.Prime] :
    harmonic (p^(a+1)-1) = harmonic (p^a-1)/(p:ℚ) +
      ∑ k ∈ (Finset.range (p^(a+1))).filter (fun k => ¬p∣k), (k:ℚ)⁻¹ := by
  simpa only [pow_succ'] using split_mul (p := p) (N := p^a) (Fact.out : p.Prime).pos
    (pow_pos (Fact.out : p.Prime).pos a)

theorem num_iff {p k : ℕ} [Fact p.Prime] {q : ℚ} (hq : q ≠ 0) (hk : 0 < k) :
    p^k ∣ q.num.natAbs ↔ (k : ℤ) ≤ padicValRat p q := by
  have prime : p.Prime := Fact.out
  have nonzero : q.num.natAbs ≠ 0 := by simpa using hq
  change p^k ∣ q.num.natAbs ↔ (k : ℤ) ≤ (padicValNat p q.num.natAbs : ℤ) - padicValNat p q.den
  constructor
  · intro h
    have hd : p ∣ q.num.natAbs := dvd_trans (dvd_pow_self p hk.ne') h
    have nd : ¬p ∣ q.den := by
      intro hp
      have hdiv := Nat.dvd_gcd hd hp
      rw [show q.num.natAbs.gcd q.den = 1 from q.reduced] at hdiv
      exact prime.not_dvd_one hdiv
    rw [padicValNat.eq_zero_of_not_dvd nd]
    have := (Nat.pow_dvd_iff_le_padicValNat prime.ne_one nonzero).1 h
    omega
  · intro h
    apply (Nat.pow_dvd_iff_le_padicValNat prime.ne_one nonzero).2
    omega


end PrimeHarmonicLayers

/-! The rational-valuation test on the registered harmonic numerator. -/

namespace PrimeHarmonicLayers

theorem harmonicNum_iff {p k m : ℕ} [Fact p.Prime] (hm : 0 < m) (hk : 0 < k) :
    p^k ∣ OMA.S_oeis_a309397.harmonicNum m ↔ (k : ℤ) ≤ padicValRat p (harmonic m) := by
  rw [OMA.S_oeis_a309397.harmonicNum, OMA.R_oeis_a309397_R1.sum_eq_harmonic]
  exact num_iff (harmonic_pos hm.ne').ne' hk

theorem square_iff {p a : ℕ} [Fact p.Prime] (ha : 0 < a) :
    (p^a)^2 ∣ OMA.S_oeis_a309397.harmonicNum (p^a-1) ↔
      (2 : ℤ)*a ≤ padicValRat p (harmonic (p^a-1)) := by
  have hpa : 1 < p^a := one_lt_pow₀ (Fact.out : p.Prime).one_lt ha.ne'
  rw [← pow_mul, harmonicNum_iff (by omega) (by omega)]
  push_cast
  rw [mul_comm]


end PrimeHarmonicLayers

namespace HarmonicPropagation

/-- A term below the next unit shell loses exactly one unit of valuation. -/
theorem valuation_step {p : ℕ} [Fact p.Prime] {s t u : ℚ}
    (hs : s ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0) (step : t = s / p + u)
    (gap : padicValRat p s - 1 < padicValRat p u) :
    padicValRat p t = padicValRat p s - 1 := by
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have divval : padicValRat p (s / p) = padicValRat p s - 1 := by
    rw [padicValRat.div hs hp, padicValRat.self (Fact.out : p.Prime).one_lt]
  rw [step, padicValRat.add_eq_of_lt (step ▸ ht) (div_ne_zero hs hp) hu (divval ▸ gap), divval]

/-- A sufficiently divisible shell does not affect a fixed divisibility test. -/
theorem threshold_step {p : ℕ} [Fact p.Prime] {s t u : ℚ} {z : ℤ}
    (hs : s ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0) (step : t = s / p + u)
    (high : z ≤ padicValRat p u) :
    z ≤ padicValRat p t ↔ z + 1 ≤ padicValRat p s := by
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  by_cases good : z + 1 ≤ padicValRat p s
  · have lower := padicValRat.min_le_padicValRat_add (p := p) (step ▸ ht)
    rw [padicValRat.div hs hp, padicValRat.self (Fact.out : p.Prime).one_lt, ← step] at lower
    exact iff_of_true ((le_min (by omega) high).trans lower) good
  · have eqval := valuation_step hs ht hu step (by omega)
    omega

/-- Once the square-index valuation falls below four, every further index
loses exactly one unit, even with only a first-power unit-shell estimate. -/
theorem propagate {p : ℕ} [Fact p.Prime] (f u : ℕ → ℚ)
    (hf : ∀ k, 0 < k → f k ≠ 0) (hu : ∀ k, 0 < k → u k ≠ 0)
    (step : ∀ k, 0 < k → f (k + 1) = f k / p + u (k + 1))
    (high : ∀ k : ℕ, 3 ≤ k → (k : ℤ) ≤ padicValRat p (u k))
    (good : padicValRat p (f 2) < 4) (j : ℕ) :
    padicValRat p (f (j+2)) = padicValRat p (f 2) - j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hhigh := high (j+3) (by omega)
    have gap : padicValRat p (f (j+2)) - 1 < padicValRat p (u (j+3)) := by
      rw [ih]; omega
    have next := valuation_step (hf (j+2) (by omega)) (hf (j+3) (by omega))
      (hu (j+3) (by omega)) (step (j+2) (by omega)) gap
    rw [next, ih]; omega

end HarmonicPropagation

namespace PrimeUnitSum

/-- The squares of all units sum to zero whenever 2 and 3 are units. -/
private theorem sum_unit_squares {R : Type*} [CommRing R] [Fintype Rˣ]
    (two : IsUnit (2:R)) (three : IsUnit (3:R)) : (∑ u : Rˣ, (u:R)^2) = 0 := by
  classical
  let s : R := ∑ u : Rˣ, (u:R)^2
  have perm := Equiv.sum_comp (Equiv.mulLeft two.unit) (fun u : Rˣ => (u:R)^2)
  change (∑ u : Rˣ, ((two.unit*u:Rˣ):R)^2) = s at perm
  simp only [Units.val_mul, IsUnit.unit_spec, mul_pow, ←Finset.mul_sum] at perm
  have zero : (3:R)*s = 0 := by linear_combination perm
  exact three.mul_right_inj.mp (by simpa only [mul_zero] using zero)

/-- Cancellation of the inverse squares of the reduced residues modulo p^a. -/
theorem square_zero (p a : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (ha : 0 < a) :
    (∑ k ∈ (Finset.range (p^a)).filter (fun k => ¬p∣k), ((k : ZMod (p^a))⁻¹)^2) = 0 := by
  classical
  have prime : p.Prime := Fact.out
  let : NeZero (p^a) := ⟨pow_ne_zero a prime.ne_zero⟩
  let R := ZMod (p^a)
  have hu (k : ℕ) : IsUnit (k : R) ↔ ¬p∣k := ZMod.isUnit_natCast_iff_not_dvd_pow prime ha
  have two : IsUnit (2:R) := (hu 2).2 (by intro h; have := Nat.le_of_dvd (by decide : 0<2) h; omega)
  have three : IsUnit (3:R) := (hu 3).2 (by intro h; have := Nat.le_of_dvd (by decide : 0<3) h; omega)
  have reindex : (∑ u : Rˣ, ((u:R)⁻¹)^2) =
      ∑ k ∈ (Finset.range (p^a)).filter (fun k => ¬p∣k), ((k:R)⁻¹)^2 := by
    apply Finset.sum_bij (fun (u : Rˣ) _ => (u:R).val)
    · intro u _
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (ZMod.val_lt _), (hu _).1 ?_⟩
      exact (ZMod.natCast_zmod_val (u : ZMod (p^a))).symm ▸ u.isUnit
    · intro u _ v _ h
      exact Units.ext (ZMod.val_injective _ h)
    · intro k hk
      obtain ⟨bnd,hk⟩ := Finset.mem_filter.mp hk
      have unit := (hu k).2 hk
      exact ⟨unit.unit,Finset.mem_univ _,by rw [IsUnit.unit_spec,ZMod.val_natCast_of_lt (Finset.mem_range.mp bnd)]⟩
    · intro u _
      rw [ZMod.natCast_zmod_val]
  rw [←reindex]
  have changeInv (u : Rˣ) : ((u:R)⁻¹)^2 = ((u⁻¹:Rˣ):R)^2 :=
    congrArg (· ^ 2) (ZMod.inv_coe_unit u)
  simp_rw [changeInv]
  exact (Equiv.sum_comp (Equiv.inv Rˣ) (fun u : Rˣ => (u:R)^2)).trans (sum_unit_squares two three)

end PrimeUnitSum

namespace PrimeUnitSum

/-- The inverse-square cancellation modulo a prime power repeats over any
whole number of consecutive residue blocks starting at zero. -/
theorem cofactor_square_zero (p a m : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (ha : 0 < a) :
    (∑ k ∈ (Finset.range (m*p^a)).filter (fun k => ¬p∣k), ((k : ZMod (p^a))⁻¹)^2) = 0 := by
  let f (k : ℕ) : ZMod (p^a) := if ¬p∣k then ((k : ZMod (p^a))⁻¹)^2 else 0
  have oneBlock : (∑ k ∈ Finset.range (p^a), f k) = 0 := by
    simpa only [Finset.sum_filter, f] using square_zero p a hp ha
  have periodic (b k : ℕ) : f (b*p^a+k) = f k := by
    have div : p ∣ b*p^a := (dvd_pow_self p (by omega : a ≠ 0)).trans (dvd_mul_left _ _)
    have cast : ((b*p^a+k : ℕ) : ZMod (p^a)) = k := by
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
    simp only [f, Nat.dvd_add_right div, cast]
  rw [Finset.sum_filter]
  change (∑ k ∈ Finset.range (m*p^a), f k) = 0
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, zero_add]
    simpa only [periodic] using oneBlock

end PrimeUnitSum

namespace CofactorUnits
open Finset


theorem member {p N k : ℕ} (hk : k ∈ ((Finset.range (N)).filter (fun s => ¬(p)∣s))) : k < N ∧ ¬p∣k :=
  ⟨mem_range.mp (mem_filter.mp hk).1, (mem_filter.mp hk).2⟩

theorem member_pos {p N k : ℕ} (hk : k ∈ ((Finset.range (N)).filter (fun s => ¬(p)∣s))) : 0<k := by
  have h := (member hk).2
  by_contra! he
  simp [show k=0 by omega] at h

theorem reflect {p N k : ℕ} (hdiv : p∣N) (hk : k ∈ ((Finset.range (N)).filter (fun s => ¬(p)∣s))) : N-k ∈ ((Finset.range (N)).filter (fun s => ¬(p)∣s)) := by
  obtain ⟨hlt, hn⟩ := member hk
  have hpos := member_pos hk
  refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
  intro hd
  exact hn (by simpa [Nat.sub_sub_self hlt.le] using Nat.dvd_sub hdiv hd)

theorem denom_dvd {p N k : ℕ} (hk : k ∈ ((Finset.range (N)).filter (fun s => ¬(p)∣s))) : k ∣ ((∏ s ∈ ((Finset.range (N)).filter (fun s => ¬(p)∣s)), s):ℕ) :=
  dvd_prod_of_mem id hk

theorem p_not_dvd_denom (p N : ℕ) [Fact p.Prime] : ¬p∣((∏ s ∈ ((Finset.range (N)).filter (fun s => ¬(p)∣s)), s):ℕ) := by
  apply (Nat.prime_iff.mp (Fact.out : p.Prime)).not_dvd_finsetProd
  exact fun k hk => (member hk).2

theorem denom_pos (p N : ℕ) : 0<((∏ s ∈ ((Finset.range (N)).filter (fun s => ¬(p)∣s)), s):ℕ) := Finset.prod_pos (fun _ h => member_pos h)

theorem odd_weight (p N : ℕ) [Fact p.Prime] (hp : 3≤p) :
    padicValRat p ((2:ℚ)*(((∏ s ∈ ((Finset.range (N)).filter (fun s => ¬(p)∣s)), s):ℕ):ℚ)^2)=0 := by
  have he : ¬ p∣2 := fun hd => by have := Nat.le_of_dvd (by decide : 0<2) hd; omega
  have hh : padicValRat p (2:ℚ)=0 := by
    change padicValRat p ((2:ℕ):ℚ) = 0
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd he, Nat.cast_zero]
  rw [padicValRat.mul (by norm_num) (by exact_mod_cast (pow_pos (denom_pos p N) 2).ne'),
    hh, padicValRat.pow, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (p_not_dvd_denom p N)]
  simp

theorem sum_reflect {p N : ℕ} (hdiv : p∣N) (f : ℕ → ℚ) :
    (∑ k ∈ ((Finset.range (N)).filter (fun s => ¬(p)∣s)), f (N-k)) = ∑ k ∈ ((Finset.range (N)).filter (fun s => ¬(p)∣s)), f k := by
  apply sum_nbij' (fun k => N-k) (fun k => N-k) (fun _ => reflect hdiv) (fun _ => reflect hdiv)
  · intro k hk; exact Nat.sub_sub_self (member hk).1.le
  · intro k hk; exact Nat.sub_sub_self (member hk).1.le
  · intro _ _; rfl

theorem pair_identity (p N : ℕ) (hdiv : p∣N) :
    ((2:ℚ)*(((∏ s ∈ ((Finset.range (N)).filter (fun s => ¬(p)∣s)), s):ℕ):ℚ)^2) * (∑ z ∈ ((Finset.range (N)).filter (fun s => ¬(p)∣s)), (z:ℚ)⁻¹) = (N:ℕ) * (((∑ z ∈ ((Finset.range (N)).filter (fun s => ¬(p)∣s)), (((∏ s ∈ ((Finset.range (N)).filter (fun s => ¬(p)∣s)), s):ℕ)/z)*(((∏ s ∈ ((Finset.range (N)).filter (fun s => ¬(p)∣s)), s):ℕ)/((N)-z))):ℕ):ℚ) := by
  have reflected :=  sum_reflect (p:=p) hdiv (fun k => (k:ℚ)⁻¹)
  push_cast only [Nat.cast_sum, Nat.cast_mul]
  calc
    _ = (∑ k ∈ ((Finset.range (N)).filter (fun s => ¬(p)∣s)), ((k:ℚ)⁻¹+((N-k:ℕ):ℚ)⁻¹))*(((∏ s ∈ ((Finset.range (N)).filter (fun s => ¬(p)∣s)), s):ℕ):ℚ)^2 := by
      rw [sum_add_distrib, reflected]; ring
    _ = _ := by
      rw [sum_mul, mul_sum]
      apply sum_congr rfl
      intro k hk
      have h := member hk
      have hk' : (k:ℚ) ≠ 0 := by exact_mod_cast (member_pos hk).ne'
      have hl' : ((N-k:ℕ):ℚ) ≠ 0 := by exact_mod_cast (member_pos (reflect hdiv hk)).ne'
      rw [Nat.cast_div (denom_dvd hk) hk', Nat.cast_div (denom_dvd (reflect hdiv hk)) hl']
      have he : (k:ℚ) + ((N-k:ℕ):ℚ) = ((N:ℕ):ℚ) := by exact_mod_cast Nat.add_sub_of_le h.1.le
      rw [← he]
      field_simp
      ring

theorem harmonic_pos (p N : ℕ) [Fact p.Prime] (hN : 1<N) : 0<(∑ z ∈ ((Finset.range (N)).filter (fun s => ¬(p)∣s)), (z:ℚ)⁻¹) := by
  have hp := (Fact.out : p.Prime).one_lt
  have h : 1 ∈ ((Finset.range (N)).filter (fun s => ¬(p)∣s)) := mem_filter.mpr ⟨mem_range.mpr hN, by
    intro hd; have := Nat.le_of_dvd Nat.one_pos hd; omega⟩
  apply Finset.sum_pos' (fun k _ => inv_nonneg.mpr (Nat.cast_nonneg k))
  exact ⟨1,h,by norm_num⟩

theorem pair_val_eq (p N : ℕ) [Fact p.Prime] (hp : 3≤p) (hdiv : p∣N) (hNpos : 1<N) :
    padicValRat p ((∑ z ∈ ((Finset.range (N)).filter (fun s => ¬(p)∣s)), (z:ℚ)⁻¹)) = (padicValNat p N : ℤ)+(padicValNat p (((∑ z ∈ ((Finset.range (N)).filter (fun s => ¬(p)∣s)), (((∏ s ∈ ((Finset.range (N)).filter (fun s => ¬(p)∣s)), s):ℕ)/z)*(((∏ s ∈ ((Finset.range (N)).filter (fun s => ¬(p)∣s)), s):ℕ)/((N)-z))):ℕ)):ℤ) := by
  have hw : (2:ℚ)*(((∏ s ∈ ((Finset.range (N)).filter (fun s => ¬(p)∣s)), s):ℕ):ℚ)^2 ≠ 0 := by
    have h : 0<(((∏ s ∈ ((Finset.range (N)).filter (fun s => ¬(p)∣s)), s):ℕ):ℚ) := by exact_mod_cast denom_pos p N
    positivity
  have hu := (harmonic_pos p N hNpos).ne'
  have hN : ((N:ℕ):ℚ)≠0 := by exact_mod_cast (by omega : N ≠ 0)
  have hn : (((∑ z ∈ ((Finset.range (N)).filter (fun s => ¬(p)∣s)), (((∏ s ∈ ((Finset.range (N)).filter (fun s => ¬(p)∣s)), s):ℕ)/z)*(((∏ s ∈ ((Finset.range (N)).filter (fun s => ¬(p)∣s)), s):ℕ)/((N)-z))):ℕ):ℚ) ≠ 0 := by
    intro h
    have := pair_identity p N hdiv
    rw [h,mul_zero] at this
    exact (mul_ne_zero hw hu) this
  have h := congrArg (padicValRat p) (pair_identity p N hdiv)
  rw [padicValRat.mul hw hu, odd_weight p N hp, zero_add, padicValRat.mul hN hn,
    padicValRat.of_nat, padicValRat.of_nat] at h
  exact h


end CofactorUnits

namespace CofactorUnits
open Finset

theorem modular_quotient {p N a k : ℕ} [Fact p.Prime] (hk : k ∈ ((Finset.range (N)).filter (fun s => ¬(p)∣s))) :
    ((((∏ s ∈ ((Finset.range (N)).filter (fun s => ¬(p)∣s)), s):ℕ)/k:ℕ):ZMod (p^a)) = (((∏ s ∈ ((Finset.range (N)).filter (fun s => ¬(p)∣s)), s):ℕ):ZMod (p^a))*(k:ZMod (p^a))⁻¹ := by
  have cop : Nat.Coprime k (p^a) :=
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (member hk).2).symm.pow_right a
  have eq := congrArg (fun n : ℕ => (n:ZMod (p^a))) (Nat.div_mul_cancel (denom_dvd hk))
  simp only [Nat.cast_mul] at eq
  rw [← eq, mul_assoc, ZMod.coe_mul_inv_eq_one _ cop, mul_one]

theorem paired_dvd (p a m : ℕ) [Fact p.Prime] (hp : 5≤p) (ha : 0<a) :
    p^a ∣ ((∑ z ∈ ((Finset.range ((m*p^a))).filter (fun s => ¬(p)∣s)), (((∏ s ∈ ((Finset.range ((m*p^a))).filter (fun s => ¬(p)∣s)), s):ℕ)/z)*(((∏ s ∈ ((Finset.range ((m*p^a))).filter (fun s => ¬(p)∣s)), s):ℕ)/(((m*p^a))-z))):ℕ) := by
  have hdiv : p∣m*p^a := dvd_mul_of_dvd_right (dvd_pow_self p ha.ne') m
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast only [Nat.cast_sum, Nat.cast_mul]
  calc
    _ = ∑ k ∈ ((Finset.range ((m*p^a))).filter (fun s => ¬(p)∣s)),
        (-(((∏ s ∈ ((Finset.range ((m*p^a))).filter (fun s => ¬(p)∣s)), s):ℕ):ZMod (p^a))^2)*((k:ZMod (p^a))⁻¹)^2 := by
      apply sum_congr rfl
      intro k hk
      have hc : Nat.Coprime k (p^a) :=
        ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (member hk).2).symm.pow_right a
      have reflected : ((m*p^a-k:ℕ):ZMod (p^a)) = -(k:ZMod (p^a)) := by
        rw [Nat.cast_sub (member hk).1.le, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_sub]
      have invrefl : ((m*p^a-k:ℕ):ZMod (p^a))⁻¹ = -(k:ZMod (p^a))⁻¹ := by
        apply ZMod.inv_eq_of_mul_eq_one
        rw [reflected, neg_mul_neg, ZMod.coe_mul_inv_eq_one _ hc]
      rw [modular_quotient hk, modular_quotient (reflect hdiv hk), invrefl]
      ring
    _ = 0 := by
      rw [← mul_sum, show (∑ k ∈ ((Finset.range ((m*p^a))).filter (fun s => ¬(p)∣s)), ((k:ZMod (p^a))⁻¹)^2) = 0 from
        PrimeUnitSum.cofactor_square_zero p a m hp ha, mul_zero]

/-- For every positive multiple of p^a, the filtered harmonic sum of its
nonmultiples of p has valuation at least 2a. -/
theorem valuation_of_dvd (p a N : ℕ) [Fact p.Prime] (hp : 5≤p) (ha : 0<a)
    (hN : 1<N) (hd : p^a∣N) : (2*a:ℤ) ≤ padicValRat p ((∑ z ∈ ((Finset.range (N)).filter (fun s => ¬(p)∣s)), (z:ℚ)⁻¹)) := by
  obtain ⟨m,eq⟩ := hd
  rw [Nat.mul_comm] at eq
  have hd : p^a∣N := ⟨m,eq.trans (Nat.mul_comm _ _)⟩
  have hdiv := (dvd_pow_self p ha.ne').trans hd
  have hnum : ((∑ z ∈ ((Finset.range (N)).filter (fun s => ¬(p)∣s)), (((∏ s ∈ ((Finset.range (N)).filter (fun s => ¬(p)∣s)), s):ℕ)/z)*(((∏ s ∈ ((Finset.range (N)).filter (fun s => ¬(p)∣s)), s):ℕ)/((N)-z))):ℕ) ≠ 0 := by
    intro h
    have id := pair_identity p N hdiv
    have hD : 0<(((∏ s ∈ ((Finset.range (N)).filter (fun s => ¬(p)∣s)), s):ℕ):ℚ) := by exact_mod_cast denom_pos p N
    have hU := harmonic_pos p N hN
    rw [h,Nat.cast_zero,mul_zero] at id
    nlinarith [mul_pos (show 0<(2:ℚ)*(((∏ s ∈ ((Finset.range (N)).filter (fun s => ¬(p)∣s)), s):ℕ):ℚ)^2 by positivity) hU]
  have left := (padicValNat_dvd_iff_le (by omega : N≠0)).1 hd
  have right := (padicValNat_dvd_iff_le hnum).1 (eq ▸ paired_dvd p a m hp ha)
  rw [pair_val_eq p N (by omega) hdiv hN]
  omega

end CofactorUnits

namespace CofactorUnits

/-- A divisibility test at p*m is equivalent to a stronger test at its smaller
cofactor m. Only m>1 is needed; m may itself be divisible by p. -/
theorem criterion (p a m : ℕ) [Fact p.Prime] (hp : 5≤p) (ha : 0<a) (hm : 1 < m)
    (hpow : p^a∣p*m) :
    p^(2*a) ∣ OMA.S_oeis_a309397.harmonicNum (p*m-1) ↔
    p^(2*a+1) ∣ OMA.S_oeis_a309397.harmonicNum (m-1) := by
  have hpm : 1 < p*m := by nlinarith
  rw [PrimeHarmonicLayers.harmonicNum_iff (by omega) (by omega),
    PrimeHarmonicLayers.harmonicNum_iff (by omega) (by omega)]
  have eqv := HarmonicPropagation.threshold_step (_root_.harmonic_pos (by omega : m-1≠0)).ne'
    (_root_.harmonic_pos (by omega : p*m-1≠0)).ne' (CofactorUnits.harmonic_pos p (p*m) hpm).ne'
    (PrimeHarmonicLayers.split_mul (p:=p) (N:=m) (by omega) (by omega))
    (valuation_of_dvd p a (p*m) hp ha hpm hpow)
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using eqv

/-- Every prime factor p≥5 below n of a counterexample forces high-order
harmonic divisibility at the smaller complementary index n/p−1. -/
theorem necessary {p n a : ℕ} (hp : p.Prime) (h5 : 5≤p) (ha : 0<a)
    (hd : p^a∣n) (hlt : p<n)
    (hit : n^2 ∣ OMA.S_oeis_a309397.harmonicNum (n-1)) :
    p^(2*a+1) ∣ OMA.S_oeis_a309397.harmonicNum (n/p-1) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨m,rfl⟩ := (dvd_pow_self p ha.ne').trans hd
  have hm : 1 < m := by by_contra! h; interval_cases m <;> simp_all
  have low : p^(2*a) ∣ (p*m)^2 := by
    rw [Nat.mul_comm 2 a,pow_mul]
    exact pow_dvd_pow_of_dvd hd 2
  have out := (criterion p a m h5 ha hm hd).1 (low.trans hit)
  simpa [hp.pos] using out

/-- For distinct primes at least five, the original divisibility test at
p*q holds exactly when the two crossed third-order tests both hold. -/
theorem semiprime_iff (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (p5 : 5≤p) (q5 : 5≤q)
    (hdiff : p≠q) : (p*q)^2 ∣ OMA.S_oeis_a309397.harmonicNum (p*q-1) ↔
    p^3 ∣ OMA.S_oeis_a309397.harmonicNum (q-1) ∧
    q^3 ∣ OMA.S_oeis_a309397.harmonicNum (p-1) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have first := criterion p 1 q p5 (by decide) hq.one_lt (by simp)
  have second := criterion q 1 p q5 (by decide) hp.one_lt (by simp)
  rw [Nat.mul_comm q p] at second
  rw [mul_pow, ← first, ← second]
  have cop : Nat.Coprime (p^2) (q^2) := (((Nat.coprime_primes hp hq).2 hdiff).pow_left 2).pow_right 2
  constructor
  · intro h
    exact ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩
  · rintro ⟨h1,h2⟩
    exact cop.mul_dvd_of_dvd_of_dvd h1 h2

end CofactorUnits

namespace CofactorUnits

private theorem smaller_large {n p : ℕ} (hn : 1<n) (hc : n.Coprime 6) (hcomp : ¬n.Prime)
    (prime : p.Prime) (div : p∣n) : 5≤p ∧ p<n := by
  have no6 : ¬p∣6 := fun h => prime.not_dvd_one
    (hc.gcd_eq_one ▸ Nat.dvd_gcd div h)
  constructor
  · by_contra! small
    interval_cases p <;> norm_num at *
  · exact lt_of_le_of_ne (Nat.le_of_dvd (by omega) div) (fun e => hcomp (e ▸ prime))

/-- For a composite number coprime to 6 the entire test is equivalent to a
family of stronger divisibilities at the proper complementary indices. -/
theorem coprime_six_iff {n : ℕ} (hn : 1<n) (hc : n.Coprime 6) (hcomp : ¬n.Prime) :
    n^2 ∣ OMA.S_oeis_a309397.harmonicNum (n-1) ↔
      ∀ p ∈ n.primeFactors,
        p^(2*n.factorization p+1) ∣ OMA.S_oeis_a309397.harmonicNum (n/p-1) := by
  constructor
  · intro hit p mem
    obtain ⟨prime,div,hn0⟩ := Nat.mem_primeFactors.mp mem
    obtain ⟨five,lt⟩ := smaller_large hn hc hcomp prime div
    exact necessary prime five ((prime.dvd_iff_one_le_factorization hn0).1 div)
      (Nat.ordProj_dvd n p) lt hit
  · intro lower
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
    intro p k prime divisor
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    have div : p∣n := prime.dvd_of_dvd_pow ((dvd_pow_self p hk.ne').trans divisor)
    obtain ⟨five,lt⟩ := smaller_large hn hc hcomp prime div
    have hn0 : n ≠ 0 := by omega
    have fa : 0<n.factorization p := (prime.dvd_iff_one_le_factorization hn0).1 div
    let : Fact p.Prime := ⟨prime⟩
    have e : p*(n/p)=n := Nat.mul_div_cancel' div
    have quot : 1<n/p := by
      by_contra! small
      have := Nat.mul_le_mul_left p small
      omega
    have iff' := criterion p (n.factorization p) (n/p) five fa quot
      (by rw [e]; exact Nat.ordProj_dvd n p)
    rw [e] at iff'
    have full := iff'.2 (lower p (Nat.mem_primeFactors.mpr ⟨prime,div,hn0⟩))
    have bound := (prime.pow_dvd_iff_le_factorization (pow_ne_zero 2 hn0)).1 divisor
    simp [Nat.factorization_pow] at bound
    exact (pow_dvd_pow p (by omega : k ≤ 2*n.factorization p)).trans full

end CofactorUnits

namespace CofactorUnits

/-- A high-order test at any positive exponent requires third-order harmonic
numerator divisibility at the unscaled cofactor. -/
theorem remove_power (p m : ℕ) [Fact p.Prime] (hp : 5≤p) (hm : 1 < m) :
    ∀ a : ℕ, 0<a → p^(2*a) ∣ OMA.S_oeis_a309397.harmonicNum (p^a*m-1) →
      p^3 ∣ OMA.S_oeis_a309397.harmonicNum (m-1) := by
  intro a
  induction a with
  | zero => omega
  | succ a ih =>
    intro positive hit
    have pc := (Fact.out : p.Prime).pos
    have hpa : 0 < p^a := pow_pos pc _
    have hm' : 1 < p^a*m := lt_of_lt_of_le hm (Nat.le_mul_of_pos_left m hpa)
    have repr : p*(p^a*m) = p^(a+1)*m := by rw [pow_succ']; ring
    have hpow : p^(a+1) ∣ p*(p^a*m) := by rw [repr]; exact dvd_mul_right _ _
    have transfer := (criterion p (a+1) (p^a*m) hp (by omega) hm' hpow).1 (repr ▸ hit)
    cases a with
    | zero => simpa using transfer
    | succ a =>
      exact ih (by omega) ((pow_dvd_pow p (by omega : 2*(a+1)≤2*(a+1+1)+1)).trans transfer)

/-- Given m>1, the prime bases p≥5 of all counterexamples m*p^a lie among
the cubic prime divisors of the one fixed integer num(H_(m−1)). -/
theorem fixed_cofactor {p m a : ℕ} (prime : p.Prime) (hp : 5≤p) (hm : 1 < m) (ha : 0<a)
    (hit : (m*p^a)^2 ∣ OMA.S_oeis_a309397.harmonicNum (m*p^a-1)) :
    p^3 ∣ OMA.S_oeis_a309397.harmonicNum (m-1) := by
  let : Fact p.Prime := ⟨prime⟩
  rw [Nat.mul_comm m _] at hit
  have low : p^(2*a) ∣ (p^a*m)^2 := by
    rw [Nat.mul_comm 2 a,pow_mul]; exact pow_dvd_pow_of_dvd (dvd_mul_right _ _) 2
  exact remove_power p m hp hm a ha (low.trans hit)

/-- The possible prime bases form a finite set for each fixed m>1,
independently of the exponent used in the counterexample. -/
theorem finite_bases (m : ℕ) (hm : 1 < m) :
    { p : ℕ | p.Prime ∧ 5≤p ∧ ∃ a : ℕ, 0<a ∧
      (m*p^a)^2 ∣ OMA.S_oeis_a309397.harmonicNum (m*p^a-1) }.Finite := by
  have nh : OMA.S_oeis_a309397.harmonicNum (m-1) ≠ 0 := by
    rw [OMA.S_oeis_a309397.harmonicNum, OMA.R_oeis_a309397_R1.sum_eq_harmonic]
    simpa using (_root_.harmonic_pos (by omega : m-1≠0)).ne'
  apply (OMA.S_oeis_a309397.harmonicNum (m-1)).primeFactors.finite_toSet.subset
  rintro p ⟨prime,five,a,ha,hit⟩
  exact Nat.mem_primeFactors.mpr ⟨prime,(dvd_pow_self p (by decide : 3≠0)).trans
    (fixed_cofactor prime five hm ha hit),nh⟩

end CofactorUnits

/-! Small prime lower cofactors for the harmonic semiprime obstruction.
The numerator factorizations below have no cubed prime factors. Large prime
factors are certified by Lucas's test and modular exponentiation. -/

namespace SmallSemiprimes
private theorem prime_2 : Nat.Prime 2 := by norm_num
private theorem prime_3 : Nat.Prime 3 := by norm_num
private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem prime_7 : Nat.Prime 7 := by norm_num
private theorem prime_11 : Nat.Prime 11 := by norm_num
private theorem prime_13 : Nat.Prime 13 := by norm_num
private theorem prime_17 : Nat.Prime 17 := by norm_num
private theorem prime_19 : Nat.Prime 19 := by norm_num
private theorem prime_23 : Nat.Prime 23 := by norm_num
private theorem prime_29 : Nat.Prime 29 := by norm_num
private theorem prime_31 : Nat.Prime 31 := by norm_num
private theorem prime_37 : Nat.Prime 37 := by norm_num
private theorem prime_41 : Nat.Prime 41 := by norm_num
private theorem prime_43 : Nat.Prime 43 := by norm_num
private theorem prime_47 : Nat.Prime 47 := by norm_num
private theorem prime_53 : Nat.Prime 53 := by norm_num
private theorem prime_59 : Nat.Prime 59 := by norm_num
private theorem prime_61 : Nat.Prime 61 := by norm_num
private theorem prime_67 : Nat.Prime 67 := by norm_num
private theorem prime_71 : Nat.Prime 71 := by norm_num
private theorem prime_101 : Nat.Prime 101 := by norm_num
private theorem prime_103 : Nat.Prime 103 := by norm_num
private theorem prime_131 : Nat.Prime 131 := by norm_num
private theorem prime_181 : Nat.Prime 181 := by norm_num
private theorem prime_227 : Nat.Prime 227 := by norm_num
private theorem prime_257 : Nat.Prime 257 := by norm_num
private theorem prime_271 : Nat.Prime 271 := by norm_num
private theorem prime_311 : Nat.Prime 311 := by norm_num
private theorem prime_433 : Nat.Prime 433 := by norm_num
private theorem prime_439 : Nat.Prime 439 := by norm_num
private theorem prime_509 : Nat.Prime 509 := by norm_num
private theorem prime_659 : Nat.Prime 659 := by norm_num
private theorem prime_773 : Nat.Prime 773 := by norm_num
private theorem prime_953 : Nat.Prime 953 := by norm_num
private theorem prime_1237 : Nat.Prime 1237 := by norm_num
private theorem prime_1297 : Nat.Prime 1297 := by norm_num
private theorem prime_1531 : Nat.Prime 1531 := by norm_num
private theorem prime_1663 : Nat.Prime 1663 := by norm_num
private theorem prime_1747 : Nat.Prime 1747 := by norm_num
private theorem prime_1933 : Nat.Prime 1933 := by norm_num
private theorem prime_2099 : Nat.Prime 2099 := by norm_num
private theorem prime_2207 : Nat.Prime 2207 := by norm_num
private theorem prime_3407 : Nat.Prime 3407 := by norm_num
private theorem prime_4201 : Nat.Prime 4201 := by norm_num
private theorem prime_6793 : Nat.Prime 6793 := by norm_num
private theorem prime_6833 : Nat.Prime 6833 := by norm_num
private theorem prime_8431 : Nat.Prime 8431 := by norm_num
private theorem prime_9059 : Nat.Prime 9059 := by norm_num
private theorem prime_10163 : Nat.Prime 10163 := by norm_num
private theorem prime_10273 : Nat.Prime 10273 := by norm_num
private theorem prime_11927 : Nat.Prime 11927 := by norm_num
private theorem prime_13127 : Nat.Prime 13127 := by norm_num
private theorem prime_17783 : Nat.Prime 17783 := by norm_num
private theorem prime_18757 : Nat.Prime 18757 := by norm_num

private theorem prime_20327 : Nat.Prime 20327 := by
  apply lucas_primality 20327 5
  · change (5 : ZMod 20327) ^ 20326 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 20327-1 = 2 * (10163) by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_10163] at hd
    rcases hd with rfl | rfl <;> norm_num only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_30497 : Nat.Prime 30497 := by
  apply lucas_primality 30497 3
  · change (3 : ZMod 30497) ^ 30496 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 30497-1 = 2 * (2 * (2 * (2 * (2 * (953))))) by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_953] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_36587 : Nat.Prime 36587 := by
  apply lucas_primality 36587 2
  · change (2 : ZMod 36587) ^ 36586 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 36587-1 = 2 * (11 * (1663)) by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_11, Nat.prime_dvd_prime_iff_eq hq prime_1663] at hd
    rcases hd with rfl | rfl | rfl <;> norm_num only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_37783 : Nat.Prime 37783 := by
  apply lucas_primality 37783 3
  · change (3 : ZMod 37783) ^ 37782 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 37783-1 = 2 * (3 * (3 * (2099))) by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_2099] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> norm_num only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_39541 : Nat.Prime 39541 := by
  apply lucas_primality 39541 2
  · change (2 : ZMod 39541) ^ 39540 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 39541-1 = 2 * (2 * (3 * (5 * (659)))) by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_5, Nat.prime_dvd_prime_iff_eq hq prime_659] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> norm_num only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_43891 : Nat.Prime 43891 := by
  apply lucas_primality 43891 3
  · change (3 : ZMod 43891) ^ 43890 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 43891-1 = 2 * (3 * (5 * (7 * (11 * (19))))) by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_5, Nat.prime_dvd_prime_iff_eq hq prime_7, Nat.prime_dvd_prime_iff_eq hq prime_11, Nat.prime_dvd_prime_iff_eq hq prime_19] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_57203 : Nat.Prime 57203 := by
  apply lucas_primality 57203 2
  · change (2 : ZMod 57203) ^ 57202 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 57203-1 = 2 * (37 * (773)) by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_37, Nat.prime_dvd_prime_iff_eq hq prime_773] at hd
    rcases hd with rfl | rfl | rfl <;> norm_num only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_112543 : Nat.Prime 112543 := by
  apply lucas_primality 112543 3
  · change (3 : ZMod 112543) ^ 112542 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 112543-1 = 2 * (3 * (18757)) by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_18757] at hd
    rcases hd with rfl | rfl | rfl <;> norm_num only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_114407 : Nat.Prime 114407 := by
  apply lucas_primality 114407 5
  · change (5 : ZMod 114407) ^ 114406 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 114407-1 = 2 * (57203) by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_57203] at hd
    rcases hd with rfl | rfl <;> norm_num only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_181001 : Nat.Prime 181001 := by
  apply lucas_primality 181001 3
  · change (3 : ZMod 181001) ^ 181000 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 181001-1 = 2 * (2 * (2 * (5 * (5 * (5 * (181)))))) by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_5, Nat.prime_dvd_prime_iff_eq hq prime_181] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_362003 : Nat.Prime 362003 := by
  apply lucas_primality 362003 2
  · change (2 : ZMod 362003) ^ 362002 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 362003-1 = 2 * (181001) by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_181001] at hd
    rcases hd with rfl | rfl <;> norm_num only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_541141 : Nat.Prime 541141 := by
  apply lucas_primality 541141 2
  · change (2 : ZMod 541141) ^ 541140 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 541141-1 = 2 * (2 * (3 * (5 * (29 * (311))))) by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_5, Nat.prime_dvd_prime_iff_eq hq prime_29, Nat.prime_dvd_prime_iff_eq hq prime_311] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_702257 : Nat.Prime 702257 := by
  apply lucas_primality 702257 3
  · change (3 : ZMod 702257) ^ 702256 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 702257-1 = 2 * (2 * (2 * (2 * (43891)))) by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_43891] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> norm_num only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_878089 : Nat.Prime 878089 := by
  apply lucas_primality 878089 17
  · change (17 : ZMod 878089) ^ 878088 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 878089-1 = 2 * (2 * (2 * (3 * (36587)))) by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_36587] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> norm_num only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_3414937 : Nat.Prime 3414937 := by
  apply lucas_primality 3414937 10
  · change (10 : ZMod 3414937) ^ 3414936 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 3414937-1 = 2 * (2 * (2 * (3 * (7 * (20327))))) by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_7, Nat.prime_dvd_prime_iff_eq hq prime_20327] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_5068043 : Nat.Prime 5068043 := by
  apply lucas_primality 5068043 2
  · change (2 : ZMod 5068043) ^ 5068042 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 5068043-1 = 2 * (7 * (362003)) by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_7, Nat.prime_dvd_prime_iff_eq hq prime_362003] at hd
    rcases hd with rfl | rfl | rfl <;> norm_num only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_6734017 : Nat.Prime 6734017 := by
  apply lucas_primality 6734017 5
  · change (5 : ZMod 6734017) ^ 6734016 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 6734017-1 = 2 * (2 * (2 * (2 * (2 * (2 * (3 * (3 * (3 * (3 * (3 * (433))))))))))) by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_433] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_6957311 : Nat.Prime 6957311 := by
  apply lucas_primality 6957311 7
  · change (7 : ZMod 6957311) ^ 6957310 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 6957311-1 = 2 * (5 * (53 * (13127))) by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_5, Nat.prime_dvd_prime_iff_eq hq prime_53, Nat.prime_dvd_prime_iff_eq hq prime_13127] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> norm_num only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_10805939 : Nat.Prime 10805939 := by
  apply lucas_primality 10805939 2
  · change (2 : ZMod 10805939) ^ 10805938 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 10805939-1 = 2 * (11 * (13 * (37783))) by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_11, Nat.prime_dvd_prime_iff_eq hq prime_13, Nat.prime_dvd_prime_iff_eq hq prime_37783] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> norm_num only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_13659749 : Nat.Prime 13659749 := by
  apply lucas_primality 13659749 2
  · change (2 : ZMod 13659749) ^ 13659748 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 13659749-1 = 2 * (2 * (3414937)) by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3414937] at hd
    rcases hd with rfl | rfl | rfl <;> norm_num only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_375035183 : Nat.Prime 375035183 := by
  apply lucas_primality 375035183 5
  · change (5 : ZMod 375035183) ^ 375035182 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 375035183-1 = 2 * (37 * (5068043)) by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_37, Nat.prime_dvd_prime_iff_eq hq prime_5068043] at hd
    rcases hd with rfl | rfl | rfl <;> norm_num only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_834439423 : Nat.Prime 834439423 := by
  apply lucas_primality 834439423 3
  · change (3 : ZMod 834439423) ^ 834439422 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 834439423-1 = 2 * (3 * (257 * (541141))) by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_257, Nat.prime_dvd_prime_iff_eq hq prime_541141] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> norm_num only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_8461300049 : Nat.Prime 8461300049 := by
  apply lucas_primality 8461300049 3
  · change (3 : ZMod 8461300049) ^ 8461300048 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 8461300049-1 = 2 * (2 * (2 * (2 * (101 * (439 * (11927)))))) by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_101, Nat.prime_dvd_prime_iff_eq hq prime_439, Nat.prime_dvd_prime_iff_eq hq prime_11927] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_18289234141 : Nat.Prime 18289234141 := by
  apply lucas_primality 18289234141 2
  · change (2 : ZMod 18289234141) ^ 18289234140 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 18289234141-1 = 2 * (2 * (3 * (5 * (103 * (1531 * (1933)))))) by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_5, Nat.prime_dvd_prime_iff_eq hq prime_103, Nat.prime_dvd_prime_iff_eq hq prime_1531, Nat.prime_dvd_prime_iff_eq hq prime_1933] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_640445420803 : Nat.Prime 640445420803 := by
  apply lucas_primality 640445420803 3
  · change (3 : ZMod 640445420803) ^ 640445420802 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 640445420803-1 = 2 * (3 * (11 * (11 * (131 * (6734017))))) by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_11, Nat.prime_dvd_prime_iff_eq hq prime_131, Nat.prime_dvd_prime_iff_eq hq prime_6734017] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_951040175333 : Nat.Prime 951040175333 := by
  apply lucas_primality 951040175333 2
  · change (2 : ZMod 951040175333) ^ 951040175332 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 951040175333-1 = 2 * (2 * (13 * (18289234141))) by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_13, Nat.prime_dvd_prime_iff_eq hq prime_18289234141] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> norm_num only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_39696343287323 : Nat.Prime 39696343287323 := by
  apply lucas_primality 39696343287323 2
  · change (2 : ZMod 39696343287323) ^ 39696343287322 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 39696343287323-1 = 2 * (23 * (71 * (1747 * (6957311)))) by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_23, Nat.prime_dvd_prime_iff_eq hq prime_71, Nat.prime_dvd_prime_iff_eq hq prime_1747, Nat.prime_dvd_prime_iff_eq hq prime_6957311] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> norm_num only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private theorem prime_1840798551252069113 : Nat.Prime 1840798551252069113 := by
  apply lucas_primality 1840798551252069113 3
  · change (3 : ZMod 1840798551252069113) ^ 1840798551252069112 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 1840798551252069113-1 = 2 * (2 * (2 * (11 * (11 * (1237 * (112543 * (13659749))))))) by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_11, Nat.prime_dvd_prime_iff_eq hq prime_1237, Nat.prime_dvd_prime_iff_eq hq prime_112543, Nat.prime_dvd_prime_iff_eq hq prime_13659749] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide


private theorem harmonic_eq_rec (n : ℕ) : harmonic n = (Nat.rec (motive := fun _ => ℚ) 0 (fun n x => x + (↑(n+1) : ℚ)⁻¹)) n := by
  induction n with
  | zero => exact harmonic_zero
  | succ n ih => rw [harmonic_succ, ih]

private theorem base_dvd_of_cube_dvd {q n : ℕ} (h : q^3 ∣ n) : q ∣ n :=
  (dvd_pow_self q (by decide : 3 ≠ 0)).trans h

private theorem case_3 (q : ℕ) (hq : q.Prime) : ¬ q^3 ∣ (harmonic (3-1)).num.natAbs := by
  rw [show (harmonic (3-1)).num.natAbs = 3 by rw [harmonic_eq_rec]; decide +kernel]
  intro h
  have hd := base_dvd_of_cube_dvd h
  have hd := (Nat.prime_dvd_prime_iff_eq hq prime_3).mp hd
  subst q
  revert h
  decide

private theorem case_5 (q : ℕ) (hq : q.Prime) : ¬ q^3 ∣ (harmonic (5-1)).num.natAbs := by
  rw [show (harmonic (5-1)).num.natAbs = 25 by rw [harmonic_eq_rec]; decide +kernel]
  intro h
  have hd := base_dvd_of_cube_dvd h
  rw [show 25 = 5 * (5) by decide] at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_5] at hd
  rcases hd with rfl | rfl <;> revert h <;> decide

private theorem case_7 (q : ℕ) (hq : q.Prime) : ¬ q^3 ∣ (harmonic (7-1)).num.natAbs := by
  rw [show (harmonic (7-1)).num.natAbs = 49 by rw [harmonic_eq_rec]; decide +kernel]
  intro h
  have hd := base_dvd_of_cube_dvd h
  rw [show 49 = 7 * (7) by decide] at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_7] at hd
  rcases hd with rfl | rfl <;> revert h <;> decide

private theorem case_11 (q : ℕ) (hq : q.Prime) : ¬ q^3 ∣ (harmonic (11-1)).num.natAbs := by
  rw [show (harmonic (11-1)).num.natAbs = 7381 by rw [harmonic_eq_rec]; decide +kernel]
  intro h
  have hd := base_dvd_of_cube_dvd h
  rw [show 7381 = 11 * (11 * (61)) by decide] at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_11, Nat.prime_dvd_prime_iff_eq hq prime_61] at hd
  rcases hd with rfl | rfl | rfl <;> revert h <;> decide

private theorem case_13 (q : ℕ) (hq : q.Prime) : ¬ q^3 ∣ (harmonic (13-1)).num.natAbs := by
  rw [show (harmonic (13-1)).num.natAbs = 86021 by rw [harmonic_eq_rec]; decide +kernel]
  intro h
  have hd := base_dvd_of_cube_dvd h
  rw [show 86021 = 13 * (13 * (509)) by decide] at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_13, Nat.prime_dvd_prime_iff_eq hq prime_509] at hd
  rcases hd with rfl | rfl | rfl <;> revert h <;> decide

private theorem case_17 (q : ℕ) (hq : q.Prime) : ¬ q^3 ∣ (harmonic (17-1)).num.natAbs := by
  rw [show (harmonic (17-1)).num.natAbs = 2436559 by rw [harmonic_eq_rec]; decide +kernel]
  intro h
  have hd := base_dvd_of_cube_dvd h
  rw [show 2436559 = 17 * (17 * (8431)) by decide] at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_17, Nat.prime_dvd_prime_iff_eq hq prime_8431] at hd
  rcases hd with rfl | rfl | rfl <;> revert h <;> decide

private theorem case_19 (q : ℕ) (hq : q.Prime) : ¬ q^3 ∣ (harmonic (19-1)).num.natAbs := by
  rw [show (harmonic (19-1)).num.natAbs = 14274301 by rw [harmonic_eq_rec]; decide +kernel]
  intro h
  have hd := base_dvd_of_cube_dvd h
  rw [show 14274301 = 19 * (19 * (39541)) by decide] at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_19, Nat.prime_dvd_prime_iff_eq hq prime_39541] at hd
  rcases hd with rfl | rfl | rfl <;> revert h <;> decide

private theorem case_23 (q : ℕ) (hq : q.Prime) : ¬ q^3 ∣ (harmonic (23-1)).num.natAbs := by
  rw [show (harmonic (23-1)).num.natAbs = 19093197 by rw [harmonic_eq_rec]; decide +kernel]
  intro h
  have hd := base_dvd_of_cube_dvd h
  rw [show 19093197 = 3 * (23 * (23 * (53 * (227)))) by decide] at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_23, Nat.prime_dvd_prime_iff_eq hq prime_53, Nat.prime_dvd_prime_iff_eq hq prime_227] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl <;> revert h <;> decide

private theorem case_29 (q : ℕ) (hq : q.Prime) : ¬ q^3 ∣ (harmonic (29-1)).num.natAbs := by
  rw [show (harmonic (29-1)).num.natAbs = 315404588903 by rw [harmonic_eq_rec]; decide +kernel]
  intro h
  have hd := base_dvd_of_cube_dvd h
  rw [show 315404588903 = 29 * (29 * (375035183)) by decide] at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_29, Nat.prime_dvd_prime_iff_eq hq prime_375035183] at hd
  rcases hd with rfl | rfl | rfl <;> revert h <;> decide

private theorem case_31 (q : ℕ) (hq : q.Prime) : ¬ q^3 ∣ (harmonic (31-1)).num.natAbs := by
  rw [show (harmonic (31-1)).num.natAbs = 9304682830147 by rw [harmonic_eq_rec]; decide +kernel]
  intro h
  have hd := base_dvd_of_cube_dvd h
  rw [show 9304682830147 = 31 * (31 * (53 * (10273 * (17783)))) by decide] at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_31, Nat.prime_dvd_prime_iff_eq hq prime_53, Nat.prime_dvd_prime_iff_eq hq prime_10273, Nat.prime_dvd_prime_iff_eq hq prime_17783] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl <;> revert h <;> decide

private theorem case_37 (q : ℕ) (hq : q.Prime) : ¬ q^3 ∣ (harmonic (37-1)).num.natAbs := by
  rw [show (harmonic (37-1)).num.natAbs = 54801925434709 by rw [harmonic_eq_rec]; decide +kernel]
  intro h
  have hd := base_dvd_of_cube_dvd h
  rw [show 54801925434709 = 37 * (37 * (1297 * (3407 * (9059)))) by decide] at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_37, Nat.prime_dvd_prime_iff_eq hq prime_1297, Nat.prime_dvd_prime_iff_eq hq prime_3407, Nat.prime_dvd_prime_iff_eq hq prime_9059] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl <;> revert h <;> decide

private theorem case_41 (q : ℕ) (hq : q.Prime) : ¬ q^3 ∣ (harmonic (41-1)).num.natAbs := by
  rw [show (harmonic (41-1)).num.natAbs = 2078178381193813 by rw [harmonic_eq_rec]; decide +kernel]
  intro h
  have hd := base_dvd_of_cube_dvd h
  rw [show 2078178381193813 = 41 * (41 * (114407 * (10805939))) by decide] at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_41, Nat.prime_dvd_prime_iff_eq hq prime_114407, Nat.prime_dvd_prime_iff_eq hq prime_10805939] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> revert h <;> decide

private theorem case_43 (q : ℕ) (hq : q.Prime) : ¬ q^3 ∣ (harmonic (43-1)).num.natAbs := by
  rw [show (harmonic (43-1)).num.natAbs = 12309312989335019 by rw [harmonic_eq_rec]; decide +kernel]
  intro h
  have hd := base_dvd_of_cube_dvd h
  rw [show 12309312989335019 = 7 * (43 * (43 * (951040175333))) by decide] at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_7, Nat.prime_dvd_prime_iff_eq hq prime_43, Nat.prime_dvd_prime_iff_eq hq prime_951040175333] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> revert h <;> decide

private theorem case_47 (q : ℕ) (hq : q.Prime) : ¬ q^3 ∣ (harmonic (47-1)).num.natAbs := by
  rw [show (harmonic (47-1)).num.natAbs = 5943339269060627227 by rw [harmonic_eq_rec]; decide +kernel]
  intro h
  have hd := base_dvd_of_cube_dvd h
  rw [show 5943339269060627227 = 47 * (47 * (4201 * (640445420803))) by decide] at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_47, Nat.prime_dvd_prime_iff_eq hq prime_4201, Nat.prime_dvd_prime_iff_eq hq prime_640445420803] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> revert h <;> decide

private theorem case_53 (q : ℕ) (hq : q.Prime) : ¬ q^3 ∣ (harmonic (53-1)).num.natAbs := by
  rw [show (harmonic (53-1)).num.natAbs = 14063600165435720745359 by rw [harmonic_eq_rec]; decide +kernel]
  intro h
  have hd := base_dvd_of_cube_dvd h
  rw [show 14063600165435720745359 = 53 * (53 * (6833 * (878089 * (834439423)))) by decide] at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_53, Nat.prime_dvd_prime_iff_eq hq prime_6833, Nat.prime_dvd_prime_iff_eq hq prime_878089, Nat.prime_dvd_prime_iff_eq hq prime_834439423] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl <;> revert h <;> decide

private theorem case_59 (q : ℕ) (hq : q.Prime) : ¬ q^3 ∣ (harmonic (59-1)).num.natAbs := by
  rw [show (harmonic (59-1)).num.natAbs = 254381445831833111660789 by rw [harmonic_eq_rec]; decide +kernel]
  intro h
  have hd := base_dvd_of_cube_dvd h
  rw [show 254381445831833111660789 = 59 * (59 * (271 * (6793 * (39696343287323)))) by decide] at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_59, Nat.prime_dvd_prime_iff_eq hq prime_271, Nat.prime_dvd_prime_iff_eq hq prime_6793, Nat.prime_dvd_prime_iff_eq hq prime_39696343287323] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl <;> revert h <;> decide

private theorem case_61 (q : ℕ) (hq : q.Prime) : ¬ q^3 ∣ (harmonic (61-1)).num.natAbs := by
  rw [show (harmonic (61-1)).num.natAbs = 15117092380124150817026911 by rw [harmonic_eq_rec]; decide +kernel]
  intro h
  have hd := base_dvd_of_cube_dvd h
  rw [show 15117092380124150817026911 = 61 * (61 * (2207 * (1840798551252069113))) by decide] at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_61, Nat.prime_dvd_prime_iff_eq hq prime_2207, Nat.prime_dvd_prime_iff_eq hq prime_1840798551252069113] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> revert h <;> decide

private theorem case_67 (q : ℕ) (hq : q.Prime) : ¬ q^3 ∣ (harmonic (67-1)).num.natAbs := by
  rw [show (harmonic (67-1)).num.natAbs = 209060999005535159677640233 by rw [harmonic_eq_rec]; decide +kernel]
  intro h
  have hd := base_dvd_of_cube_dvd h
  rw [show 209060999005535159677640233 = 67 * (67 * (257 * (30497 * (702257 * (8461300049))))) by decide] at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_67, Nat.prime_dvd_prime_iff_eq hq prime_257, Nat.prime_dvd_prime_iff_eq hq prime_30497, Nat.prime_dvd_prime_iff_eq hq prime_702257, Nat.prime_dvd_prime_iff_eq hq prime_8461300049] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> revert h <;> decide
/-- For every prime p from 3 through 67, the numerator of H_(p−1) is cube-free.
In particular the prime q may exceed the certified range without restriction. -/
theorem no_cube {p q : ℕ} (hp : p.Prime) (lo : 3 ≤ p) (hi : p ≤ 67) (hq : q.Prime) :
    ¬ q^3 ∣ (harmonic (p-1)).num.natAbs := by
  have cases : p ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67] : List ℕ) := by
    interval_cases p <;> first | decide | norm_num at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at cases
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case_3 q hq
  · exact case_5 q hq
  · exact case_7 q hq
  · exact case_11 q hq
  · exact case_13 q hq
  · exact case_17 q hq
  · exact case_19 q hq
  · exact case_23 q hq
  · exact case_29 q hq
  · exact case_31 q hq
  · exact case_37 q hq
  · exact case_41 q hq
  · exact case_43 q hq
  · exact case_47 q hq
  · exact case_53 q hq
  · exact case_59 q hq
  · exact case_61 q hq
  · exact case_67 q hq

end SmallSemiprimes

/-! Cube-free harmonic numerators for cofactors 2 through 71. The prime-only
result supplies 18 rows. The remaining rows have explicit factorizations into
certified primes. Lucas witnesses use binary exponentiation in ZMod p. -/
namespace CofactorRange


/-- Prime divisors of a product of certified primes occur in its factor list. -/
private theorem locate {q : ℕ} (hq : q.Prime) (L : List {p : ℕ // p.Prime})
    (hd : q ∣ (L.map Subtype.val).prod) : ∃ r ∈ L, q = r.val := by
  induction L with
  | nil => simp [hq.not_dvd_one] at hd
  | cons r L ih =>
    simp only [List.map_cons, List.prod_cons, hq.dvd_mul] at hd
    rcases hd with head | tail
    · exact ⟨r,List.mem_cons_self,(Nat.prime_dvd_prime_iff_eq hq r.property).mp head⟩
    · obtain ⟨b,hb,eq⟩ := ih tail
      exact ⟨b,List.mem_cons_of_mem _ hb,eq⟩

private theorem binary_eq {R : Type*} [Monoid R] (k : ℕ) (x : R) : npowBinRec k x = x^k := by
  induction k with
  | zero => rw [npowBinRec_zero,pow_zero]
  | succ k ih => rw [npowBinRec_succ,ih,pow_succ]

/-- Check a primitive-root witness using the certified factorization of n−1. -/
private theorem lucas (n g : ℕ) (L : List {p : ℕ // p.Prime})
    (factors : (L.map Subtype.val).prod = n-1)
    (power : npowBinRec (n-1) (g : ZMod n) = 1)
    (primitive : L.all (fun r => decide (npowBinRec ((n-1)/r.val) (g : ZMod n) ≠ 1)) = true) :
    n.Prime := by
  refine lucas_primality n (g : ZMod n) (by rwa [←binary_eq]) ?_
  intro q hq hd
  obtain ⟨r,hr,rfl⟩ := locate hq L (factors.symm ▸ hd)
  rw [←binary_eq]
  exact of_decide_eq_true (List.all_eq_true.mp primitive r hr)

private theorem p2 : Nat.Prime 2 := by norm_num

private theorem p3 : Nat.Prime 3 := by norm_num

private theorem p5 : Nat.Prime 5 := by norm_num

private theorem p7 : Nat.Prime 7 := by norm_num

private theorem p11 : Nat.Prime 11 := by norm_num

private theorem p13 : Nat.Prime 13 := by norm_num

private theorem p17 : Nat.Prime 17 := by norm_num

private theorem p19 : Nat.Prime 19 := by norm_num

private theorem p23 : Nat.Prime 23 := by norm_num

private theorem p29 : Nat.Prime 29 := by norm_num

private theorem p31 : Nat.Prime 31 := by norm_num

private theorem p37 : Nat.Prime 37 := by norm_num

private theorem p41 : Nat.Prime 41 := by norm_num

private theorem p43 : Nat.Prime 43 := by norm_num

private theorem p47 : Nat.Prime 47 := by norm_num

private theorem p53 : Nat.Prime 53 := by norm_num

private theorem p59 : Nat.Prime 59 := by norm_num

private theorem p61 : Nat.Prime 61 := by norm_num

private theorem p67 : Nat.Prime 67 := by norm_num

private theorem p71 : Nat.Prime 71 := by norm_num

private theorem p73 : Nat.Prime 73 := by norm_num

private theorem p79 : Nat.Prime 79 := by norm_num

private theorem p83 : Nat.Prime 83 := by norm_num

private theorem p89 : Nat.Prime 89 := by norm_num

private theorem p97 : Nat.Prime 97 := by norm_num

private theorem p107 : Nat.Prime 107 := by norm_num

private theorem p109 : Nat.Prime 109 := by norm_num

private theorem p127 : Nat.Prime 127 := by norm_num

private theorem p131 : Nat.Prime 131 := by norm_num

private theorem p137 : Nat.Prime 137 := by norm_num

private theorem p139 : Nat.Prime 139 := by norm_num

private theorem p149 : Nat.Prime 149 := by norm_num

private theorem p151 : Nat.Prime 151 := by norm_num

private theorem p163 : Nat.Prime 163 := by norm_num

private theorem p179 : Nat.Prime 179 := by norm_num

private theorem p191 : Nat.Prime 191 := by norm_num

private theorem p199 : Nat.Prime 199 := by norm_num

private theorem p211 : Nat.Prime 211 := by norm_num

private theorem p227 : Nat.Prime 227 := by norm_num

private theorem p229 : Nat.Prime 229 := by norm_num

private theorem p233 : Nat.Prime 233 := by norm_num

private theorem p239 : Nat.Prime 239 := by norm_num

private theorem p257 : Nat.Prime 257 := by norm_num

private theorem p263 : Nat.Prime 263 := by norm_num

private theorem p269 : Nat.Prime 269 := by norm_num

private theorem p281 : Nat.Prime 281 := by norm_num

private theorem p283 : Nat.Prime 283 := by norm_num

private theorem p293 : Nat.Prime 293 := by norm_num

private theorem p311 : Nat.Prime 311 := by norm_num

private theorem p313 : Nat.Prime 313 := by norm_num

private theorem p347 : Nat.Prime 347 := by norm_num

private theorem p349 : Nat.Prime 349 := by norm_num

private theorem p359 : Nat.Prime 359 := by norm_num

private theorem p373 : Nat.Prime 373 := by norm_num

private theorem p379 : Nat.Prime 379 := by norm_num

private theorem p389 : Nat.Prime 389 := by norm_num

private theorem p397 : Nat.Prime 397 := by norm_num

private theorem p487 : Nat.Prime 487 := by norm_num

private theorem p491 : Nat.Prime 491 := by norm_num

private theorem p503 : Nat.Prime 503 := by norm_num

private theorem p509 : Nat.Prime 509 := by norm_num

private theorem p521 : Nat.Prime 521 := by norm_num

private theorem p557 : Nat.Prime 557 := by norm_num

private theorem p577 : Nat.Prime 577 := by norm_num

private theorem p587 : Nat.Prime 587 := by norm_num

private theorem p599 : Nat.Prime 599 := by norm_num

private theorem p619 : Nat.Prime 619 := by norm_num

private theorem p719 : Nat.Prime 719 := by norm_num

private theorem p761 : Nat.Prime 761 := by norm_num

private theorem p769 : Nat.Prime 769 := by norm_num

private theorem p787 : Nat.Prime 787 := by norm_num

private theorem p809 : Nat.Prime 809 := by norm_num

private theorem p823 : Nat.Prime 823 := by norm_num

private theorem p853 : Nat.Prime 853 := by norm_num

private theorem p859 : Nat.Prime 859 := by norm_num

private theorem p863 : Nat.Prime 863 := by norm_num

private theorem p907 : Nat.Prime 907 := by norm_num

private theorem p911 : Nat.Prime 911 := by norm_num

private theorem p919 : Nat.Prime 919 := by norm_num

private theorem p941 : Nat.Prime 941 := by norm_num

private theorem p997 : Nat.Prime 997 := by norm_num

private theorem p1019 : Nat.Prime 1019 := by norm_num

private theorem p1049 : Nat.Prime 1049 := by norm_num

private theorem p1097 : Nat.Prime 1097 := by norm_num

private theorem p1117 : Nat.Prime 1117 := by norm_num

private theorem p1181 : Nat.Prime 1181 := by norm_num

private theorem p1201 : Nat.Prime 1201 := by norm_num

private theorem p1223 : Nat.Prime 1223 := by norm_num

private theorem p1279 : Nat.Prime 1279 := by norm_num

private theorem p1307 : Nat.Prime 1307 := by norm_num

private theorem p1327 : Nat.Prime 1327 := by norm_num

private theorem p1367 : Nat.Prime 1367 := by norm_num

private theorem p1423 : Nat.Prime 1423 := by norm_num

private theorem p1433 : Nat.Prime 1433 := by norm_num

private theorem p1439 : Nat.Prime 1439 := by norm_num

private theorem p1447 : Nat.Prime 1447 := by norm_num

private theorem p1483 : Nat.Prime 1483 := by norm_num

private theorem p1553 : Nat.Prime 1553 := by norm_num

private theorem p1933 : Nat.Prime 1933 := by norm_num

private theorem p1951 : Nat.Prime 1951 := by norm_num

private theorem p2063 : Nat.Prime 2063 := by norm_num

private theorem p2113 : Nat.Prime 2113 := by norm_num

private theorem p2137 : Nat.Prime 2137 := by norm_num

private theorem p2281 : Nat.Prime 2281 := by norm_num

private theorem p2287 : Nat.Prime 2287 := by norm_num

private theorem p2333 : Nat.Prime 2333 := by norm_num

private theorem p2347 : Nat.Prime 2347 := by norm_num

private theorem p2473 : Nat.Prime 2473 := by norm_num

private theorem p2503 : Nat.Prime 2503 := by norm_num

private theorem p2621 : Nat.Prime 2621 := by norm_num

private theorem p2699 : Nat.Prime 2699 := by norm_num

private theorem p2789 : Nat.Prime 2789 := by norm_num

private theorem p2791 : Nat.Prime 2791 := by norm_num

private theorem p2917 : Nat.Prime 2917 := by norm_num

private theorem p2939 : Nat.Prime 2939 := by norm_num

private theorem p2953 : Nat.Prime 2953 := by norm_num

private theorem p2999 : Nat.Prime 2999 := by norm_num

private theorem p3163 : Nat.Prime 3163 := by norm_num

private theorem p3583 : Nat.Prime 3583 := by norm_num

private theorem p3923 : Nat.Prime 3923 := by norm_num

private theorem p4423 : Nat.Prime 4423 := by norm_num

private theorem p4447 : Nat.Prime 4447 := by norm_num

private theorem p4463 : Nat.Prime 4463 := by norm_num

private theorem p4729 : Nat.Prime 4729 := by norm_num

private theorem p4759 : Nat.Prime 4759 := by norm_num

private theorem p4861 : Nat.Prime 4861 := by norm_num

private theorem p5039 : Nat.Prime 5039 := by norm_num

private theorem p5153 : Nat.Prime 5153 := by norm_num

private theorem p5531 : Nat.Prime 5531 := by norm_num

private theorem p5851 : Nat.Prime 5851 := by norm_num

private theorem p5953 : Nat.Prime 5953 := by norm_num

private theorem p6113 : Nat.Prime 6113 := by norm_num

private theorem p6173 : Nat.Prime 6173 := by norm_num

private theorem p6257 : Nat.Prime 6257 := by norm_num

private theorem p6673 : Nat.Prime 6673 := by norm_num

private theorem p6857 : Nat.Prime 6857 := by norm_num

private theorem p6871 : Nat.Prime 6871 := by norm_num

private theorem p6911 : Nat.Prime 6911 := by norm_num

private theorem p6947 : Nat.Prime 6947 := by norm_num

private theorem p7129 : Nat.Prime 7129 := by norm_num

private theorem p7853 : Nat.Prime 7853 := by norm_num

private theorem p8887 : Nat.Prime 8887 := by norm_num

private theorem p9103 : Nat.Prime 9103 := by norm_num

private theorem p9137 : Nat.Prime 9137 := by norm_num

private theorem p10267 : Nat.Prime 10267 := by norm_num

private theorem p10607 : Nat.Prime 10607 := by norm_num

private theorem p15919 : Nat.Prime 15919 := by norm_num

private theorem p16903 : Nat.Prime 16903 := 
  lucas 16903 3 [⟨2, p2⟩, ⟨3, p3⟩, ⟨3, p3⟩, ⟨3, p3⟩, ⟨313, p313⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p18979 : Nat.Prime 18979 := 
  lucas 18979 2 [⟨2, p2⟩, ⟨3, p3⟩, ⟨3163, p3163⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p19037 : Nat.Prime 19037 := 
  lucas 19037 2 [⟨2, p2⟩, ⟨2, p2⟩, ⟨4759, p4759⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p19463 : Nat.Prime 19463 := 
  lucas 19463 5 [⟨2, p2⟩, ⟨37, p37⟩, ⟨263, p263⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p19751 : Nat.Prime 19751 := 
  lucas 19751 7 [⟨2, p2⟩, ⟨5, p5⟩, ⟨5, p5⟩, ⟨5, p5⟩, ⟨79, p79⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p22037 : Nat.Prime 22037 := 
  lucas 22037 2 [⟨2, p2⟩, ⟨2, p2⟩, ⟨7, p7⟩, ⟨787, p787⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p22111 : Nat.Prime 22111 := 
  lucas 22111 6 [⟨2, p2⟩, ⟨3, p3⟩, ⟨5, p5⟩, ⟨11, p11⟩, ⟨67, p67⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p22271 : Nat.Prime 22271 := 
  lucas 22271 7 [⟨2, p2⟩, ⟨5, p5⟩, ⟨17, p17⟩, ⟨131, p131⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p22751 : Nat.Prime 22751 := 
  lucas 22751 21 [⟨2, p2⟩, ⟨5, p5⟩, ⟨5, p5⟩, ⟨5, p5⟩, ⟨7, p7⟩, ⟨13, p13⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p22811 : Nat.Prime 22811 := 
  lucas 22811 6 [⟨2, p2⟩, ⟨5, p5⟩, ⟨2281, p2281⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p23773 : Nat.Prime 23773 := 
  lucas 23773 5 [⟨2, p2⟩, ⟨2, p2⟩, ⟨3, p3⟩, ⟨7, p7⟩, ⟨283, p283⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p25033 : Nat.Prime 25033 := 
  lucas 25033 5 [⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨3, p3⟩, ⟨7, p7⟩, ⟨149, p149⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p26539 : Nat.Prime 26539 := 
  lucas 26539 2 [⟨2, p2⟩, ⟨3, p3⟩, ⟨4423, p4423⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p26683 : Nat.Prime 26683 := 
  lucas 26683 2 [⟨2, p2⟩, ⟨3, p3⟩, ⟨4447, p4447⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p26693 : Nat.Prime 26693 := 
  lucas 26693 2 [⟨2, p2⟩, ⟨2, p2⟩, ⟨6673, p6673⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p27539 : Nat.Prime 27539 := 
  lucas 27539 2 [⟨2, p2⟩, ⟨7, p7⟩, ⟨7, p7⟩, ⟨281, p281⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p29641 : Nat.Prime 29641 := 
  lucas 29641 7 [⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨3, p3⟩, ⟨5, p5⟩, ⟨13, p13⟩, ⟨19, p19⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p33493 : Nat.Prime 33493 := 
  lucas 33493 2 [⟨2, p2⟩, ⟨2, p2⟩, ⟨3, p3⟩, ⟨2791, p2791⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p39953 : Nat.Prime 39953 := 
  lucas 39953 3 [⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨11, p11⟩, ⟨227, p227⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p41143 : Nat.Prime 41143 := 
  lucas 41143 3 [⟨2, p2⟩, ⟨3, p3⟩, ⟨6857, p6857⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p41233 : Nat.Prime 41233 := 
  lucas 41233 5 [⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨3, p3⟩, ⟨859, p859⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p41467 : Nat.Prime 41467 := 
  lucas 41467 14 [⟨2, p2⟩, ⟨3, p3⟩, ⟨6911, p6911⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p47119 : Nat.Prime 47119 := 
  lucas 47119 3 [⟨2, p2⟩, ⟨3, p3⟩, ⟨7853, p7853⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p47137 : Nat.Prime 47137 := 
  lucas 47137 5 [⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨3, p3⟩, ⟨491, p491⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p49811 : Nat.Prime 49811 := 
  lucas 49811 6 [⟨2, p2⟩, ⟨5, p5⟩, ⟨17, p17⟩, ⟨293, p293⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p50423 : Nat.Prime 50423 := 
  lucas 50423 5 [⟨2, p2⟩, ⟨17, p17⟩, ⟨1483, p1483⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p53323 : Nat.Prime 53323 := 
  lucas 53323 2 [⟨2, p2⟩, ⟨3, p3⟩, ⟨8887, p8887⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p54121 : Nat.Prime 54121 := 
  lucas 54121 13 [⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨3, p3⟩, ⟨5, p5⟩, ⟨11, p11⟩, ⟨41, p41⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p59051 : Nat.Prime 59051 := 
  lucas 59051 10 [⟨2, p2⟩, ⟨5, p5⟩, ⟨5, p5⟩, ⟨1181, p1181⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p59981 : Nat.Prime 59981 := 
  lucas 59981 2 [⟨2, p2⟩, ⟨2, p2⟩, ⟨5, p5⟩, ⟨2999, p2999⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p61603 : Nat.Prime 61603 := 
  lucas 61603 2 [⟨2, p2⟩, ⟨3, p3⟩, ⟨10267, p10267⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p70537 : Nat.Prime 70537 := 
  lucas 70537 5 [⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨3, p3⟩, ⟨2939, p2939⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p76757 : Nat.Prime 76757 := 
  lucas 76757 2 [⟨2, p2⟩, ⟨2, p2⟩, ⟨31, p31⟩, ⟨619, p619⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p76943 : Nat.Prime 76943 := 
  lucas 76943 10 [⟨2, p2⟩, ⟨17, p17⟩, ⟨31, p31⟩, ⟨73, p73⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p79907 : Nat.Prime 79907 := 
  lucas 79907 2 [⟨2, p2⟩, ⟨39953, p39953⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p100363 : Nat.Prime 100363 := 
  lucas 100363 2 [⟨2, p2⟩, ⟨3, p3⟩, ⟨43, p43⟩, ⟨389, p389⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p104729 : Nat.Prime 104729 := 
  lucas 104729 12 [⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨13, p13⟩, ⟨19, p19⟩, ⟨53, p53⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p115399 : Nat.Prime 115399 := 
  lucas 115399 3 [⟨2, p2⟩, ⟨3, p3⟩, ⟨3, p3⟩, ⟨3, p3⟩, ⟨2137, p2137⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p117361 : Nat.Prime 117361 := 
  lucas 117361 17 [⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨3, p3⟩, ⟨3, p3⟩, ⟨5, p5⟩, ⟨163, p163⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p124739 : Nat.Prime 124739 := 
  lucas 124739 2 [⟨2, p2⟩, ⟨47, p47⟩, ⟨1327, p1327⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p133979 : Nat.Prime 133979 := 
  lucas 133979 2 [⟨2, p2⟩, ⟨13, p13⟩, ⟨5153, p5153⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p140473 : Nat.Prime 140473 := 
  lucas 140473 13 [⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨3, p3⟩, ⟨3, p3⟩, ⟨1951, p1951⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p141871 : Nat.Prime 141871 := 
  lucas 141871 6 [⟨2, p2⟩, ⟨3, p3⟩, ⟨5, p5⟩, ⟨4729, p4729⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p160697 : Nat.Prime 160697 := 
  lucas 160697 3 [⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨53, p53⟩, ⟨379, p379⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p173099 : Nat.Prime 173099 := 
  lucas 173099 2 [⟨2, p2⟩, ⟨23, p23⟩, ⟨53, p53⟩, ⟨71, p71⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p215087 : Nat.Prime 215087 := 
  lucas 215087 5 [⟨2, p2⟩, ⟨41, p41⟩, ⟨43, p43⟩, ⟨61, p61⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p232303 : Nat.Prime 232303 := 
  lucas 232303 3 [⟨2, p2⟩, ⟨3, p3⟩, ⟨7, p7⟩, ⟨5531, p5531⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p233557 : Nat.Prime 233557 := 
  lucas 233557 2 [⟨2, p2⟩, ⟨2, p2⟩, ⟨3, p3⟩, ⟨19463, p19463⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p233591 : Nat.Prime 233591 := 
  lucas 233591 13 [⟨2, p2⟩, ⟨5, p5⟩, ⟨7, p7⟩, ⟨47, p47⟩, ⟨71, p71⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p265333 : Nat.Prime 265333 := 
  lucas 265333 6 [⟨2, p2⟩, ⟨2, p2⟩, ⟨3, p3⟩, ⟨22111, p22111⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p267959 : Nat.Prime 267959 := 
  lucas 267959 17 [⟨2, p2⟩, ⟨133979, p133979⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p296729 : Nat.Prime 296729 := 
  lucas 296729 3 [⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨29, p29⟩, ⟨1279, p1279⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p374893 : Nat.Prime 374893 := 
  lucas 374893 5 [⟨2, p2⟩, ⟨2, p2⟩, ⟨3, p3⟩, ⟨7, p7⟩, ⟨4463, p4463⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p393929 : Nat.Prime 393929 := 
  lucas 393929 3 [⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨41, p41⟩, ⟨1201, p1201⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p396667 : Nat.Prime 396667 := 
  lucas 396667 3 [⟨2, p2⟩, ⟨3, p3⟩, ⟨3, p3⟩, ⟨22037, p22037⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p420809 : Nat.Prime 420809 := 
  lucas 420809 3 [⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨23, p23⟩, ⟨2287, p2287⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p467183 : Nat.Prime 467183 := 
  lucas 467183 5 [⟨2, p2⟩, ⟨233591, p233591⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p493399 : Nat.Prime 493399 := 
  lucas 493399 3 [⟨2, p2⟩, ⟨3, p3⟩, ⟨3, p3⟩, ⟨3, p3⟩, ⟨9137, p9137⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p535919 : Nat.Prime 535919 := 
  lucas 535919 13 [⟨2, p2⟩, ⟨267959, p267959⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p570553 : Nat.Prime 570553 := 
  lucas 570553 10 [⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨3, p3⟩, ⟨23773, p23773⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p583859 : Nat.Prime 583859 := 
  lucas 583859 6 [⟨2, p2⟩, ⟨11, p11⟩, ⟨26539, p26539⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p602179 : Nat.Prime 602179 := 
  lucas 602179 2 [⟨2, p2⟩, ⟨3, p3⟩, ⟨100363, p100363⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p619279 : Nat.Prime 619279 := 
  lucas 619279 3 [⟨2, p2⟩, ⟨3, p3⟩, ⟨11, p11⟩, ⟨11, p11⟩, ⟨853, p853⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p719773 : Nat.Prime 719773 := 
  lucas 719773 2 [⟨2, p2⟩, ⟨2, p2⟩, ⟨3, p3⟩, ⟨59981, p59981⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p737281 : Nat.Prime 737281 := 
  lucas 737281 11 [⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨3, p3⟩, ⟨3, p3⟩, ⟨5, p5⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p738937 : Nat.Prime 738937 := 
  lucas 738937 5 [⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨3, p3⟩, ⟨3, p3⟩, ⟨3, p3⟩, ⟨11, p11⟩, ⟨311, p311⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p765707 : Nat.Prime 765707 := 
  lucas 765707 2 [⟨2, p2⟩, ⟨349, p349⟩, ⟨1097, p1097⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p826171 : Nat.Prime 826171 := 
  lucas 826171 10 [⟨2, p2⟩, ⟨3, p3⟩, ⟨5, p5⟩, ⟨27539, p27539⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p829949 : Nat.Prime 829949 := 
  lucas 829949 2 [⟨2, p2⟩, ⟨2, p2⟩, ⟨7, p7⟩, ⟨29641, p29641⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p972409 : Nat.Prime 972409 := 
  lucas 972409 19 [⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨3, p3⟩, ⟨31, p31⟩, ⟨1307, p1307⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p1138979 : Nat.Prime 1138979 := 
  lucas 1138979 2 [⟨2, p2⟩, ⟨211, p211⟩, ⟨2699, p2699⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p1310999 : Nat.Prime 1310999 := 
  lucas 1310999 7 [⟨2, p2⟩, ⟨13, p13⟩, ⟨50423, p50423⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p1662779 : Nat.Prime 1662779 := 
  lucas 1662779 6 [⟨2, p2⟩, ⟨13, p13⟩, ⟨31, p31⟩, ⟨2063, p2063⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p1806221 : Nat.Prime 1806221 := 
  lucas 1806221 3 [⟨2, p2⟩, ⟨2, p2⟩, ⟨5, p5⟩, ⟨13, p13⟩, ⟨6947, p6947⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p2017817 : Nat.Prime 2017817 := 
  lucas 2017817 3 [⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨53, p53⟩, ⟨4759, p4759⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p2271571 : Nat.Prime 2271571 := 
  lucas 2271571 3 [⟨2, p2⟩, ⟨3, p3⟩, ⟨5, p5⟩, ⟨7, p7⟩, ⟨29, p29⟩, ⟨373, p373⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p2323031 : Nat.Prime 2323031 := 
  lucas 2323031 7 [⟨2, p2⟩, ⟨5, p5⟩, ⟨232303, p232303⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p2458433 : Nat.Prime 2458433 := 
  lucas 2458433 3 [⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨107, p107⟩, ⟨359, p359⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p2528129 : Nat.Prime 2528129 := 
  lucas 2528129 3 [⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨19751, p19751⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p3092213 : Nat.Prime 3092213 := 
  lucas 3092213 2 [⟨2, p2⟩, ⟨2, p2⟩, ⟨19, p19⟩, ⟨23, p23⟩, ⟨29, p29⟩, ⟨61, p61⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p4052549 : Nat.Prime 4052549 := 
  lucas 4052549 2 [⟨2, p2⟩, ⟨2, p2⟩, ⟨19, p19⟩, ⟨53323, p53323⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p4419869 : Nat.Prime 4419869 := 
  lucas 4419869 2 [⟨2, p2⟩, ⟨2, p2⟩, ⟨179, p179⟩, ⟨6173, p6173⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p4916867 : Nat.Prime 4916867 := 
  lucas 4916867 2 [⟨2, p2⟩, ⟨2458433, p2458433⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p4997287 : Nat.Prime 4997287 := 
  lucas 4997287 3 [⟨2, p2⟩, ⟨3, p3⟩, ⟨3, p3⟩, ⟨7, p7⟩, ⟨17, p17⟩, ⟨2333, p2333⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p5790529 : Nat.Prime 5790529 := 
  lucas 5790529 7 [⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨3, p3⟩, ⟨3, p3⟩, ⟨3, p3⟩, ⟨3, p3⟩, ⟨1117, p1117⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p6639593 : Nat.Prime 6639593 := 
  lucas 6639593 3 [⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨829949, p829949⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p6883523 : Nat.Prime 6883523 := 
  lucas 6883523 2 [⟨2, p2⟩, ⟨83, p83⟩, ⟨41467, p41467⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p7037587 : Nat.Prime 7037587 := 
  lucas 7037587 3 [⟨2, p2⟩, ⟨3, p3⟩, ⟨3, p3⟩, ⟨23, p23⟩, ⟨89, p89⟩, ⟨191, p191⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p7440427 : Nat.Prime 7440427 := 
  lucas 7440427 5 [⟨2, p2⟩, ⟨3, p3⟩, ⟨3, p3⟩, ⟨7, p7⟩, ⟨59051, p59051⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p10657573 : Nat.Prime 10657573 := 
  lucas 10657573 5 [⟨2, p2⟩, ⟨2, p2⟩, ⟨3, p3⟩, ⟨17, p17⟩, ⟨89, p89⟩, ⟨587, p587⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p10839223 : Nat.Prime 10839223 := 
  lucas 10839223 3 [⟨2, p2⟩, ⟨3, p3⟩, ⟨3, p3⟩, ⟨602179, p602179⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p11167027 : Nat.Prime 11167027 := 
  lucas 11167027 5 [⟨2, p2⟩, ⟨3, p3⟩, ⟨13, p13⟩, ⟨61, p61⟩, ⟨2347, p2347⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p12106903 : Nat.Prime 12106903 := 
  lucas 12106903 29 [⟨2, p2⟩, ⟨3, p3⟩, ⟨2017817, p2017817⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p12191269 : Nat.Prime 12191269 := 
  lucas 12191269 2 [⟨2, p2⟩, ⟨2, p2⟩, ⟨3, p3⟩, ⟨41, p41⟩, ⟨71, p71⟩, ⟨349, p349⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p15119021 : Nat.Prime 15119021 := 
  lucas 15119021 2 [⟨2, p2⟩, ⟨2, p2⟩, ⟨5, p5⟩, ⟨7, p7⟩, ⟨79, p79⟩, ⟨1367, p1367⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p18858053 : Nat.Prime 18858053 := 
  lucas 18858053 2 [⟨2, p2⟩, ⟨2, p2⟩, ⟨59, p59⟩, ⟨79907, p79907⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p19716649 : Nat.Prime 19716649 := 
  lucas 19716649 22 [⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨3, p3⟩, ⟨7, p7⟩, ⟨117361, p117361⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p23982193 : Nat.Prime 23982193 := 
  lucas 23982193 15 [⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨3, p3⟩, ⟨3, p3⟩, ⟨13, p13⟩, ⟨23, p23⟩, ⟨557, p557⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p30298249 : Nat.Prime 30298249 := 
  lucas 30298249 13 [⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨3, p3⟩, ⟨3, p3⟩, ⟨420809, p420809⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p33123641 : Nat.Prime 33123641 := 
  lucas 33123641 3 [⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨5, p5⟩, ⟨11, p11⟩, ⟨83, p83⟩, ⟨907, p907⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p48121523 : Nat.Prime 48121523 := 
  lucas 48121523 2 [⟨2, p2⟩, ⟨139, p139⟩, ⟨173099, p173099⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p52068077 : Nat.Prime 52068077 := 
  lucas 52068077 2 [⟨2, p2⟩, ⟨2, p2⟩, ⟨17, p17⟩, ⟨765707, p765707⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p116468393 : Nat.Prime 116468393 := 
  lucas 116468393 3 [⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨269, p269⟩, ⟨54121, p54121⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p144917011 : Nat.Prime 144917011 := 
  lucas 144917011 2 [⟨2, p2⟩, ⟨3, p3⟩, ⟨3, p3⟩, ⟨5, p5⟩, ⟨7, p7⟩, ⟨7, p7⟩, ⟨17, p17⟩, ⟨1933, p1933⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p165120491 : Nat.Prime 165120491 := 
  lucas 165120491 2 [⟨2, p2⟩, ⟨5, p5⟩, ⟨17, p17⟩, ⟨29, p29⟩, ⟨33493, p33493⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p188279071 : Nat.Prime 188279071 := 
  lucas 188279071 3 [⟨2, p2⟩, ⟨3, p3⟩, ⟨5, p5⟩, ⟨7, p7⟩, ⟨7, p7⟩, ⟨263, p263⟩, ⟨487, p487⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p197166491 : Nat.Prime 197166491 := 
  lucas 197166491 2 [⟨2, p2⟩, ⟨5, p5⟩, ⟨19716649, p19716649⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p311780263 : Nat.Prime 311780263 := 
  lucas 311780263 3 [⟨2, p2⟩, ⟨3, p3⟩, ⟨131, p131⟩, ⟨396667, p396667⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p312408463 : Nat.Prime 312408463 := 
  lucas 312408463 5 [⟨2, p2⟩, ⟨3, p3⟩, ⟨52068077, p52068077⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p361244201 : Nat.Prime 361244201 := 
  lucas 361244201 3 [⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨5, p5⟩, ⟨5, p5⟩, ⟨1806221, p1806221⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p490248359 : Nat.Prime 490248359 := 
  lucas 490248359 19 [⟨2, p2⟩, ⟨23, p23⟩, ⟨10657573, p10657573⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p587948341 : Nat.Prime 587948341 := 
  lucas 587948341 11 [⟨2, p2⟩, ⟨2, p2⟩, ⟨3, p3⟩, ⟨5, p5⟩, ⟨7, p7⟩, ⟨229, p229⟩, ⟨6113, p6113⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p932889413 : Nat.Prime 932889413 := 
  lucas 932889413 2 [⟨2, p2⟩, ⟨2, p2⟩, ⟨7, p7⟩, ⟨13, p13⟩, ⟨373, p373⟩, ⟨6871, p6871⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p980496719 : Nat.Prime 980496719 := 
  lucas 980496719 11 [⟨2, p2⟩, ⟨490248359, p490248359⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p1584864971 : Nat.Prime 1584864971 := 
  lucas 1584864971 6 [⟨2, p2⟩, ⟨5, p5⟩, ⟨13, p13⟩, ⟨12191269, p12191269⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p1739004133 : Nat.Prime 1739004133 := 
  lucas 1739004133 7 [⟨2, p2⟩, ⟨2, p2⟩, ⟨3, p3⟩, ⟨144917011, p144917011⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p2493837527 : Nat.Prime 2493837527 := 
  lucas 2493837527 5 [⟨2, p2⟩, ⟨25033, p25033⟩, ⟨49811, p49811⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p2802235993 : Nat.Prime 2802235993 := 
  lucas 2802235993 5 [⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨3, p3⟩, ⟨823, p823⟩, ⟨141871, p141871⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p4990290163 : Nat.Prime 4990290163 := 
  lucas 4990290163 2 [⟨2, p2⟩, ⟨3, p3⟩, ⟨11, p11⟩, ⟨13, p13⟩, ⟨31, p31⟩, ⟨373, p373⟩, ⟨503, p503⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p5236845613 : Nat.Prime 5236845613 := 
  lucas 5236845613 2 [⟨2, p2⟩, ⟨2, p2⟩, ⟨3, p3⟩, ⟨41143, p41143⟩, ⟨10607, p10607⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p5732623711 : Nat.Prime 5732623711 := 
  lucas 5732623711 3 [⟨2, p2⟩, ⟨3, p3⟩, ⟨3, p3⟩, ⟨5, p5⟩, ⟨11, p11⟩, ⟨5790529, p5790529⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p7114155007 : Nat.Prime 7114155007 := 
  lucas 7114155007 3 [⟨2, p2⟩, ⟨3, p3⟩, ⟨7, p7⟩, ⟨67, p67⟩, ⟨2528129, p2528129⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p8651605087 : Nat.Prime 8651605087 := 
  lucas 8651605087 3 [⟨2, p2⟩, ⟨3, p3⟩, ⟨3, p3⟩, ⟨3, p3⟩, ⟨997, p997⟩, ⟨160697, p160697⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p9509189827 : Nat.Prime 9509189827 := 
  lucas 9509189827 3 [⟨2, p2⟩, ⟨3, p3⟩, ⟨1584864971, p1584864971⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p11263884899 : Nat.Prime 11263884899 := 
  lucas 11263884899 2 [⟨2, p2⟩, ⟨7, p7⟩, ⟨7, p7⟩, ⟨23, p23⟩, ⟨4997287, p4997287⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p14256406777 : Nat.Prime 14256406777 := 
  lucas 14256406777 5 [⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨3, p3⟩, ⟨719, p719⟩, ⟨826171, p826171⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p14952756983 : Nat.Prime 14952756983 := 
  lucas 14952756983 5 [⟨2, p2⟩, ⟨393929, p393929⟩, ⟨18979, p18979⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p15088528003 : Nat.Prime 15088528003 := 
  lucas 15088528003 2 [⟨2, p2⟩, ⟨3, p3⟩, ⟨83, p83⟩, ⟨30298249, p30298249⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p20265500383 : Nat.Prime 20265500383 := 
  lucas 20265500383 3 [⟨2, p2⟩, ⟨3, p3⟩, ⟨29, p29⟩, ⟨116468393, p116468393⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p22450641299 : Nat.Prime 22450641299 := 
  lucas 22450641299 2 [⟨2, p2⟩, ⟨22751, p22751⟩, ⟨493399, p493399⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p32537259473 : Nat.Prime 32537259473 := 
  lucas 32537259473 3 [⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨1223, p1223⟩, ⟨1662779, p1662779⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p34395742267 : Nat.Prime 34395742267 := 
  lucas 34395742267 2 [⟨2, p2⟩, ⟨3, p3⟩, ⟨5732623711, p5732623711⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p46074271387 : Nat.Prime 46074271387 := 
  lucas 46074271387 3 [⟨2, p2⟩, ⟨3, p3⟩, ⟨11, p11⟩, ⟨13, p13⟩, ⟨17, p17⟩, ⟨37, p37⟩, ⟨59, p59⟩, ⟨1447, p1447⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p51862596437 : Nat.Prime 51862596437 := 
  lucas 51862596437 2 [⟨2, p2⟩, ⟨2, p2⟩, ⟨7, p7⟩, ⟨599, p599⟩, ⟨3092213, p3092213⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p137121586897 : Nat.Prime 137121586897 := 
  lucas 137121586897 15 [⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨3, p3⟩, ⟨7, p7⟩, ⟨83, p83⟩, ⟨4916867, p4916867⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p166944396769 : Nat.Prime 166944396769 := 
  lucas 166944396769 11 [⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨3, p3⟩, ⟨1739004133, p1739004133⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p199539368321 : Nat.Prime 199539368321 := 
  lucas 199539368321 11 [⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨5, p5⟩, ⟨311780263, p311780263⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p302847730177 : Nat.Prime 302847730177 := 
  lucas 302847730177 7 [⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨3, p3⟩, ⟨197166491, p197166491⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p388771681559 : Nat.Prime 388771681559 := 
  lucas 388771681559 7 [⟨2, p2⟩, ⟨13, p13⟩, ⟨14952756983, p14952756983⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p404111543383 : Nat.Prime 404111543383 := 
  lucas 404111543383 3 [⟨2, p2⟩, ⟨3, p3⟩, ⟨3, p3⟩, ⟨22450641299, p22450641299⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p1143656115619 : Nat.Prime 1143656115619 := 
  lucas 1143656115619 10 [⟨2, p2⟩, ⟨3, p3⟩, ⟨17, p17⟩, ⟨233, p233⟩, ⟨48121523, p48121523⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p2667653736673 : Nat.Prime 2667653736673 := 
  lucas 2667653736673 5 [⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨3, p3⟩, ⟨104729, p104729⟩, ⟨265333, p265333⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p2796839055313 : Nat.Prime 2796839055313 := 
  lucas 2796839055313 5 [⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨3, p3⟩, ⟨349, p349⟩, ⟨6257, p6257⟩, ⟨26683, p26683⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p2803439539063 : Nat.Prime 2803439539063 := 
  lucas 2803439539063 3 [⟨2, p2⟩, ⟨3, p3⟩, ⟨3, p3⟩, ⟨151, p151⟩, ⟨1433, p1433⟩, ⟨719773, p719773⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p3972038075069 : Nat.Prime 3972038075069 := 
  lucas 3972038075069 2 [⟨2, p2⟩, ⟨2, p2⟩, ⟨7, p7⟩, ⟨7, p7⟩, ⟨20265500383, p20265500383⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p4849338520597 : Nat.Prime 4849338520597 := 
  lucas 4849338520597 2 [⟨2, p2⟩, ⟨2, p2⟩, ⟨3, p3⟩, ⟨404111543383, p404111543383⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p5053480089727 : Nat.Prime 5053480089727 := 
  lucas 5053480089727 3 [⟨2, p2⟩, ⟨3, p3⟩, ⟨859, p859⟩, ⟨980496719, p980496719⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p7242209797127 : Nat.Prime 7242209797127 := 
  lucas 7242209797127 5 [⟨2, p2⟩, ⟨509, p509⟩, ⟨7114155007, p7114155007⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p7377985374587 : Nat.Prime 7377985374587 := 
  lucas 7377985374587 2 [⟨2, p2⟩, ⟨71, p71⟩, ⟨89, p89⟩, ⟨257, p257⟩, ⟨2271571, p2271571⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p17341889113207 : Nat.Prime 17341889113207 := 
  lucas 17341889113207 17 [⟨2, p2⟩, ⟨3, p3⟩, ⟨3, p3⟩, ⟨3, p3⟩, ⟨7, p7⟩, ⟨127, p127⟩, ⟨361244201, p361244201⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p27857943651007 : Nat.Prime 27857943651007 := 
  lucas 27857943651007 5 [⟨2, p2⟩, ⟨3, p3⟩, ⟨3, p3⟩, ⟨3, p3⟩, ⟨7, p7⟩, ⟨79, p79⟩, ⟨932889413, p932889413⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p49738708893463 : Nat.Prime 49738708893463 := 
  lucas 49738708893463 3 [⟨2, p2⟩, ⟨3, p3⟩, ⟨29, p29⟩, ⟨70537, p70537⟩, ⟨4052549, p4052549⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p90109775361961 : Nat.Prime 90109775361961 := 
  lucas 90109775361961 7 [⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨3, p3⟩, ⟨3, p3⟩, ⟨3, p3⟩, ⟨5, p5⟩, ⟨31, p31⟩, ⟨83, p83⟩, ⟨281, p281⟩, ⟨115399, p115399⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p578815152022967 : Nat.Prime 578815152022967 := 
  lucas 578815152022967 5 [⟨2, p2⟩, ⟨17, p17⟩, ⟨59, p59⟩, ⟨296729, p296729⟩, ⟨972409, p972409⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p801783708172019 : Nat.Prime 801783708172019 := 
  lucas 801783708172019 2 [⟨2, p2⟩, ⟨11, p11⟩, ⟨13, p13⟩, ⟨2803439539063, p2803439539063⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p4622681325241751 : Nat.Prime 4622681325241751 := 
  lucas 4622681325241751 7 [⟨2, p2⟩, ⟨5, p5⟩, ⟨5, p5⟩, ⟨5, p5⟩, ⟨389, p389⟩, ⟨76757, p76757⟩, ⟨619279, p619279⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p7906072761998941 : Nat.Prime 7906072761998941 := 
  lucas 7906072761998941 6 [⟨2, p2⟩, ⟨2, p2⟩, ⟨3, p3⟩, ⟨5, p5⟩, ⟨239, p239⟩, ⟨124739, p124739⟩, ⟨4419869, p4419869⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p13257017122183621 : Nat.Prime 13257017122183621 := 
  lucas 13257017122183621 2 [⟨2, p2⟩, ⟨2, p2⟩, ⟨3, p3⟩, ⟨5, p5⟩, ⟨79, p79⟩, ⟨2796839055313, p2796839055313⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p23478527213387461 : Nat.Prime 23478527213387461 := 
  lucas 23478527213387461 10 [⟨2, p2⟩, ⟨2, p2⟩, ⟨3, p3⟩, ⟨3, p3⟩, ⟨5, p5⟩, ⟨19, p19⟩, ⟨149, p149⟩, ⟨46074271387, p46074271387⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p85691034670497533 : Nat.Prime 85691034670497533 := 
  lucas 85691034670497533 2 [⟨2, p2⟩, ⟨2, p2⟩, ⟨769, p769⟩, ⟨27857943651007, p27857943651007⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p1482147120661095193 : Nat.Prime 1482147120661095193 := 
  lucas 1482147120661095193 5 [⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨3, p3⟩, ⟨89, p89⟩, ⟨61603, p61603⟩, ⟨11263884899, p11263884899⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p5604227960876353481 : Nat.Prime 5604227960876353481 := 
  lucas 5604227960876353481 3 [⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨5, p5⟩, ⟨7, p7⟩, ⟨5039, p5039⟩, ⟨3972038075069, p3972038075069⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p795398356293665458247 : Nat.Prime 795398356293665458247 := 
  lucas 795398356293665458247 5 [⟨2, p2⟩, ⟨11, p11⟩, ⟨17, p17⟩, ⟨269, p269⟩, ⟨7906072761998941, p7906072761998941⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p868007782669625826343 : Nat.Prime 868007782669625826343 := 
  lucas 868007782669625826343 5 [⟨2, p2⟩, ⟨3, p3⟩, ⟨19037, p19037⟩, ⟨233557, p233557⟩, ⟨32537259473, p32537259473⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p252476961434436524654789 : Nat.Prime 252476961434436524654789 := 
  lucas 252476961434436524654789 2 [⟨2, p2⟩, ⟨2, p2⟩, ⟨16903, p16903⟩, ⟨738937, p738937⟩, ⟨5053480089727, p5053480089727⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p21726234800220734433365291 : Nat.Prime 21726234800220734433365291 := 
  lucas 21726234800220734433365291 2 [⟨2, p2⟩, ⟨5, p5⟩, ⟨2503, p2503⟩, ⟨868007782669625826343, p868007782669625826343⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p928551009361054917576341971 : Nat.Prime 928551009361054917576341971 := 
  lucas 928551009361054917576341971 2 [⟨2, p2⟩, ⟨3, p3⟩, ⟨3, p3⟩, ⟨5, p5⟩, ⟨5851, p5851⟩, ⟨22271, p22271⟩, ⟨15119021, p15119021⟩, ⟨5236845613, p5236845613⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p42409610330030873613929048033 : Nat.Prime 42409610330030873613929048033 := 
  lucas 42409610330030873613929048033 3 [⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨2, p2⟩, ⟨61, p61⟩, ⟨21726234800220734433365291, p21726234800220734433365291⟩] (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem harmonic_eq_rec (n : ℕ) : harmonic n = (Nat.rec (motive := fun _ => ℚ) 0 (fun n x => x + (↑(n+1) : ℚ)⁻¹)) n := by
  induction n with
  | zero => exact harmonic_zero
  | succ n ih => rw [harmonic_succ,ih]

set_option maxRecDepth 32768 in
/-- Every numerator from H₁ through H₇₀ excludes the cube of every prime. -/
theorem no_cube {m q : ℕ} (lo : 2 ≤ m) (hi : m ≤ 71) (hq : q.Prime) :
    ¬ q^3 ∣ (harmonic (m-1)).num.natAbs := by
  let factorsFor : ℕ → List {p : ℕ // p.Prime}
    | 2 => []
    | 4 => [⟨11, p11⟩]
    | 6 => [⟨137, p137⟩]
    | 8 => [⟨3, p3⟩, ⟨11, p11⟩, ⟨11, p11⟩]
    | 9 => [⟨761, p761⟩]
    | 10 => [⟨7129, p7129⟩]
    | 12 => [⟨97, p97⟩, ⟨863, p863⟩]
    | 14 => [⟨29, p29⟩, ⟨43, p43⟩, ⟨919, p919⟩]
    | 15 => [⟨1049, p1049⟩, ⟨1117, p1117⟩]
    | 16 => [⟨29, p29⟩, ⟨41233, p41233⟩]
    | 18 => [⟨37, p37⟩, ⟨1138979, p1138979⟩]
    | 20 => [⟨37, p37⟩, ⟨7440427, p7440427⟩]
    | 21 => [⟨5, p5⟩, ⟨11167027, p11167027⟩]
    | 22 => [⟨18858053, p18858053⟩]
    | 24 => [⟨761, p761⟩, ⟨583859, p583859⟩]
    | 25 => [⟨5, p5⟩, ⟨577, p577⟩, ⟨467183, p467183⟩]
    | 26 => [⟨109, p109⟩, ⟨312408463, p312408463⟩]
    | 27 => [⟨34395742267, p34395742267⟩]
    | 28 => [⟨521, p521⟩, ⟨2789, p2789⟩, ⟨215087, p215087⟩]
    | 30 => [⟨43, p43⟩, ⟨43, p43⟩, ⟨4990290163, p4990290163⟩]
    | 32 => [⟨109, p109⟩, ⟨2667653736673, p2667653736673⟩]
    | 33 => [⟨2917, p2917⟩, ⟨535919, p535919⟩, ⟨374893, p374893⟩]
    | 34 => [⟨269, p269⟩, ⟨199539368321, p199539368321⟩]
    | 35 => [⟨3583, p3583⟩, ⟨15088528003, p15088528003⟩]
    | 36 => [⟨397, p397⟩, ⟨137121586897, p137121586897⟩]
    | 38 => [⟨188279071, p188279071⟩, ⟨10839223, p10839223⟩]
    | 39 => [⟨199, p199⟩, ⟨1019, p1019⟩, ⟨1439, p1439⟩, ⟨7037587, p7037587⟩]
    | 40 => [⟨737281, p737281⟩, ⟨2802235993, p2802235993⟩]
    | 42 => [⟨85691034670497533, p85691034670497533⟩]
    | 44 => [⟨140473, p140473⟩, ⟨570553, p570553⟩, ⟨6639593, p6639593⟩]
    | 45 => [⟨109, p109⟩, ⟨2113, p2113⟩, ⟨2953, p2953⟩, ⟨8651605087, p8651605087⟩]
    | 46 => [⟨1553, p1553⟩, ⟨22811, p22811⟩, ⟨166944396769, p166944396769⟩]
    | 48 => [⟨911, p911⟩, ⟨2621, p2621⟩, ⟨47137, p47137⟩, ⟨2493837527, p2493837527⟩]
    | 49 => [⟨7, p7⟩, ⟨2323031, p2323031⟩, ⟨17341889113207, p17341889113207⟩]
    | 50 => [⟨23982193, p23982193⟩, ⟨578815152022967, p578815152022967⟩]
    | 51 => [⟨61, p61⟩, ⟨587948341, p587948341⟩, ⟨388771681559, p388771681559⟩]
    | 52 => [⟨227, p227⟩, ⟨76943, p76943⟩, ⟨801783708172019, p801783708172019⟩]
    | 54 => [⟨941, p941⟩, ⟨795398356293665458247, p795398356293665458247⟩]
    | 55 => [⟨9103, p9103⟩, ⟨5953, p5953⟩, ⟨4622681325241751, p4622681325241751⟩]
    | 56 => [⟨51862596437, p51862596437⟩, ⟨4849338520597, p4849338520597⟩]
    | 57 => [⟨252476961434436524654789, p252476961434436524654789⟩]
    | 58 => [⟨26693, p26693⟩, ⟨1310999, p1310999⟩, ⟨7242209797127, p7242209797127⟩]
    | 60 => [⟨49738708893463, p49738708893463⟩, ⟨302847730177, p302847730177⟩]
    | 62 => [⟨165120491, p165120491⟩, ⟨5604227960876353481, p5604227960876353481⟩]
    | 63 => [⟨928551009361054917576341971, p928551009361054917576341971⟩]
    | 64 => [⟨347, p347⟩, ⟨809, p809⟩, ⟨47119, p47119⟩, ⟨23478527213387461, p23478527213387461⟩]
    | 65 => [⟨109, p109⟩, ⟨33123641, p33123641⟩, ⟨12106903, p12106903⟩, ⟨14256406777, p14256406777⟩]
    | 66 => [⟨2473, p2473⟩, ⟨3923, p3923⟩, ⟨4861, p4861⟩, ⟨13257017122183621, p13257017122183621⟩]
    | 68 => [⟨1423, p1423⟩, ⟨15919, p15919⟩, ⟨6883523, p6883523⟩, ⟨90109775361961, p90109775361961⟩]
    | 69 => [⟨9509189827, p9509189827⟩, ⟨1482147120661095193, p1482147120661095193⟩]
    | 70 => [⟨42409610330030873613929048033, p42409610330030873613929048033⟩]
    | 71 => [⟨71, p71⟩, ⟨71, p71⟩, ⟨7377985374587, p7377985374587⟩, ⟨1143656115619, p1143656115619⟩]
    | _ => []
  let additional : List ℕ :=
    [2, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 22, 24, 25, 26, 27, 28, 30, 32, 33, 34, 35, 36, 38, 39, 40, 42, 44, 45, 46, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 60, 62, 63, 64, 65, 66, 68, 69, 70, 71]
  let valid (m : ℕ) : Bool :=
    let n := ((Nat.rec (motive := fun _ => ℚ) 0 (fun n x => x + (↑(n+1) : ℚ)⁻¹)) (m-1)).num.natAbs
    let L := factorsFor m
    decide ((L.map Subtype.val).prod = n) && L.all (fun r => decide (¬r.val^3 ∣ n))
  have checked : additional.all valid = true := by
    clear * -
    decide +kernel +revert
  by_cases hp : m.Prime ∧ 3 ≤ m ∧ m ≤ 67
  · exact SmallSemiprimes.no_cube hp.1 hp.2.1 hp.2.2 hq
  have mem : m ∈ additional := by
    dsimp only [additional]
    interval_cases m <;> first | decide +kernel | exact (hp (by decide)).elim
  have h := List.all_eq_true.mp checked m mem
  dsimp only [valid] at h
  obtain ⟨eqn,free⟩ := Bool.and_eq_true_iff.mp h
  rw [harmonic_eq_rec]
  intro hd
  have fac := of_decide_eq_true eqn
  have hq' := (dvd_pow_self q (by decide : 3≠0)).trans hd
  obtain ⟨r,hr,rfl⟩ := locate hq (factorsFor m) (fac.symm ▸ hq')
  exact of_decide_eq_true (List.all_eq_true.mp free r hr) hd

end CofactorRange

namespace CofactorUnits

/-- With 2≤m≤71 the complementary harmonic numerator is cube-free, so the
A309397 condition fails throughout all infinite families m*q^a (prime q≥5). -/
theorem small_cofactor {m q a : ℕ} (lo : 2 ≤ m) (hi : m ≤ 71)
    (prime : q.Prime) (five : 5≤q) (ha : 0<a) :
    ¬(m*q^a)^2 ∣ OMA.S_oeis_a309397.harmonicNum (m*q^a-1) := by
  intro hit
  have bad := fixed_cofactor prime five lo ha hit
  rw [OMA.S_oeis_a309397.harmonicNum, OMA.R_oeis_a309397_R1.sum_eq_harmonic] at bad
  exact CofactorRange.no_cube lo hi prime bad

end CofactorUnits

namespace CofactorUnits

/-- Removing the full power of a prime at least five gives a cofactor
above 71 whose preceding harmonic numerator is divisible by the prime cubed. -/
theorem support_cofactor_gt_71 {n : ℕ} (hn : ¬IsPrimePow n)
    (hit : n^2 ∣ OMA.S_oeis_a309397.harmonicNum (n-1)) :
    ∀ p ∈ n.primeFactors, 5 ≤ p →
      71 < n / p^(n.factorization p) ∧
      p^3 ∣ OMA.S_oeis_a309397.harmonicNum (n / p^(n.factorization p)-1) := by
  intro p hmem five
  obtain ⟨hp, hdiv, hn0⟩ := Nat.mem_primeFactors.mp hmem
  let a := n.factorization p
  let m := n / p^a
  have ha : 0 < a := hp.factorization_pos_of_dvd hn0 hdiv
  have hm0 : 0 < m := Nat.ordCompl_pos p hn0
  have hm : m * p^a = n := Nat.div_mul_cancel (Nat.ordProj_dvd n p)
  have hm1 : m ≠ 1 := by
    intro h
    rw [h, one_mul] at hm
    exact hn ((isPrimePow_nat_iff n).2 ⟨p, a, hp, ha, hm⟩)
  have lo : 2 ≤ m := by omega
  have localHit : (m*p^a)^2 ∣ OMA.S_oeis_a309397.harmonicNum (m*p^a-1) := by
    simpa only [hm] using hit
  change 71 < m ∧ p^3 ∣ OMA.S_oeis_a309397.harmonicNum (m-1)
  exact ⟨lt_of_not_ge (fun hi => small_cofactor lo hi hp five ha localHit),
    fixed_cofactor hp five lo ha localHit⟩

/-- For distinct odd primes the smaller prime factor must exceed the
cube-free cofactor cutoff. -/
theorem semiprime_lower_gt_71 {p q : ℕ} (hq : q.Prime) (three : 3 ≤ p)
    (hlt : p < q) (hit : (p*q)^2 ∣ OMA.S_oeis_a309397.harmonicNum (p*q-1)) :
    71 < p := by
  have hfour : q ≠ 4 := by rintro rfl; norm_num at hq
  have five : 5 ≤ q := by omega
  apply lt_of_not_ge
  intro hi
  apply small_cofactor (q := q) (a := 1) (by omega : 2 ≤ p) hi hq five (by decide)
  simpa only [pow_one] using hit

/-- The semiprime test is equivalent to the two crossed cubic divisibilities
together with the necessary lower bound on the smaller prime. -/
theorem semiprime_iff_large_cross_cubes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (five : 5 ≤ p) (hlt : p < q) :
    (p*q)^2 ∣ OMA.S_oeis_a309397.harmonicNum (p*q-1) ↔
      71 < p ∧ p^3 ∣ OMA.S_oeis_a309397.harmonicNum (q-1) ∧
      q^3 ∣ OMA.S_oeis_a309397.harmonicNum (p-1) := by
  have cross := semiprime_iff p q hp hq five (by omega) hlt.ne
  exact ⟨fun h => ⟨semiprime_lower_gt_71 hq (by omega) hlt h, cross.mp h⟩,
    fun h => cross.mpr h.2⟩

end CofactorUnits

namespace HarmonicTree

/-- A sum of reciprocals of integers prime to the valuation prime is integral
at that prime, for any finite endpoint. -/
theorem raw_unit_nonnegative (p N : ℕ) [Fact p.Prime] :
    0 ≤ padicValRat p (∑ k ∈ (Finset.range N).filter (fun k => ¬ p ∣ k), (k:ℚ)⁻¹) := by
  apply Finset.sum_induction _ (fun r : ℚ => 0 ≤ padicValRat p r)
  · intro a b ha hb
    by_cases h : a + b = 0
    · simp [h]
    · exact (le_min ha hb).trans (padicValRat.min_le_padicValRat_add h)
  · simp
  · intro k hk
    have h : ¬ p ∣ k := (Finset.mem_filter.mp hk).2
    simp [padicValRat.inv, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd h]

theorem split_floor (p n : ℕ) (hp : 0<p) :
    harmonic n = harmonic (n/p)/(p:ℚ) + (∑ k ∈ (Finset.range (n+1)).filter (fun k => ¬p∣k), (k:ℚ)⁻¹) := by
  classical
  have harm (i : ℕ) : harmonic i = ∑ k ∈ Finset.range (i+1), (k:ℚ)⁻¹ := by
    simp [harmonic, Finset.sum_range_succ']
  rw [harm n, harm (n/p)]
  have part : ((Finset.range (n+1)).filter (p ∣ ·)) =
      (Finset.range (n/p+1)).image (p*·) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hlt, j, rfl⟩
      have hle : j*p ≤ n := by simpa only [mul_comm j p] using Nat.le_of_lt_succ hlt
      exact ⟨j, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hp).2 hle), rfl⟩
    · rintro ⟨j, hj, rfl⟩
      have hle := (Nat.le_div_iff_mul_le hp).1 (Nat.le_of_lt_succ hj)
      exact ⟨Nat.lt_succ_of_le (by simpa only [mul_comm j p] using hle), dvd_mul_right p j⟩
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n+1)) (p ∣ ·)]
  congr 1
  rw [part, Finset.sum_image (by intro a _ b _ eq; exact Nat.eq_of_mul_eq_mul_left hp eq),
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp [div_eq_mul_inv, mul_comm]

theorem exact_descent {p n : ℕ} (prime : p.Prime) (hn : p≤n)
    (h : padicValRat p (harmonic (n/p)) ≤ 0) :
    padicValRat p (harmonic n) = padicValRat p (harmonic (n/p))-1 := by
  let : Fact p.Prime := ⟨prime⟩
  let u : ℚ := ∑ k ∈ (Finset.range (n+1)).filter (fun k => ¬p∣k), (k:ℚ)⁻¹
  have u_pos : 0<u := by
    apply Finset.sum_pos' (fun k _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := prime.pos; omega), ?_⟩, ?_⟩
    · exact prime.not_dvd_one
    · norm_num
  have hs := (harmonic_pos (Nat.div_pos hn prime.pos).ne').ne'
  have ht := (harmonic_pos (show n≠0 by have := prime.pos; omega)).ne'
  have hp : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr prime.ne_zero
  have step : harmonic n = harmonic (n/p)/(p:ℚ) + u := split_floor p n prime.pos
  have divval : padicValRat p (harmonic (n/p)/(p:ℚ)) = padicValRat p (harmonic (n/p))-1 := by
    rw [padicValRat.div hs hp, padicValRat.self prime.one_lt]
  have hunit : 0 ≤ padicValRat p u := raw_unit_nonnegative p (n+1)
  have gap : padicValRat p (harmonic (n/p)/(p:ℚ)) < padicValRat p u := by omega
  rw [step, padicValRat.add_eq_of_lt (step ▸ ht) (div_ne_zero hs hp) u_pos.ne' gap, divval]

theorem descent {p n : ℕ} (prime : p.Prime) (hn : p≤n)
    (h : padicValRat p (harmonic (n/p)) ≤ 0) :
    padicValRat p (harmonic n) < 0 := by
  rw [exact_descent prime hn h]
  omega

theorem three_descend {n : ℕ} (hn : 3≤n) (h : padicValRat 3 (harmonic (n/3)) ≤ 0) :
    padicValRat 3 (harmonic n) < 0 :=
  descent Nat.prime_three hn h

end HarmonicTree

namespace HarmonicTree

/-- The three positive nodes of the base-three harmonic tree all have valuation one. -/
private theorem three_interior {n : ℕ} (h : n = 2 ∨ n = 7 ∨ n = 22) :
    padicValRat 3 (harmonic n) = 1 := by
  have hn : 0 < n := by omega
  have hz := (harmonic_pos hn.ne').ne'
  have hlow : 3 ^ 1 ∣ (harmonic n).num.natAbs := by
    rcases h with rfl | rfl | rfl <;> decide +kernel
  have hhigh : ¬ 3 ^ 2 ∣ (harmonic n).num.natAbs := by
    rcases h with rfl | rfl | rfl <;> decide +kernel
  have lo := (PrimeHarmonicLayers.num_iff (p := 3) hz (by decide : 0 < 1)).1 hlow
  have hi := (PrimeHarmonicLayers.num_iff (p := 3) hz (by decide : 0 < 2)).not.mp hhigh
  omega

/-- The other children of the root and of the three positive nodes have
nonpositive valuation. Each divisibility computation reduces in the kernel. -/
private theorem three_boundary {n : ℕ}
    (h : n = 1 ∨ n = 6 ∨ n = 8 ∨ n = 21 ∨ n = 23 ∨ n = 66 ∨ n = 67 ∨ n = 68) :
    padicValRat 3 (harmonic n) ≤ 0 := by
  have hn : 0 < n := by omega
  have hnum : ¬ 3 ^ 1 ∣ (harmonic n).num.natAbs := by
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have hi := (PrimeHarmonicLayers.num_iff (p := 3) (harmonic_pos hn.ne').ne'
    (by decide : 0 < 1)).not.mp hnum
  omega

/-- Eswarathasan–Levine and Boyd's finite harmonic tree at three. -/
theorem three_classification_of_descent
    (descend : ∀ n : ℕ, 3 ≤ n → padicValRat 3 (harmonic (n/3)) ≤ 0 →
      padicValRat 3 (harmonic n) < 0) (n : ℕ) :
    (0 < padicValRat 3 (harmonic n) ↔ n = 2 ∨ n = 7 ∨ n = 22) ∧
    padicValRat 3 (harmonic n) ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases inside : n = 2 ∨ n = 7 ∨ n = 22
    · have val := three_interior inside
      exact ⟨iff_of_true (by omega) inside, val.le⟩
    suffices bound : padicValRat 3 (harmonic n) ≤ 0 by
      exact ⟨iff_of_false (by omega) inside, by omega⟩
    by_cases hn : 3 ≤ n
    · by_cases active : 0 < padicValRat 3 (harmonic (n/3))
      · have previous := (ih (n/3) (Nat.div_lt_self (by omega) (by decide))).1.1 active
        exact three_boundary (by omega)
      · exact (descend n hn (by omega)).le
    · have small : n = 0 ∨ n = 1 := by omega
      rcases small with rfl | rfl
      · simp
      · exact three_boundary (Or.inl rfl)

/-- No multiple of three greater than one passes the square-divisibility test. -/
theorem three_exclusion_of_bound (bound : ∀ k : ℕ, padicValRat 3 (harmonic k) ≤ 1)
    {n : ℕ} (hn : 1 < n) (hd : 3 ∣ n) :
    ¬ n^2 ∣ OMA.S_oeis_a309397.harmonicNum (n-1) := by
  intro hit
  have small := (pow_dvd_pow_of_dvd hd 2).trans hit
  have big := (PrimeHarmonicLayers.harmonicNum_iff (p := 3) (by omega : 0 < n-1)
    (by decide : 0 < 2)).1 small
  have low := bound (n-1)
  omega

/-- Exactly three positive-index harmonic numbers have numerator divisible by three. -/
theorem three_classification (n : ℕ) :
    (0 < padicValRat 3 (harmonic n) ↔ n = 2 ∨ n = 7 ∨ n = 22) ∧
      padicValRat 3 (harmonic n) ≤ 1 :=
  three_classification_of_descent (fun _ => three_descend) n

/-- Every integer greater than one divisible by three fails the registered square test. -/
theorem three_exclusion {n : ℕ} (hn : 1 < n) (h : 3 ∣ n) :
    ¬ n^2 ∣ OMA.S_oeis_a309397.harmonicNum (n-1) :=
  three_exclusion_of_bound (fun k => (three_classification k).2) hn h

end HarmonicTree

def H1 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → 71 < p → p < q →
  q^3 ∣ OMA.S_oeis_a309397.harmonicNum (p-1) →
  ¬p^3 ∣ OMA.S_oeis_a309397.harmonicNum (q-1)

def H2 : Prop := ∀ n : ℕ, 3 < n → n.Coprime 6 → ¬n.Prime → ¬IsPrimePow n →
  (¬∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ n=p*q) →
  (∀ p ∈ n.primeFactors, let m := n/p^(n.factorization p)
    71 < m ∧ p^3 ∣ OMA.S_oeis_a309397.harmonicNum (m-1)) →
  ∃ p ∈ n.primeFactors,
    ¬p^(2*n.factorization p+1) ∣ OMA.S_oeis_a309397.harmonicNum (n/p-1)

private theorem five {n p : ℕ} (hc : n.Coprime 6) (hp : p.Prime) (hd : p∣n) : 5≤p := by
  have no : ¬p∣6 := fun h => hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hd h)
  by_contra! small
  interval_cases p <;> norm_num at *

/-- Cofactor reduction, with the 3-adic tree and the cubefree prefix supplied separately. -/
theorem assemble
    (three : ∀ n : ℕ, 3<n → 3∣n → ¬n^2 ∣ OMA.S_oeis_a309397.harmonicNum (n-1))
    (support : ∀ n : ℕ, 3<n → Odd n → ¬n.Prime → ¬IsPrimePow n →
      n^2 ∣ OMA.S_oeis_a309397.harmonicNum (n-1) →
      ∀ p ∈ n.primeFactors, 5≤p → let m := n / p^(n.factorization p)
        71 < m ∧ p^3 ∣ OMA.S_oeis_a309397.harmonicNum (m-1))
    (small : H1) (other : H2) : OMA.R_oeis_a309397_R1.H2 := by
  intro n hn odd comp npow hit
  have c2 : Nat.Coprime 2 n := Nat.prime_two.coprime_iff_not_dvd.mpr
    (by simpa only [← even_iff_two_dvd] using Nat.not_even_iff_odd.mpr odd)
  have c3 : Nat.Coprime 3 n := Nat.prime_three.coprime_iff_not_dvd.mpr
    (fun hd => three n hn hd hit)
  have cop : n.Coprime 6 := (c2.mul_left c3).symm
  by_cases sem : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p<q ∧ n=p*q
  · obtain ⟨p,q,prime,prime',lt,rfl⟩ := sem
    have pl := five cop prime (dvd_mul_right _ _)
    have ql := five cop prime' (dvd_mul_left _ _)
    obtain ⟨p3,q3⟩ := (CofactorUnits.semiprime_iff p q prime prime' pl ql lt.ne).1 hit
    by_cases first : 71 < p
    · exact small p q prime prime' first lt q3 p3
    · rw [OMA.S_oeis_a309397.harmonicNum, OMA.R_oeis_a309397_R1.sum_eq_harmonic] at q3
      exact CofactorRange.no_cube (by omega) (by omega) prime' q3
  · have necessary := (CofactorUnits.coprime_six_iff (by omega) cop comp).1 hit
    obtain ⟨p,mem,fail⟩ := other n hn cop comp npow sem (fun p mem =>
      support n hn odd comp npow hit p mem (five cop (Nat.prime_of_mem_primeFactors mem) (Nat.dvd_of_mem_primeFactors mem)))
    exact fail (necessary p mem)

theorem main : H1 → H2 → OMA.R_oeis_a309397_R1.H2 :=
  assemble (fun _ hn hd => HarmonicTree.three_exclusion (by omega) hd)
    (fun _ _ _ _ hn hit => CofactorUnits.support_cofactor_gt_71 hn hit)

end OMA.R_oeis_a309397_R1_H2_R1

