import OMAStatements.S_oeis_a274264
import Mathlib

noncomputable section

open scoped ArithmeticFunction.Moebius BigOperators Topology
open Filter Finset Nat Real

namespace OEISA274264

private lemma squarefree_indicator_eq_sum_moebius {k : ℕ} (hk : 1 ≤ k) :
    (if Squarefree k then (1 : ℝ) else 0) =
      ∑ d ∈ Icc 1 (Nat.sqrt k), if d ^ 2 ∣ k then ((μ d : ℤ) : ℝ) else 0 := by
  let S : Finset ℕ := k.primeFactors.filter fun p => p ^ 2 ∣ k
  let m : ℕ := ∏ p ∈ S, p
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => prime_of_mem_primeFactors (mem_filter.mp hp).1
  have hm_ne : m ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hS_prime p hp).ne_zero
  have hm_sqf : Squarefree m := by
    refine Nat.squarefree_iff_prime_squarefree.mpr fun q hq hqq => ?_
    have hq_dvd_m : q ∣ m := dvd_trans (dvd_mul_left q q) hqq
    obtain ⟨p, hpS, hqp⟩ := (hq.prime.dvd_finsetProd_iff (fun x => x)).mp hq_dvd_m
    have hpeq : q = p := (((hS_prime p hpS).dvd_iff_eq hq.ne_one).mp hqp).symm
    subst hpeq
    have hm_split : m = q * ∏ r ∈ S.erase q, r := (Finset.mul_prod_erase S id hpS).symm
    rw [hm_split] at hqq
    have hq_dvd_rest : q ∣ ∏ r ∈ S.erase q, r := (Nat.mul_dvd_mul_iff_left hq.pos).mp hqq
    obtain ⟨r, hr, hqr⟩ := (hq.prime.dvd_finsetProd_iff (fun x => x)).mp hq_dvd_rest
    have hr_prime := hS_prime r (mem_of_mem_erase hr)
    have hr_eq : r = q := (hr_prime.dvd_iff_eq hq.ne_one).mp hqr
    exact (ne_of_mem_erase hr) hr_eq
  have hm_sq_dvd : m ^ 2 ∣ k := by
    have hm_sq : m ^ 2 = ∏ p ∈ S, p ^ 2 := by simp only [m, Finset.prod_pow]
    rw [hm_sq]
    have hprod_dvd : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ^ 2 ∣ k) → (∏ p ∈ T, p ^ 2) ∣ k := by
      intro T hT
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a T ha ih =>
        rw [Finset.prod_insert ha]
        have ha_spec := hT a (mem_insert_self a T)
        have hT_spec : ∀ p ∈ T, p.Prime ∧ p ^ 2 ∣ k := fun p hp => hT p (mem_insert_of_mem hp)
        have hcop : Nat.Coprime (a ^ 2) (∏ p ∈ T, p ^ 2) := by
          refine Nat.Coprime.prod_right fun p hp => ?_
          have hpa : a ≠ p := fun h => ha (h ▸ hp)
          exact ((ha_spec.1.coprime_iff_not_dvd.mpr fun hd =>
            hpa ((Nat.prime_dvd_prime_iff_eq ha_spec.1 (hT_spec p hp).1).mp hd)).pow 2 2)
        exact hcop.mul_dvd_of_dvd_of_dvd ha_spec.2 (ih hT_spec)
    exact hprod_dvd S fun p hp => ⟨hS_prime p hp, (mem_filter.mp hp).2⟩
  have hmem_iff : ∀ d : ℕ, d ∈ (Icc 1 (Nat.sqrt k)).filter (fun d => d ^ 2 ∣ k ∧ Squarefree d) ↔
      d ∈ m.divisors := by
    intro d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd1, _⟩, hdk, hdsqf⟩
      have hd_ne : d ≠ 0 := by omega
      have hk_ne : k ≠ 0 := by omega
      refine ⟨?_, hm_ne⟩
      refine (Nat.factorization_le_iff_dvd hd_ne hm_ne).mp fun p => ?_
      have hfp := hdsqf.natFactorization_le_one p
      by_cases hfp0 : d.factorization p = 0
      · rw [hfp0]; exact Nat.zero_le _
      · have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hfp0)
        have hp_dvd_d : p ∣ d := hp_prime.dvd_iff_one_le_factorization hd_ne |>.mpr (by omega)
        have hp2_dvd_k : p ^ 2 ∣ k := dvd_trans (pow_dvd_pow_of_dvd hp_dvd_d 2) hdk
        have hpS : p ∈ S := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
          ⟨hp_prime, dvd_trans hp_dvd_d (dvd_trans (dvd_pow_self d (by omega)) hdk), hk_ne⟩,
          hp2_dvd_k⟩
        have hp_dvd_m : p ∣ m := Finset.dvd_prod_of_mem _ hpS
        have h1 : 1 ≤ m.factorization p := hp_prime.dvd_iff_one_le_factorization hm_ne |>.mp hp_dvd_m
        omega
    · rintro ⟨hdm, _⟩
      have hd_ne : d ≠ 0 := fun h => hm_ne (by simpa [h] using hdm)
      have hd_sq_k : d ^ 2 ∣ k := dvd_trans (pow_dvd_pow_of_dvd hdm 2) hm_sq_dvd
      have hd_le : d ≤ Nat.sqrt k := Nat.le_sqrt.mpr (by
        simpa [sq] using Nat.le_of_dvd hk hd_sq_k)
      exact ⟨⟨Nat.pos_of_ne_zero hd_ne, hd_le⟩, hd_sq_k, hm_sqf.squarefree_of_dvd hdm⟩
  have hsum_eq : (∑ d ∈ Icc 1 (Nat.sqrt k), if d ^ 2 ∣ k then ((μ d : ℤ) : ℝ) else 0) =
      ∑ d ∈ m.divisors, ((μ d : ℤ) : ℝ) := by
    have h1 : (∑ d ∈ Icc 1 (Nat.sqrt k), if d ^ 2 ∣ k then ((μ d : ℤ) : ℝ) else 0) =
        ∑ d ∈ (Icc 1 (Nat.sqrt k)).filter (fun d => d ^ 2 ∣ k ∧ Squarefree d),
          ((μ d : ℤ) : ℝ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij_ne_zero (fun d _ _ => d) ?_ ?_ ?_ ?_
      · intro d hd hnz
        have hd_mem := mem_filter.mp hd
        have hμ : μ d ≠ 0 := by
          intro hz
          exact hnz (by rw [hz]; simp)
        exact mem_filter.mpr ⟨hd_mem.1, hd_mem.2, ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hμ⟩
      · intro a _ _ b _ _ hab; exact hab
      · intro d hd hnz
        have hd_mem := mem_filter.mp hd
        exact ⟨d, mem_filter.mpr ⟨hd_mem.1, hd_mem.2.1⟩, hnz, rfl⟩
      · intro d _ _; rfl
    rw [h1, Finset.sum_congr (Finset.ext hmem_iff) fun _ _ => rfl]
  have hm_one_iff : m = 1 ↔ Squarefree k := by
    constructor
    · intro hm1
      refine Nat.squarefree_iff_prime_squarefree.mpr fun p hp hpp => ?_
      have hk_ne : k ≠ 0 := by omega
      have hpS : p ∈ S := mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hp, dvd_trans (dvd_mul_left p p) hpp, hk_ne⟩,
          by simpa [sq] using hpp⟩
      have hpm : p ∣ m := Finset.dvd_prod_of_mem _ hpS
      rw [hm1] at hpm
      exact hp.not_dvd_one hpm
    · intro hksqf
      have hS_empty : S = ∅ := by
        ext p
        simp only [S, mem_filter, Nat.mem_primeFactors, Finset.notMem_empty, iff_false, not_and]
        intro hp hp2
        exact (Nat.squarefree_iff_prime_squarefree.mp hksqf) p hp.1 (by simpa [sq] using hp2)
      simp [m, hS_empty]
  have hmob : (∑ d ∈ m.divisors, ((μ d : ℤ) : ℝ)) = if m = 1 then 1 else 0 := by
    have hZ : (∑ d ∈ m.divisors, (μ d : ℤ)) = if m = 1 then 1 else 0 := by
      have h := congrArg (fun f : ArithmeticFunction ℤ => f m) ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
      exact h
    exact_mod_cast hZ
  rw [hsum_eq, hmob]
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 (hm_one_iff.mpr h1))
  · exact False.elim (h1 (hm_one_iff.mp h2))
  · rfl

private lemma odd_sq_mod_eq_one {M d : ℕ} (hM : M = 4 ∨ M = 8) (hd : Odd d) : d ^ 2 % M = 1 := by
  obtain ⟨t, rfl⟩ := hd
  rcases even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · have heq : (2 * (s + s) + 1) ^ 2 = 8 * (2 * s ^ 2 + s) + 1 := by ring
    rcases hM with rfl | rfl <;> omega
  · have heq : (2 * (2 * s + 1) + 1) ^ 2 = 8 * (2 * s ^ 2 + 3 * s + 1) + 1 := by ring
    rcases hM with rfl | rfl <;> omega

private lemma card_Icc_filter_mod {M r X : ℕ} (hr0 : 1 ≤ r) (hrM : r < M) :
    |(((Icc 1 X).filter fun q => q % M = r).card : ℝ) - (X : ℝ) / (M : ℝ)| ≤ 1 := by
  have hMpos : 0 < M := by omega
  have hcard : ((Icc 1 X).filter fun q => q % M = r).card =
      if X < r then 0 else (X - r) / M + 1 := by
    split_ifs with hXr
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro q hq hqmod
      have hqle : q ≤ X := (mem_Icc.mp hq).2
      have hqr : r ≤ q := hqmod ▸ Nat.mod_le q M
      omega
    · have hrX : r ≤ X := not_lt.mp hXr
      have heq : (Icc 1 X).filter (fun q => q % M = r) =
          (Finset.range ((X - r) / M + 1)).image (fun t => M * t + r) := by
        ext q
        simp only [mem_filter, mem_Icc, mem_image, mem_range]
        constructor
        · rintro ⟨⟨hq1, hqX⟩, hmod⟩
          refine ⟨q / M, ?_, ?_⟩
          · have hqr : q = M * (q / M) + r := by
              have h := Nat.div_add_mod q M
              omega
            have hle : M * (q / M) ≤ X - r := by omega
            exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hMpos).mpr (by linarith))
          · have h := Nat.div_add_mod q M
            omega
        · rintro ⟨t, ht, rfl⟩
          refine ⟨⟨by omega, ?_⟩, by simp [Nat.add_mod, Nat.mod_eq_of_lt hrM]⟩
          have ht_le : t ≤ (X - r) / M := Nat.lt_succ_iff.mp ht
          have hmul : M * t ≤ M * ((X - r) / M) := Nat.mul_le_mul_left M ht_le
          have hdiv : M * ((X - r) / M) ≤ X - r := Nat.mul_div_le (X - r) M
          omega
      rw [heq, Finset.card_image_of_injective _ (fun a b hab => by
        have : M * a = M * b := by omega
        exact Nat.eq_of_mul_eq_mul_left hMpos this), Finset.card_range]
  rw [hcard]
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  split_ifs with hXr
  · rw [Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity), div_le_one hMr]
    have : X ≤ M := by omega
    exact_mod_cast this
  · have hrX : r ≤ X := not_lt.mp hXr
    have hdiv_le : (((X - r) / M : ℕ) : ℝ) ≤ ((X - r : ℕ) : ℝ) / (M : ℝ) :=
      Nat.cast_div_le
    have hlt_div : ((X - r : ℕ) : ℝ) / (M : ℝ) < (((X - r) / M : ℕ) : ℝ) + 1 := by
      have hdm : X - r < M * ((X - r) / M + 1) := by
        have := Nat.lt_div_mul_add hMpos (a := X - r)
        nlinarith [Nat.div_add_mod (X - r) M, Nat.mod_lt (X - r) hMpos]
      have hdmr : ((X - r : ℕ) : ℝ) < (M : ℝ) * ((((X - r) / M : ℕ) : ℝ) + 1) := by
        exact_mod_cast hdm
      exact (div_lt_iff₀ hMr).mpr (by linarith)
    have hr_cast : ((X - r : ℕ) : ℝ) = (X : ℝ) - (r : ℝ) := Nat.cast_sub hrX
    have hrr : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
    have hrM' : (r : ℝ) < (M : ℝ) := by exact_mod_cast hrM
    rw [hr_cast] at hdiv_le hlt_div
    rw [Nat.cast_add, Nat.cast_one, abs_le]
    constructor
    · have : (X : ℝ) / (M : ℝ) - 1 ≤ (((X - r) / M : ℕ) : ℝ) + 1 := by
        have : ((X : ℝ) - (r : ℝ)) / (M : ℝ) ≥ (X : ℝ) / (M : ℝ) - 1 := by
          rw [sub_div]
          have : (r : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hMr).mpr hrM'.le
          linarith
        linarith
      linarith
    · have : (((X - r) / M : ℕ) : ℝ) + 1 ≤ (X : ℝ) / (M : ℝ) + 1 := by
        have : ((X : ℝ) - (r : ℝ)) / (M : ℝ) ≤ (X : ℝ) / (M : ℝ) := by
          refine div_le_div_of_nonneg_right (by linarith) hMr.le
        linarith
      linarith

private def sqfModCard (M r N : ℕ) : ℕ :=
  ((Icc 1 N).filter fun k => Squarefree k ∧ k % M = r).card

private lemma sqfModCard_bound {M r N : ℕ} (hM : M = 4 ∨ M = 8) (hr0 : 1 ≤ r) (hrM : r < M)
    (hrodd : Odd r) (hN : 1 ≤ N) :
    |(sqfModCard M r N : ℝ) / (N : ℝ) -
        (1 / (M : ℝ)) * ∑ d ∈ (Icc 1 (Nat.sqrt N)).filter Odd, ((μ d : ℤ) : ℝ) / (d : ℝ) ^ 2| ≤
      2 * (Nat.sqrt N : ℝ) / (N : ℝ) := by
  have hMpos : 0 < M := by omega
  have hM_even : 2 ∣ M := by rcases hM with rfl | rfl <;> decide
  have hsum1 : (sqfModCard M r N : ℝ) =
      ∑ k ∈ (Icc 1 N).filter (· % M = r),
        ∑ d ∈ Icc 1 (Nat.sqrt N), if d ^ 2 ∣ k then ((μ d : ℤ) : ℝ) else 0 := by
    rw [sqfModCard]
    have hfilt : (Icc 1 N).filter (fun k => Squarefree k ∧ k % M = r) =
        ((Icc 1 N).filter (· % M = r)).filter Squarefree := by
      ext k; simp only [mem_filter]; tauto
    rw [hfilt, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_mem := mem_Icc.mp (mem_filter.mp hk).1
    have hsqrt_le : Nat.sqrt k ≤ Nat.sqrt N := Nat.sqrt_le_sqrt hk_mem.2
    have hind := squarefree_indicator_eq_sum_moebius hk_mem.1
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [hind]
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (a := 1) hsqrt_le) fun d hd hnd => ?_
    have hd_gt : Nat.sqrt k < d := by
      rw [mem_Icc] at hd hnd
      omega
    have hlt_sq : k < d ^ 2 := by
      have := Nat.lt_succ_sqrt k
      nlinarith
    have hndvd : ¬ d ^ 2 ∣ k := fun h => absurd (Nat.le_of_dvd hk_mem.1 h) (not_le.mpr hlt_sq)
    simp [hndvd]
  have hsum2 : (∑ k ∈ (Icc 1 N).filter (· % M = r),
        ∑ d ∈ Icc 1 (Nat.sqrt N), if d ^ 2 ∣ k then ((μ d : ℤ) : ℝ) else 0) =
      ∑ d ∈ (Icc 1 (Nat.sqrt N)).filter Odd,
        ((μ d : ℤ) : ℝ) * (((Icc 1 (N / d ^ 2)).filter (· % M = r)).card : ℝ) := by
    rw [Finset.sum_comm]
    have heven_zero : ∀ d ∈ Icc 1 (Nat.sqrt N), ¬ Odd d →
        (∑ k ∈ (Icc 1 N).filter (· % M = r), if d ^ 2 ∣ k then ((μ d : ℤ) : ℝ) else 0) = 0 := by
      intro d _ hd_not_odd
      have hd_even : 2 ∣ d := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hd_not_odd)
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk_mod : k % M = r := (mem_filter.mp hk).2
      have hk_odd : Odd k := by
        rw [← Nat.div_add_mod k M, hk_mod]
        obtain ⟨c, rfl⟩ := hM_even
        obtain ⟨t, rfl⟩ := hrodd
        exact ⟨c * (k / (2 * c)) + t, by ring⟩
      have hndvd : ¬ d ^ 2 ∣ k := by
        intro hdk
        have h2k : 2 ∣ k := dvd_trans (dvd_trans hd_even (dvd_pow_self d (by norm_num))) hdk
        exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h2k)) hk_odd
      simp [hndvd]
    rw [← Finset.sum_filter_of_ne (p := Odd) (fun d hd hne => by
      by_contra hnot
      exact hne (heven_zero d hd hnot))]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_mem := mem_filter.mp hd
    have hd1 : 1 ≤ d := (mem_Icc.mp hd_mem.1).1
    have hd_odd : Odd d := hd_mem.2
    have hdsq_mod : d ^ 2 % M = 1 := odd_sq_mod_eq_one hM hd_odd
    have hcard_bij : ((Icc 1 N).filter fun k => k % M = r ∧ d ^ 2 ∣ k).card =
        ((Icc 1 (N / d ^ 2)).filter (· % M = r)).card := by
      refine Finset.card_bij (fun k _ => k / d ^ 2) ?_ ?_ ?_
      · intro k hk
        simp only [mem_filter, mem_Icc] at hk ⊢
        obtain ⟨⟨hk1, hkN⟩, hkmod, hdk⟩ := hk
        refine ⟨⟨?_, (Nat.le_div_iff_mul_le (by positivity)).mpr (by nlinarith [Nat.mul_div_cancel' hdk])⟩, ?_⟩
        · exact Nat.div_pos (Nat.le_of_dvd hk1 hdk) (by positivity)
        · have hk_eq : d ^ 2 * (k / d ^ 2) = k := Nat.mul_div_cancel' hdk
          rw [← hk_eq, Nat.mul_mod, hdsq_mod, one_mul, Nat.mod_mod] at hkmod
          exact hkmod
      · intro a ha b hb hab
        have ha_dvd := (mem_filter.mp ha).2.2
        have hb_dvd := (mem_filter.mp hb).2.2
        rw [← Nat.mul_div_cancel' ha_dvd, ← Nat.mul_div_cancel' hb_dvd, hab]
      · intro q hq
        simp only [mem_filter, mem_Icc] at hq ⊢
        obtain ⟨⟨hq1, hqN⟩, hqmod⟩ := hq
        refine ⟨d ^ 2 * q, ⟨⟨by nlinarith,
            by nlinarith [(Nat.le_div_iff_mul_le (by positivity : 0 < d ^ 2)).mp hqN]⟩, ?_,
          dvd_mul_right _ _⟩, Nat.mul_div_cancel_left q (by positivity)⟩
        rw [Nat.mul_mod, hdsq_mod, one_mul, Nat.mod_mod, hqmod]
    have hsum_d : (∑ k ∈ (Icc 1 N).filter (· % M = r), if d ^ 2 ∣ k then ((μ d : ℤ) : ℝ) else 0) =
        ((μ d : ℤ) : ℝ) * (((Icc 1 N).filter fun k => k % M = r ∧ d ^ 2 ∣ k).card : ℝ) := by
      have hfil : ((Icc 1 N).filter (· % M = r)).filter (d ^ 2 ∣ ·) =
          (Icc 1 N).filter fun k => k % M = r ∧ d ^ 2 ∣ k := by
        ext k; simp [and_assoc]
      rw [← Finset.sum_filter, hfil, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hsum_d, hcard_bij]
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  have herr_sum : |∑ d ∈ (Icc 1 (Nat.sqrt N)).filter Odd,
      (((μ d : ℤ) : ℝ) * (((Icc 1 (N / d ^ 2)).filter (· % M = r)).card : ℝ) -
        ((μ d : ℤ) : ℝ) * ((N : ℝ) / ((M : ℝ) * (d : ℝ) ^ 2)))| ≤
      2 * (Nat.sqrt N : ℝ) := by
    calc
      |∑ d ∈ (Icc 1 (Nat.sqrt N)).filter Odd,
          (((μ d : ℤ) : ℝ) * (((Icc 1 (N / d ^ 2)).filter (· % M = r)).card : ℝ) -
            ((μ d : ℤ) : ℝ) * ((N : ℝ) / ((M : ℝ) * (d : ℝ) ^ 2)))|
          ≤ ∑ d ∈ (Icc 1 (Nat.sqrt N)).filter Odd,
              |((μ d : ℤ) : ℝ) * (((Icc 1 (N / d ^ 2)).filter (· % M = r)).card : ℝ) -
                ((μ d : ℤ) : ℝ) * ((N : ℝ) / ((M : ℝ) * (d : ℝ) ^ 2))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ (Icc 1 (Nat.sqrt N)).filter Odd, (2 : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 : 1 ≤ d := (mem_Icc.mp (mem_filter.mp hd).1).1
        have hμ : |((μ d : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
        have hcard_err := card_Icc_filter_mod (M := M) (r := r) (X := N / d ^ 2) hr0 hrM
        have hdiv_err : |((N / d ^ 2 : ℕ) : ℝ) - (N : ℝ) / (d : ℝ) ^ 2| ≤ 1 := by
          have hd2_pos : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
          have h1 : ((N / d ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) ^ 2 := by
            rw [← Nat.cast_pow]
            exact Nat.cast_div_le
          have h2 : (N : ℝ) / (d : ℝ) ^ 2 < ((N / d ^ 2 : ℕ) : ℝ) + 1 := by
            have hlt : N < d ^ 2 * (N / d ^ 2 + 1) := by
              have := Nat.div_add_mod N (d ^ 2)
              have hmod := Nat.mod_lt N (by positivity : 0 < d ^ 2)
              nlinarith
            have hltr : (N : ℝ) < (d : ℝ) ^ 2 * (((N / d ^ 2 : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
            exact (div_lt_iff₀ hd2_pos).mpr (by linarith)
          rw [abs_le]
          constructor <;> linarith
        have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMpos
        have hterm : |(((Icc 1 (N / d ^ 2)).filter (· % M = r)).card : ℝ) -
            (N : ℝ) / ((M : ℝ) * (d : ℝ) ^ 2)| ≤ 2 := by
          have hsplit : (((Icc 1 (N / d ^ 2)).filter (· % M = r)).card : ℝ) -
              (N : ℝ) / ((M : ℝ) * (d : ℝ) ^ 2) =
              ((((Icc 1 (N / d ^ 2)).filter (· % M = r)).card : ℝ) - ((N / d ^ 2 : ℕ) : ℝ) / (M : ℝ)) +
              (((N / d ^ 2 : ℕ) : ℝ) - (N : ℝ) / (d : ℝ) ^ 2) / (M : ℝ) := by
            field_simp
            ring
          rw [hsplit]
          calc
            |_ + _| ≤ |(((Icc 1 (N / d ^ 2)).filter (· % M = r)).card : ℝ) -
                ((N / d ^ 2 : ℕ) : ℝ) / (M : ℝ)| +
                |(((N / d ^ 2 : ℕ) : ℝ) - (N : ℝ) / (d : ℝ) ^ 2) / (M : ℝ)| := abs_add_le _ _
            _ ≤ 1 + (|((N / d ^ 2 : ℕ) : ℝ) - (N : ℝ) / (d : ℝ) ^ 2| / (M : ℝ)) := by
              rw [abs_div, abs_of_pos hMr]
              exact add_le_add hcard_err le_rfl
            _ ≤ 1 + 1 / 1 := by
              refine add_le_add le_rfl ?_
              exact div_le_div₀ zero_le_one hdiv_err zero_lt_one hMge1
            _ = 2 := by norm_num
        rw [← mul_sub, abs_mul]
        calc
          |((μ d : ℤ) : ℝ)| * |_ - _| ≤ 1 * 2 :=
            mul_le_mul hμ hterm (abs_nonneg _) zero_le_one
          _ = 2 := one_mul 2
      _ = (((Icc 1 (Nat.sqrt N)).filter Odd).card : ℝ) * 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Nat.sqrt N : ℝ) * 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
        have hle : ((Icc 1 (Nat.sqrt N)).filter Odd).card ≤ (Icc 1 (Nat.sqrt N)).card :=
          Finset.card_filter_le _ _
        have hcard_icc : (Icc 1 (Nat.sqrt N)).card = Nat.sqrt N := by simp
        exact_mod_cast hle.trans_eq hcard_icc
      _ = 2 * (Nat.sqrt N : ℝ) := mul_comm _ _
  have hmain_eq : (sqfModCard M r N : ℝ) / (N : ℝ) -
      (1 / (M : ℝ)) * ∑ d ∈ (Icc 1 (Nat.sqrt N)).filter Odd, ((μ d : ℤ) : ℝ) / (d : ℝ) ^ 2 =
      (∑ d ∈ (Icc 1 (Nat.sqrt N)).filter Odd,
        (((μ d : ℤ) : ℝ) * (((Icc 1 (N / d ^ 2)).filter (· % M = r)).card : ℝ) -
          ((μ d : ℤ) : ℝ) * ((N : ℝ) / ((M : ℝ) * (d : ℝ) ^ 2)))) / (N : ℝ) := by
    rw [hsum1, hsum2, Finset.sum_sub_distrib, sub_div]
    congr 1
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ => ?_
    field_simp
  rw [hmain_eq, abs_div, abs_of_pos hNr]
  exact div_le_div_of_nonneg_right herr_sum hNr.le

private def mobTerm (d : ℕ) : ℝ := ((μ d : ℤ) : ℝ) / (d : ℝ) ^ 2

private lemma summable_norm_mobTerm : Summable fun d : ℕ => ‖mobTerm d‖ := by
  refine Summable.of_nonneg_of_le (fun d => norm_nonneg _) (fun d => ?_) hasSum_zeta_two.summable
  rw [mobTerm, Real.norm_eq_abs, abs_div, abs_sq]
  have hμ : |((μ d : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  exact div_le_div_of_nonneg_right hμ (sq_nonneg _)

private lemma summable_mobTerm : Summable mobTerm := summable_norm_mobTerm.of_norm

private lemma tsum_mobTerm : ∑' d : ℕ, mobTerm d = 6 / Real.pi ^ 2 := by
  let g (m : ℕ) : ℝ := 1 / (m : ℝ) ^ 2
  have hg_sum : Summable g := hasSum_zeta_two.summable
  have hg_norm : Summable fun m : ℕ => ‖g m‖ := by
    have hge : (fun m : ℕ => ‖g m‖) = g :=
      funext fun m => Real.norm_of_nonneg (by dsimp [g]; positivity)
    rw [hge]
    exact hg_sum
  have hprod_sum : Summable fun p : ℕ × ℕ => mobTerm p.1 * g p.2 :=
    summable_mul_of_summable_norm summable_norm_mobTerm hg_norm
  have hmul_tsum : (∑' d : ℕ, mobTerm d) * (∑' m : ℕ, g m) =
      ∑' p : ℕ × ℕ, mobTerm p.1 * g p.2 :=
    summable_mobTerm.tsum_mul_tsum hg_sum hprod_sum
  let P : Type := { p : ℕ × ℕ // 1 ≤ p.1 ∧ 1 ≤ p.2 }
  let D : Type := Σ n : ℕ, { d : ℕ // d ∈ n.divisors }
  have mk_eq : ∀ {a b : ℕ}, a = b →
      ∀ {x : { d : ℕ // d ∈ a.divisors }} {y : { d : ℕ // d ∈ b.divisors }},
        (x : ℕ) = (y : ℕ) → (⟨a, x⟩ : D) = ⟨b, y⟩ := by
    rintro a b rfl ⟨x, hx⟩ ⟨y, hy⟩ hxy
    congr 1
    exact Subtype.ext hxy
  let e : D ≃ P :=
    { toFun := fun ⟨n, ⟨d, hd⟩⟩ =>
        have hn : 0 < n := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2
        have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
        have hq0 : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)) hd0
        ⟨(d, n / d), hd0, hq0⟩
      invFun := fun ⟨⟨d, m⟩, hd, hm⟩ =>
        ⟨d * m, ⟨d, Nat.mem_divisors.mpr ⟨dvd_mul_right d m, Nat.mul_ne_zero (by omega) (by omega)⟩⟩⟩
      left_inv := by
        rintro ⟨n, ⟨d, hd⟩⟩
        exact mk_eq (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)) rfl
      right_inv := by
        rintro ⟨⟨d, m⟩, hd, hm⟩
        ext <;> simp [Nat.mul_div_cancel_left _ (by omega : 0 < d)] }
  have hsupp : Function.support (fun p : ℕ × ℕ => mobTerm p.1 * g p.2) ⊆
      { p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 } := by
    rintro ⟨a, b⟩ hab
    have hne : mobTerm a * g b ≠ 0 := hab
    have ha : a ≠ 0 := fun h => hne (by simp [mobTerm, h])
    have hb : b ≠ 0 := fun h => hne (by simp [g, h])
    exact ⟨Nat.pos_of_ne_zero ha, Nat.pos_of_ne_zero hb⟩
  have htsum_sub : (∑' p : ℕ × ℕ, mobTerm p.1 * g p.2) =
      ∑' p : P, mobTerm p.1.1 * g p.1.2 :=
    (tsum_subtype_eq_of_support_subset hsupp).symm
  have hD_sum : Summable fun x : D => mobTerm (e x).1.1 * g (e x).1.2 :=
    (e.summable_iff).mpr (hprod_sum.subtype _)
  have htsum_D : (∑' p : P, mobTerm p.1.1 * g p.1.2) =
      ∑' n : ℕ, ∑ d ∈ n.divisors, mobTerm d * g (n / d) := by
    rw [← e.tsum_eq]
    rw [hD_sum.tsum_sigma']
    · refine tsum_congr fun n => ?_
      rw [← Finset.sum_finset_coe, tsum_fintype]
      exact Fintype.sum_congr _ _ fun ⟨d, hd⟩ => rfl
    · exact fun _ => Summable.of_finite
  have hinner_eq : ∀ n : ℕ, (∑ d ∈ n.divisors, mobTerm d * g (n / d)) =
      if n = 1 then (1 : ℝ) else 0 := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hterm : ∀ d ∈ n.divisors, mobTerm d * g (n / d) = ((μ d : ℤ) : ℝ) / (n : ℝ) ^ 2 := by
        intro d hd
        have hd_ne : d ≠ 0 := (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd)
          (Nat.pos_of_ne_zero hn0)).ne'
        have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
        simp only [mobTerm, g]
        rw [Nat.cast_div hd_dvd (Nat.cast_ne_zero.mpr hd_ne)]
        have hd_nz : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_ne
        have hn_nz : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
        field_simp
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
      have hZ : (∑ d ∈ n.divisors, (μ d : ℤ)) = if n = 1 then 1 else 0 := by
        have h := congrArg (fun f : ArithmeticFunction ℤ => f n)
          ArithmeticFunction.moebius_mul_coe_zeta
        rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
        exact h
      have hR : (∑ d ∈ n.divisors, ((μ d : ℤ) : ℝ)) = if n = 1 then 1 else 0 := by
        exact_mod_cast hZ
      rw [hR]
      split_ifs with h1
      · subst h1; simp
      · simp
  have hprod_one : (∑' d : ℕ, mobTerm d) * (Real.pi ^ 2 / 6) = 1 := by
    rw [← hasSum_zeta_two.tsum_eq]
    rw [hmul_tsum, htsum_sub, htsum_D]
    simp_rw [hinner_eq]
    rw [tsum_eq_single 1]
    · simp
    · intro n hn
      simp [hn]
  have hpi : Real.pi ^ 2 / 6 ≠ 0 := by positivity
  calc
    ∑' d : ℕ, mobTerm d = ((∑' d : ℕ, mobTerm d) * (Real.pi ^ 2 / 6)) / (Real.pi ^ 2 / 6) := by
      field_simp
    _ = 1 / (Real.pi ^ 2 / 6) := by rw [hprod_one]
    _ = 6 / Real.pi ^ 2 := by ring

private lemma tsum_odd_mobTerm : ∑' k : ℕ, mobTerm (2 * k + 1) = 8 / Real.pi ^ 2 := by
  have heven_inj : Function.Injective (fun k : ℕ => 2 * k) := mul_right_injective₀ two_ne_zero
  have hodd_inj : Function.Injective (fun k : ℕ => 2 * k + 1) :=
    (add_left_injective 1).comp heven_inj
  have he : Summable (fun k : ℕ => mobTerm (2 * k)) := summable_mobTerm.comp_injective heven_inj
  have ho : Summable (fun k : ℕ => mobTerm (2 * k + 1)) := summable_mobTerm.comp_injective hodd_inj
  have hsplit : ∑' d : ℕ, mobTerm d = (∑' k : ℕ, mobTerm (2 * k)) + ∑' k : ℕ, mobTerm (2 * k + 1) :=
    (HasSum.even_add_odd (f := mobTerm) he.hasSum ho.hasSum).tsum_eq
  have he_even : Summable (fun m : ℕ => mobTerm (2 * (2 * m))) :=
    he.comp_injective heven_inj
  have he_odd : Summable (fun m : ℕ => mobTerm (2 * (2 * m + 1))) :=
    he.comp_injective hodd_inj
  have hsplit_e : ∑' k : ℕ, mobTerm (2 * k) =
      (∑' m : ℕ, mobTerm (2 * (2 * m))) + ∑' m : ℕ, mobTerm (2 * (2 * m + 1)) :=
    (HasSum.even_add_odd (f := fun k => mobTerm (2 * k)) he_even.hasSum he_odd.hasSum).tsum_eq
  have hzero_m : ∀ m : ℕ, mobTerm (2 * (2 * m)) = 0 := by
    intro m
    by_cases hm : m = 0
    · subst hm; simp [mobTerm]
    · have hnsqf : ¬ Squarefree (2 * (2 * m)) := by
        intro hsqf
        have h1 := Nat.isUnit_iff.mp (hsqf 2 ⟨m, by ring⟩)
        omega
      simp [mobTerm, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsqf]
  have hodd_m : ∀ m : ℕ, mobTerm (2 * (2 * m + 1)) = -(1 / 4 : ℝ) * mobTerm (2 * m + 1) := by
    intro m
    have hcop : Nat.Coprime 2 (2 * m + 1) := by simp
    have hμ : μ (2 * (2 * m + 1)) = -μ (2 * m + 1) := by
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        ArithmeticFunction.moebius_apply_prime Nat.prime_two]
      ring
    simp only [mobTerm]
    rw [hμ]
    push_cast
    field_simp
    ring
  have hz : (∑' m : ℕ, mobTerm (2 * (2 * m))) = 0 := by
    simp_rw [hzero_m]
    exact tsum_zero
  have ho_mul : (∑' m : ℕ, mobTerm (2 * (2 * m + 1))) =
      -(1 / 4 : ℝ) * ∑' m : ℕ, mobTerm (2 * m + 1) := by
    simp_rw [hodd_m]
    exact (ho.hasSum.mul_left (-(1 / 4 : ℝ))).tsum_eq
  have he_val : ∑' k : ℕ, mobTerm (2 * k) = -(1 / 4 : ℝ) * ∑' m : ℕ, mobTerm (2 * m + 1) := by
    rw [hsplit_e, hz, zero_add, ho_mul]
  rw [he_val, tsum_mobTerm] at hsplit
  have hS : (3 / 4 : ℝ) * ∑' k : ℕ, mobTerm (2 * k + 1) = 6 / Real.pi ^ 2 := by
    calc
      (3 / 4 : ℝ) * ∑' k : ℕ, mobTerm (2 * k + 1)
          = -(1 / 4 : ℝ) * ∑' k : ℕ, mobTerm (2 * k + 1) + ∑' k : ℕ, mobTerm (2 * k + 1) := by ring
      _ = 6 / Real.pi ^ 2 := hsplit.symm
  calc
    ∑' k : ℕ, mobTerm (2 * k + 1)
        = (4 / 3 : ℝ) * ((3 / 4 : ℝ) * ∑' k : ℕ, mobTerm (2 * k + 1)) := by ring
    _ = (4 / 3 : ℝ) * (6 / Real.pi ^ 2) := by rw [hS]
    _ = 8 / Real.pi ^ 2 := by ring

private lemma tendsto_odd_mob_partial :
    Tendsto (fun N : ℕ => ∑ d ∈ (Icc 1 (Nat.sqrt N)).filter Odd, mobTerm d)
      atTop (nhds (8 / Real.pi ^ 2)) := by
  have hodd_inj : Function.Injective (fun k : ℕ => 2 * k + 1) :=
    (add_left_injective 1).comp (mul_right_injective₀ two_ne_zero)
  have ho : Summable (fun k : ℕ => mobTerm (2 * k + 1)) := summable_mobTerm.comp_injective hodd_inj
  have hsum_range : Tendsto (fun M : ℕ => ∑ k ∈ range M, mobTerm (2 * k + 1))
      atTop (nhds (8 / Real.pi ^ 2)) := by
    rw [← tsum_odd_mobTerm]
    exact ho.hasSum.tendsto_sum_nat
  have hM_top : Tendsto (fun N : ℕ => (Nat.sqrt N + 1) / 2) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨(2 * b) ^ 2, fun N hN => ?_⟩
    have hsq : 2 * b ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by nlinarith)
    omega
  have hcongr : ∀ N : ℕ,
      (∑ d ∈ (Icc 1 (Nat.sqrt N)).filter Odd, mobTerm d) =
        ∑ k ∈ range ((Nat.sqrt N + 1) / 2), mobTerm (2 * k + 1) := by
    intro N
    have him : (Icc 1 (Nat.sqrt N)).filter Odd =
        (range ((Nat.sqrt N + 1) / 2)).image (fun k => 2 * k + 1) := by
      ext d
      simp only [mem_filter, mem_Icc, mem_image, mem_range]
      constructor
      · rintro ⟨⟨hd1, hdN⟩, k, rfl⟩
        exact ⟨k, by omega, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨⟨by omega, by omega⟩, ⟨k, rfl⟩⟩
    rw [him, Finset.sum_image (fun a _ b _ hab => hodd_inj hab)]
  simp_rw [hcongr]
  exact hsum_range.comp hM_top

private lemma tendsto_sqfMod_div {M r : ℕ} (hM : M = 4 ∨ M = 8) (hr0 : 1 ≤ r) (hrM : r < M)
    (hrodd : Odd r) {N : ℕ → ℕ} (hN_top : Tendsto N atTop atTop) :
    Tendsto (fun n : ℕ => (sqfModCard M r (N n) : ℝ) / (N n : ℝ))
      atTop (nhds ((1 / (M : ℝ)) * (8 / Real.pi ^ 2))) := by
  have hlim : Tendsto (fun n : ℕ =>
      (1 / (M : ℝ)) * ∑ d ∈ (Icc 1 (Nat.sqrt (N n))).filter Odd, mobTerm d)
      atTop (nhds ((1 / (M : ℝ)) * (8 / Real.pi ^ 2))) :=
    tendsto_const_nhds.mul (tendsto_odd_mob_partial.comp hN_top)
  have herr_zero : Tendsto (fun n : ℕ => 2 * (Nat.sqrt (N n) : ℝ) / (N n : ℝ))
      atTop (nhds 0) := by
    have h0 : Tendsto (fun K : ℕ => 2 / Real.sqrt (K : ℝ)) atTop (nhds 0) := by
      have hsqrt_top : Tendsto (fun K : ℕ => Real.sqrt (K : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.div_atTop hsqrt_top
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ (h0.comp hN_top)
    filter_upwards [hN_top.eventually_ge_atTop 1] with n hn
    have hKpos : (0 : ℝ) < (N n : ℝ) := Nat.cast_pos.mpr hn
    have hsqrt_le : (Nat.sqrt (N n) : ℝ) ≤ Real.sqrt (N n : ℝ) := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg _), sq]
      exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.sqrt_le (N n))
    calc
      2 * (Nat.sqrt (N n) : ℝ) / (N n : ℝ)
          ≤ 2 * Real.sqrt (N n : ℝ) / (N n : ℝ) := by gcongr
      _ = 2 / Real.sqrt (N n : ℝ) := by
        rw [div_eq_div_iff hKpos.ne' (Real.sqrt_pos.mpr hKpos).ne', mul_assoc,
          Real.mul_self_sqrt hKpos.le]
  have hdiff_zero : Tendsto (fun n : ℕ => (sqfModCard M r (N n) : ℝ) / (N n : ℝ) -
      (1 / (M : ℝ)) * ∑ d ∈ (Icc 1 (Nat.sqrt (N n))).filter Odd, mobTerm d) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ herr_zero
    filter_upwards [hN_top.eventually_ge_atTop 1] with n hn
    simpa [Real.norm_eq_abs, mobTerm] using sqfModCard_bound hM hr0 hrM hrodd hn
  simpa using hdiff_zero.add hlim

private lemma card_sqf_mod_six (N : ℕ) :
    ((Icc 1 N).filter fun k => Squarefree k ∧ k % 8 = 6).card = sqfModCard 4 3 (N / 2) := by
  rw [sqfModCard]
  refine Finset.card_bij (fun k _ => k / 2) ?_ ?_ ?_
  · intro k hk
    simp only [mem_filter, mem_Icc] at hk ⊢
    obtain ⟨⟨hk1, hkN⟩, hksqf, hkmod⟩ := hk
    have hk_even : 2 ∣ k := by omega
    refine ⟨⟨Nat.div_pos (by omega) (by norm_num), Nat.div_le_div_right hkN⟩,
      hksqf.squarefree_of_dvd (Nat.div_dvd_of_dvd hk_even), by omega⟩
  · intro a ha b hb hab
    have ha_mod : a % 8 = 6 := (mem_filter.mp ha).2.2
    have hb_mod : b % 8 = 6 := (mem_filter.mp hb).2.2
    omega
  · intro m hm
    simp only [mem_filter, mem_Icc] at hm ⊢
    obtain ⟨⟨hm1, hmN⟩, hmsqf, hmmod⟩ := hm
    have hcop : Nat.Coprime 2 m := by
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      omega
    have h2m_sqf : Squarefree (2 * m) := (Nat.squarefree_mul hcop).mpr ⟨Nat.prime_two.squarefree, hmsqf⟩
    refine ⟨2 * m, ⟨⟨by omega, by omega⟩, h2m_sqf, by omega⟩, by omega⟩

end OEISA274264

theorem OMA.solution : type_of% @OMA.S_oeis_a274264.main := by
  have hpow_ge : ∀ n : ℕ, n ≤ 10 ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      have h1 : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by norm_num)
      rw [pow_succ]
      omega
  have h10_top : Tendsto (fun n : ℕ => 10 ^ n) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => hn.trans (hpow_ge n)⟩
  have h5_top : Tendsto (fun n : ℕ => 10 ^ n / 2) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp h10_top (2 * b)
    exact ⟨N, fun n hn => by have := hN n hn; omega⟩
  have h5 := OEISA274264.tendsto_sqfMod_div (Or.inr rfl) (by norm_num) (by norm_num)
    (by decide : Odd 5) h10_top
  have h7 := OEISA274264.tendsto_sqfMod_div (Or.inr rfl) (by norm_num) (by norm_num)
    (by decide : Odd 7) h10_top
  have h6 := (OEISA274264.tendsto_sqfMod_div (Or.inl rfl) (by norm_num) (by norm_num)
    (by decide : Odd 3) h5_top).mul_const (1 / 2 : ℝ)
  have hsum : Tendsto (fun n : ℕ =>
      (OEISA274264.sqfModCard 8 5 (10 ^ n) : ℝ) / ((10 ^ n : ℕ) : ℝ) +
      (OEISA274264.sqfModCard 8 7 (10 ^ n) : ℝ) / ((10 ^ n : ℕ) : ℝ) +
      ((OEISA274264.sqfModCard 4 3 (10 ^ n / 2) : ℝ) / ((10 ^ n / 2 : ℕ) : ℝ)) * (1 / 2 : ℝ))
      atTop (nhds ((1 / (8 : ℝ)) * (8 / Real.pi ^ 2) + (1 / (8 : ℝ)) * (8 / Real.pi ^ 2) +
        ((1 / (4 : ℝ)) * (8 / Real.pi ^ 2)) * (1 / 2 : ℝ))) :=
    (h5.add h7).add h6
  have htarget : (1 / (8 : ℝ)) * (8 / Real.pi ^ 2) + (1 / (8 : ℝ)) * (8 / Real.pi ^ 2) +
      ((1 / (4 : ℝ)) * (8 / Real.pi ^ 2)) * (1 / 2 : ℝ) = 3 / Real.pi ^ 2 := by ring
  rw [htarget] at hsum
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have ha_eq : OMA.S_oeis_a274264.a n =
      OEISA274264.sqfModCard 8 5 (10 ^ n) + OEISA274264.sqfModCard 8 7 (10 ^ n) +
        OEISA274264.sqfModCard 4 3 (10 ^ n / 2) := by
    rw [OMA.S_oeis_a274264.a, ← OEISA274264.card_sqf_mod_six (10 ^ n),
      OEISA274264.sqfModCard, OEISA274264.sqfModCard]
    have hsplit57 : ((Finset.Icc 1 (10 ^ n)).filter fun k => Squarefree k ∧ k % 8 = 5).card +
        ((Finset.Icc 1 (10 ^ n)).filter fun k => Squarefree k ∧ k % 8 = 7).card =
        ((Finset.Icc 1 (10 ^ n)).filter fun k => Squarefree k ∧ (k % 8 = 5 ∨ k % 8 = 7)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext k; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      · rw [Finset.disjoint_left]
        intro k hk1 hk2
        have h1 := (Finset.mem_filter.mp hk1).2.2
        have h2 := (Finset.mem_filter.mp hk2).2.2
        omega
    have hsplit567 : ((Finset.Icc 1 (10 ^ n)).filter fun k => Squarefree k ∧ (k % 8 = 5 ∨ k % 8 = 7)).card +
        ((Finset.Icc 1 (10 ^ n)).filter fun k => Squarefree k ∧ k % 8 = 6).card =
        ((Finset.Icc 1 (10 ^ n)).filter fun k => Squarefree k ∧ (k % 8 = 5 ∨ k % 8 = 6 ∨ k % 8 = 7)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext k; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      · rw [Finset.disjoint_left]
        intro k hk1 hk2
        have h1 := (Finset.mem_filter.mp hk1).2.2
        have h2 := (Finset.mem_filter.mp hk2).2.2
        omega
    linarith
  have h2dvd : 2 ∣ 10 ^ n := dvd_pow (by norm_num) (Nat.ne_of_gt hn)
  have hhalf : ((10 ^ n / 2 : ℕ) : ℝ) = (10 : ℝ) ^ n / 2 := by
    have h1 : 2 * (10 ^ n / 2) = 10 ^ n := Nat.mul_div_cancel' h2dvd
    have h2 : (2 : ℝ) * ((10 ^ n / 2 : ℕ) : ℝ) = (10 : ℝ) ^ n := by exact_mod_cast h1
    linarith
  have h10pos : (0 : ℝ) < (10 : ℝ) ^ n := by positivity
  rw [ha_eq]
  push_cast
  rw [hhalf]
  field_simp
