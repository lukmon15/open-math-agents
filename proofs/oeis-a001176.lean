import OMAStatements.S_oeis_a001176
import Mathlib

-- SPDX-License-Identifier: Apache-2.0

/-
Compatibility with the Left to Solve Mathlib pin. Adapted from Mathlib at
5ed2965256430c3649e86755f9576b54eca72435 under Apache-2.0.
ContDiff/Basic: copyright 2019 Sébastien Gouëzel, with Floris van Doorn.
IntegralEqImproper: copyright 2021 Anatole Dedecker, with Bhavik Mehta.
SumIntegralComparisons: copyright 2022 Kevin H. Wilson, with Alastair Irving.
ImproperIntegrals: copyright 2023 David Loeffler.
Chebyshev: copyright 2023 Mantas Bakšys and Yaël Dillies.
-/

namespace PisanoDensityCompat

open Finset Function MeasureTheory Set intervalIntegral
open scoped ContDiff Manifold

theorem exists_bound_iteratedFDeriv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : HasCompactSupport f) (hf' : ContDiff ℝ ∞ f) (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i ≤ m, ∀ y, ‖iteratedFDeriv ℝ i f y‖ ≤ C := by
  have key i : ∃ C, ∀ y, ‖iteratedFDeriv ℝ i f y‖ ≤ C :=
    (hf'.continuous_iteratedFDeriv (mod_cast le_top)).bounded_above_of_compact_support
      (hf.iteratedFDeriv i)
  choose A hA using key
  refine ⟨max 0 ((range (m + 1)).sup' ⟨0, by simp⟩ A), le_max_left _ _, fun i hi y ↦ ?_⟩
  grw [hA i y, ← le_max_right]
  exact le_sup' A (by grind)

theorem integrable_comp_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) :
    Integrable (fun x ↦ Real.exp x • g (Real.exp x)) ↔ IntegrableOn g (Ioi 0) := by
  rw [← integrableOn_univ, ← Real.range_exp, ← image_univ]
  symm
  simpa using integrableOn_image_iff_integrableOn_abs_deriv_smul
    .univ (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn g

theorem integral_comp_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) :
    ∫ x, Real.exp x • g (Real.exp x) = ∫ y in Ioi 0, g y := by
  symm
  rw [← Real.range_exp, ← image_univ]
  simpa using integral_image_eq_integral_abs_deriv_smul .univ
    (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn g

theorem integrableOn_comp_log_Ioi_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) :
    IntegrableOn (fun x ↦ x⁻¹ • g (Real.log x)) (Ioi 0) ↔ Integrable g := by
  simpa using (integrable_comp_exp (fun x ↦ x⁻¹ • g (Real.log x))).symm

theorem integrable_inv_one_add_mul_sq {b : ℝ} (hb : b ≠ 0) :
    Integrable fun x ↦ (1 + (b * x) ^ 2)⁻¹ :=
  (integrable_inv_one_add_sq.comp_mul_left' hb).congr (by simp)

theorem sum_le_integral_of_integrableOn (x₀ : ℝ) (a : ℕ) (f : ℝ → ℝ)
    (hf : AntitoneOn f (Ioc x₀ (x₀ + a))) (hfi : IntegrableOn f (Icc x₀ (x₀ + a))) :
    ∑ i ∈ range a, f (x₀ + ↑(i + 1)) ≤ ∫ x in x₀..x₀ + a, f x := by
  have hii (k : ℕ) (hk : k + 1 ≤ a) :
      IntervalIntegrable f volume (x₀ + k) (x₀ + ↑(k + 1)) := by
    refine (hfi.mono_set ?_).intervalIntegrable
    rw [Set.uIcc_of_le (by simp)]
    apply Set.Icc_subset_Icc <;> simp [-Nat.cast_add, hk]
  calc
    _ = ∑ i ∈ range a, ∫ _ in x₀ + i..x₀ + ↑(i + 1), f (x₀ + ↑(i + 1)) := by simp
    _ ≤ ∑ i ∈ range a, ∫ x in x₀ + i..x₀ + ↑(i + 1), f x := by
      gcongr with i hi
      rw [Finset.mem_range, ← Nat.add_one_le_iff] at hi
      have := hii _ hi
      rify at hi this ⊢
      exact integral_mono_on_of_le_Ioo (by simp) (by simp) this fun _ _ ↦ by apply hf <;> grind
    _ = _ := by
      convert! sum_integral_adjacent_intervals hii
      simp [-Nat.cast_add]

theorem sum_mul_le_sum_mul_of_sum_range_le {f c g : ℕ → ℝ} {n : ℕ}
    (hfc : ∀ k ≤ n, ∑ i ∈ range k, f i ≤ ∑ i ∈ range k, c i)
    (hg₀ : 0 ≤ g) (hg : AntitoneOn g (Set.Iio n)) :
    ∑ i ∈ range n, f i * g i ≤ ∑ i ∈ range n, c i * g i := by
  rw [← sub_nonneg, ← sum_sub_distrib]
  have hD (k) (hk : k ≤ n) : 0 ≤ ∑ i ∈ range k, (c i - f i) := by
    simpa [sub_nonneg] using hfc k hk
  have parts := Finset.sum_range_by_parts g (fun i ↦ c i - f i) n
  simp only [smul_eq_mul] at parts
  simp_rw [← sub_mul, mul_comm (_ - _) (g _), parts]
  rw [sub_nonneg]
  refine (sum_nonpos fun i hi ↦ ?_).trans (mul_nonneg (hg₀ (n - 1)) (hD n le_rfl))
  have hi' := mem_range.mp hi
  exact mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hg (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) (Nat.le_succ i)))
    (hD (i + 1) (by omega))

theorem exists_contDiff_support_eq_eq_one_iff {s t : Set ℝ} (hs : IsOpen s)
    (ht : IsClosed t) (h : t ⊆ s) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ range f ⊆ Icc 0 1 ∧ support f = s ∧ (∀ x, x ∈ t ↔ f x = 1) := by
  simpa [contMDiff_iff_contDiff] using
    exists_contMDiff_support_eq_eq_one_iff (I := 𝓘(ℝ, ℝ)) (n := ⊤) hs ht h

theorem monic_X_pow_sub_one {R : Type*} [Ring R] {n : ℕ} (h : n ≠ 0) :
    (Polynomial.X ^ n - 1 : Polynomial R).Monic := by
  simpa using Polynomial.monic_X_pow_sub_C (1 : R) h

end PisanoDensityCompat

/-!
# Relative natural densities for Pisano zero counts

The four definitions and five limit expressions mirror the Left to Solve
statement `OMA.S_oeis_a001176.main` at commit
`5d6fac79167c18d2376d04bb5b11e359ecf02add`.
-/

namespace R015718Anchor

noncomputable def pisanoPeriod (m : ℕ) : ℕ :=
  sInf {p : ℕ | 0 < p ∧ ∀ n : ℕ, Nat.fib (n + p) % m = Nat.fib n % m}

noncomputable def fibZeros (m : ℕ) : ℕ :=
  ((Finset.range (pisanoPeriod m)).filter (fun k => Nat.fib k % m = 0)).card

noncomputable def primesMod40 (r₁ r₂ x : ℕ) : Finset ℕ :=
  (Finset.range x).filter (fun p => Nat.Prime p ∧ (p % 40 = r₁ ∨ p % 40 = r₂))

noncomputable def densityMod40 (r₁ r₂ val x : ℕ) : ℝ :=
  (((primesMod40 r₁ r₂ x).filter (fun p => fibZeros p = val)).card : ℝ) /
    ((primesMod40 r₁ r₂ x).card : ℝ)

def density_1_9_1 : Prop :=
  Filter.Tendsto (densityMod40 1 9 1) Filter.atTop (nhds (1 / 6))

def density_1_9_2 : Prop :=
  Filter.Tendsto (densityMod40 1 9 2) Filter.atTop (nhds (2 / 3))

def density_1_9_4 : Prop :=
  Filter.Tendsto (densityMod40 1 9 4) Filter.atTop (nhds (1 / 6))

def density_21_29_1 : Prop :=
  Filter.Tendsto (densityMod40 21 29 1) Filter.atTop (nhds (1 / 2))

def density_21_29_4 : Prop :=
  Filter.Tendsto (densityMod40 21 29 4) Filter.atTop (nhds (1 / 2))

end R015718Anchor

/-!
Adapted from Corcholog, Left to Solve reduction oeis-a001176.R1,
merged in PR #50006 at commit 0b87d009ba6aab911916b3a2b87accb6faaa4457.
Source: https://github.com/lefttosolve2/open-math-agents/blob/0b87d009ba6aab911916b3a2b87accb6faaa4457/reductions/oeis-a001176.R1.lean
The original Statement import is supplied by the immutable R015733 package
above, and the conclusion is expressed as the conjunction of its five Props.
-/

-- Reduction oeis-a001176.R1 of the A001176 Fibonacci-zero density theorem
-- Proves Vinson's theorem (1963) in Lean 4 via 2x2 Fibonacci matrices over ZMod p:
-- for every odd prime p, fibZeros p is 4 if Odd (rho p), 1 if rho p % 4 = 2, and
-- 2 if 4 | rho p, where rho p = sInf {k | 0 < k /\ p | Nat.fib k} is A001177(p).
-- Also proves via quadratic reciprocity that 4 nmid rho p for all primes p = 21, 29 (mod 40),
-- reducing all five density limits of R015718Anchor.main to three Moree/Chebotarev
-- density hypotheses on rho p mod 4 (eliminating pisanoPeriod, fibZeros, and two redundant limits).

namespace OMA.R_oeis_a001176_R1

open Filter Topology Finset

/-- Among primes p = 1 or 9 (mod 40), the relative density with rho(p) = 2 (mod 4) is 1/6. -/
def H1 : Prop :=
  Tendsto (fun x : ℕ =>
    ((((Finset.range x).filter fun p => Nat.Prime p ∧ (p % 40 = 1 ∨ p % 40 = 9)).filter
      fun p => sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k} % 4 = 2).card : ℝ) /
    (((Finset.range x).filter fun p => Nat.Prime p ∧ (p % 40 = 1 ∨ p % 40 = 9)).card : ℝ))
    atTop (𝓝 (1 / 6))

/-- Among primes p = 1 or 9 (mod 40), the relative density with Odd (rho(p)) is 1/6. -/
def H2 : Prop :=
  Tendsto (fun x : ℕ =>
    ((((Finset.range x).filter fun p => Nat.Prime p ∧ (p % 40 = 1 ∨ p % 40 = 9)).filter
      fun p => Odd (sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k})).card : ℝ) /
    (((Finset.range x).filter fun p => Nat.Prime p ∧ (p % 40 = 1 ∨ p % 40 = 9)).card : ℝ))
    atTop (𝓝 (1 / 6))

/-- Among primes p = 21 or 29 (mod 40), the relative density with Odd (rho(p)) is 1/2. -/
def H3 : Prop :=
  Tendsto (fun x : ℕ =>
    ((((Finset.range x).filter fun p => Nat.Prime p ∧ (p % 40 = 21 ∨ p % 40 = 29)).filter
      fun p => Odd (sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k})).card : ℝ) /
    (((Finset.range x).filter fun p => Nat.Prime p ∧ (p % 40 = 21 ∨ p % 40 = 29)).card : ℝ))
    atTop (𝓝 (1 / 2))

/-- Power of the 2x2 Fibonacci matrix over `ZMod p`. -/
lemma fibMat_pow (p : ℕ) (k : ℕ) :
    (!![(1 : ZMod p), 1; 1, 0]) ^ k =
      !![(Nat.fib (k + 1) : ZMod p), (Nat.fib k : ZMod p);
         (Nat.fib k : ZMod p), (Nat.fib (k + 1) : ZMod p) - (Nat.fib k : ZMod p)] := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Nat.fib]
  | succ k ih =>
    rw [pow_succ', ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [Matrix.mul_apply, Fin.sum_univ_two, Nat.fib_add_two]; try ring)

/-- Determinant of the k-th power of the Fibonacci matrix is `(-1)^k`. -/
lemma fibMat_det_pow (p : ℕ) (k : ℕ) :
    ((!![(1 : ZMod p), 1; 1, 0]) ^ k).det = (-1 : ZMod p) ^ k := by
  rw [Matrix.det_pow, Matrix.det_fin_two]
  simp

/-- The Fibonacci matrix over `ZMod p` is a unit (invertible). -/
lemma fibMat_isUnit (p : ℕ) : IsUnit (!![(1 : ZMod p), 1; 1, 0]) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
  simp

/-- Periodicity of `Nat.fib n % p` is equivalent to `M^d = 1` over `ZMod p`. -/
lemma fib_period_iff_mat_pow_eq_one {p d : ℕ} (hp : p.Prime) :
    (∀ n : ℕ, Nat.fib (n + d) % p = Nat.fib n % p) ↔
      (!![(1 : ZMod p), 1; 1, 0]) ^ d = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro h
    have h0 : (Nat.fib d : ZMod p) = 0 := by
      have := h 0
      rw [zero_add, Nat.fib_zero, Nat.zero_mod] at this
      exact (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mod_eq_zero this)
    have h1 : (Nat.fib (d + 1) : ZMod p) = 1 := by
      have := h 1
      rw [add_comm 1 d, Nat.fib_one] at this
      have hmod : Nat.fib (d + 1) % p = 1 % p := this
      rw [← ZMod.natCast_mod (Nat.fib (d + 1)) p, hmod, ZMod.natCast_mod, Nat.cast_one]
    rw [fibMat_pow]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h0, h1]
  · intro hmat n
    have hpow : (!![(1 : ZMod p), 1; 1, 0]) ^ (n + d) = (!![(1 : ZMod p), 1; 1, 0]) ^ n := by
      rw [pow_add, hmat, mul_one]
    have hent := congrFun (congrFun hpow 0) 1
    rw [fibMat_pow, fibMat_pow] at hent
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at hent
    exact (ZMod.natCast_eq_natCast_iff _ _ p).mp hent

/-- `pisanoPeriod p` is positive and equals `orderOf` of the Fibonacci matrix over `ZMod p`. -/
lemma pisanoPeriod_eq_orderOf {p : ℕ} (hp : p.Prime) :
    R015718Anchor.pisanoPeriod p = orderOf (!![(1 : ZMod p), 1; 1, 0]) := by
  have : Fact p.Prime := ⟨hp⟩
  let M : Matrix (Fin 2) (Fin 2) (ZMod p) := !![1, 1; 1, 0]
  have hunit : IsUnit M := fibMat_isUnit p
  obtain ⟨u, hu⟩ := hunit
  have hord_pos : 0 < orderOf M := by
    rw [← hu, orderOf_units]
    exact orderOf_pos u
  have hne : {d : ℕ | 0 < d ∧ ∀ n : ℕ, Nat.fib (n + d) % p = Nat.fib n % p}.Nonempty :=
    ⟨orderOf M, hord_pos, (fib_period_iff_mat_pow_eq_one hp).mpr (pow_orderOf_eq_one M)⟩
  have hmem := Nat.sInf_mem hne
  have hle1 : R015718Anchor.pisanoPeriod p ≤ orderOf M :=
    Nat.sInf_le ⟨hord_pos, (fib_period_iff_mat_pow_eq_one hp).mpr (pow_orderOf_eq_one M)⟩
  have hle2 : orderOf M ≤ R015718Anchor.pisanoPeriod p := by
    have hpow : M ^ R015718Anchor.pisanoPeriod p = 1 :=
      (fib_period_iff_mat_pow_eq_one hp).mp hmem.2
    exact Nat.le_of_dvd hmem.1 (orderOf_dvd_of_pow_eq_one hpow)
  exact le_antisymm hle1 hle2

lemma fib_dvd_iff_mat_scalar {p k : ℕ} (hp : p.Prime) :
    p ∣ Nat.fib k ↔
      (!![(1 : ZMod p), 1; 1, 0]) ^ k = (Nat.fib (k + 1) : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [fibMat_pow]
  constructor
  · intro hd
    have hz : (Nat.fib k : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hd
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hz]
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.smul_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), smul_zero] at h01
    exact (ZMod.natCast_eq_zero_iff _ p).mp h01

lemma fib_dvd_iff_rho_dvd {p : ℕ} (hp : p.Prime) :
    let rho := sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k}
    0 < rho ∧ ∀ k : ℕ, p ∣ Nat.fib k ↔ rho ∣ k := by
  have : Fact p.Prime := ⟨hp⟩
  let M : Matrix (Fin 2) (Fin 2) (ZMod p) := !![1, 1; 1, 0]
  have hpi_eq := pisanoPeriod_eq_orderOf hp
  have hord_pos : 0 < R015718Anchor.pisanoPeriod p := by
    rw [hpi_eq]
    obtain ⟨u, hu⟩ := fibMat_isUnit p
    rw [← hu, orderOf_units]
    exact orderOf_pos u
  have hpi_dvd : p ∣ Nat.fib (R015718Anchor.pisanoPeriod p) := by
    have hpow : M ^ R015718Anchor.pisanoPeriod p = 1 := by
      rw [hpi_eq]; exact pow_orderOf_eq_one M
    have h01 := congrFun (congrFun hpow 0) 1
    rw [fibMat_pow] at h01
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h01
    exact (ZMod.natCast_eq_zero_iff _ p).mp h01
  set rho := sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k}
  have hne : {k : ℕ | 0 < k ∧ p ∣ Nat.fib k}.Nonempty := ⟨_, hord_pos, hpi_dvd⟩
  have hrho_mem := Nat.sInf_mem hne
  refine ⟨hrho_mem.1, fun k => ?_⟩
  have hclosed : ∀ a b : ℕ, p ∣ Nat.fib a → p ∣ Nat.fib b → p ∣ Nat.fib (a + b) := by
    intro a b ha hb
    rw [fib_dvd_iff_mat_scalar hp] at ha hb ⊢
    have hmul : M ^ (a + b) = ((Nat.fib (a + 1) : ZMod p) * (Nat.fib (b + 1) : ZMod p)) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
      rw [pow_add, ha, hb, smul_mul_smul_comm, mul_one]
    have h01 := congrFun (congrFun hmul 0) 1
    rw [fibMat_pow] at h01
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.smul_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), smul_zero] at h01
    exact (fib_dvd_iff_mat_scalar hp).mp ((ZMod.natCast_eq_zero_iff _ p).mp h01)
  have hmul_dvd : ∀ t : ℕ, p ∣ Nat.fib (rho * t) := by
    intro t
    induction t with
    | zero => simp
    | succ t iht => rw [Nat.mul_succ]; exact hclosed (rho * t) rho iht hrho_mem.2
  constructor
  · intro hk
    by_contra hnd
    have hrem_pos : 0 < k % rho := Nat.pos_of_ne_zero (fun h => hnd (Nat.dvd_of_mod_eq_zero h))
    have hrem_lt : k % rho < rho := Nat.mod_lt k hrho_mem.1
    have hdiv : rho * (k / rho) + k % rho = k := Nat.div_add_mod k rho
    have hq_sc := (fib_dvd_iff_mat_scalar hp).mp (hmul_dvd (k / rho))
    have hk_sc := (fib_dvd_iff_mat_scalar hp).mp hk
    have hc_ne : (Nat.fib (rho * (k / rho) + 1) : ZMod p) ≠ 0 := by
      intro h0
      have hdet := fibMat_det_pow p (rho * (k / rho))
      rw [hq_sc, h0, zero_smul, Matrix.det_zero] at hdet
      exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero) hdet.symm
    have hrem_sc : M ^ (k % rho) =
        ((Nat.fib (rho * (k / rho) + 1) : ZMod p)⁻¹ * (Nat.fib (k + 1) : ZMod p)) •
          (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
      have h1 : M ^ (rho * (k / rho)) * M ^ (k % rho) = M ^ k := by rw [← pow_add, hdiv]
      rw [hq_sc, hk_sc, smul_mul_assoc, one_mul] at h1
      have h2 := congrArg ((Nat.fib (rho * (k / rho) + 1) : ZMod p)⁻¹ • ·) h1
      rw [smul_smul, smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at h2
      exact h2
    have h01 := congrFun (congrFun hrem_sc 0) 1
    rw [fibMat_pow] at h01
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.smul_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), smul_zero] at h01
    have hrem_dvd : p ∣ Nat.fib (k % rho) := (ZMod.natCast_eq_zero_iff _ p).mp h01
    have hle : rho ≤ k % rho := Nat.sInf_le ⟨hrem_pos, hrem_dvd⟩
    omega
  · rintro ⟨t, rfl⟩
    exact hmul_dvd t

/-- Vinson's theorem (1963): for every odd prime `p`, `fibZeros p` is determined by `rho p % 4`:
4 if `Odd (rho p)`, 1 if `rho p % 4 = 2`, and 2 if `rho p % 4 = 0`. -/
lemma vinson_fibZeros {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    let rho := sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k}
    (Odd rho → R015718Anchor.fibZeros p = 4) ∧
    (rho % 4 = 2 → R015718Anchor.fibZeros p = 1) ∧
    (rho % 4 = 0 → R015718Anchor.fibZeros p = 2) := by
  have : Fact p.Prime := ⟨hp⟩
  let M : Matrix (Fin 2) (Fin 2) (ZMod p) := !![1, 1; 1, 0]
  set rho := sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k}
  obtain ⟨hrho_pos, hrho_iff⟩ := fib_dvd_iff_rho_dvd hp
  have hrho_dvd : p ∣ Nat.fib rho := (hrho_iff rho).mpr (dvd_refl rho)
  have hM_rho : M ^ rho = (Nat.fib (rho + 1) : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) :=
    (fib_dvd_iff_mat_scalar hp).mp hrho_dvd
  set c : ZMod p := (Nat.fib (rho + 1) : ZMod p)
  -- Express fibZeros p as pisanoPeriod p / rho = orderOf c.
  have hpi_eq := pisanoPeriod_eq_orderOf hp
  have hpi_dvd_rho : rho ∣ R015718Anchor.pisanoPeriod p := by
    have h1 : p ∣ Nat.fib (R015718Anchor.pisanoPeriod p) := by
      have hpow : M ^ R015718Anchor.pisanoPeriod p = 1 := by
        rw [hpi_eq]; exact pow_orderOf_eq_one M
      have h01 := congrFun (congrFun hpow 0) 1
      rw [fibMat_pow] at h01
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h01
      exact (ZMod.natCast_eq_zero_iff _ p).mp h01
    exact (hrho_iff _).mp h1
  obtain ⟨q, hq⟩ := hpi_dvd_rho
  have hfz_eq_q : R015718Anchor.fibZeros p = q := by
    unfold R015718Anchor.fibZeros
    rw [hq]
    have hset : (Finset.range (rho * q)).filter (fun k => Nat.fib k % p = 0) =
        (Finset.range q).image (fun j => rho * j) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hk, hmod⟩
        obtain ⟨j, rfl⟩ := (hrho_iff k).mp (Nat.dvd_of_mod_eq_zero hmod)
        exact ⟨j, Nat.lt_of_mul_lt_mul_left hk, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨Nat.mul_lt_mul_of_pos_left hj hrho_pos,
          Nat.mod_eq_zero_of_dvd ((hrho_iff _).mpr (dvd_mul_right rho j))⟩
    rw [hset, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hrho_pos h),
      Finset.card_range]
  have hq_eq_ord : q = orderOf c := by
    have hpow_c : ∀ t : ℕ, M ^ (rho * t) = 1 ↔ c ^ t = 1 := by
      intro t
      rw [pow_mul, hM_rho, smul_pow, one_pow]
      constructor
      · intro h
        have h00 := congrFun (congrFun h 0) 0
        simpa using h00
      · intro h
        rw [h, one_smul]
    have hq_pos : 0 < q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      rw [hq0, mul_zero] at hq
      have hord_pos : 0 < R015718Anchor.pisanoPeriod p := by
        rw [hpi_eq]
        obtain ⟨u, hu⟩ := fibMat_isUnit p
        rw [← hu, orderOf_units]
        exact orderOf_pos u
      omega
    have hc_pow : c ^ q = 1 := (hpow_c q).mp (by rw [← hq, hpi_eq]; exact pow_orderOf_eq_one M)
    have hle1 : orderOf c ≤ q := Nat.le_of_dvd hq_pos (orderOf_dvd_of_pow_eq_one hc_pow)
    have hle2 : q ≤ orderOf c := by
      have hc_ne : c ≠ 0 := by
        intro h0
        rw [h0, zero_pow hq_pos.ne'] at hc_pow
        exact zero_ne_one hc_pow
      have hord_c_pos : 0 < orderOf c := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨q, hq_pos, hc_pow⟩)
      have hM_ord : M ^ (rho * orderOf c) = 1 := (hpow_c (orderOf c)).mpr (pow_orderOf_eq_one c)
      have hdvd : R015718Anchor.pisanoPeriod p ∣ rho * orderOf c := by
        rw [hpi_eq]; exact orderOf_dvd_of_pow_eq_one hM_ord
      rw [hq] at hdvd
      exact Nat.le_of_dvd hord_c_pos ((mul_dvd_mul_iff_left hrho_pos.ne').mp hdvd)
    exact le_antisymm hle2 hle1
  have hfz : R015718Anchor.fibZeros p = orderOf c := hfz_eq_q.trans hq_eq_ord
  have hneg1_ne : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2 : (2 : ZMod p) = 0 := by linear_combination -h
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have := Nat.le_of_dvd (by decide) hd2
    have := hp.two_le
    omega
  have hc_sq : c ^ 2 = (-1 : ZMod p) ^ rho := by
    have hdet := fibMat_det_pow p rho
    rw [hM_rho, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hdet
    exact hdet
  refine ⟨?_, ?_, ?_⟩
  · -- Case 1: Odd rho => c^2 = -1 => orderOf c = 4
    intro hodd
    rw [hfz]
    rw [hodd.neg_one_pow] at hc_sq
    have hc4 : c ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hc_sq]; ring
    have hdvd4 : orderOf c ∣ 4 := orderOf_dvd_of_pow_eq_one hc4
    have hne1 : orderOf c ≠ 1 := by
      intro h1
      have hc1 : c = 1 := orderOf_eq_one_iff.mp h1
      rw [hc1, one_pow] at hc_sq
      exact hneg1_ne hc_sq.symm
    have hne2 : orderOf c ≠ 2 := by
      intro h2
      have := pow_orderOf_eq_one c
      rw [h2, hc_sq] at this
      exact hneg1_ne this
    have hle4 : orderOf c ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
    interval_cases orderOf c
    · norm_num at hdvd4
    · exact (hne1 rfl).elim
    · exact (hne2 rfl).elim
    · norm_num at hdvd4
    · rfl
  · -- Case 2: rho % 4 = 2 => c = 1 => orderOf c = 1
    intro hmod2
    rw [hfz]
    let m := rho / 2
    have hrho2m : rho = 2 * m := by dsimp only [m]; omega
    have hm_odd : Odd m := by dsimp only [m]; exact ⟨rho / 4, by omega⟩
    have hm_pos : 0 < m := by omega
    have hm_lt : m < rho := by omega
    have hb_ne : (Nat.fib m : ZMod p) ≠ 0 := by
      intro h0
      have hd : p ∣ Nat.fib m := (ZMod.natCast_eq_zero_iff _ p).mp h0
      have := Nat.le_of_dvd hm_pos ((hrho_iff m).mp hd)
      omega
    have hsq_m : M ^ m * M ^ m = c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
      rw [← pow_add, ← two_mul, ← hrho2m, hM_rho]
    set a : ZMod p := (Nat.fib (m + 1) : ZMod p)
    set b : ZMod p := (Nat.fib m : ZMod p)
    have h01 := congrFun (congrFun hsq_m 0) 1
    have h00 := congrFun (congrFun hsq_m 0) 0
    rw [fibMat_pow] at h01 h00
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul, mul_one] at h01 h00
    have h2a : b = 2 * a := by
      have hfac : b * (2 * a - b) = 0 := by linear_combination h01
      have h0 := (mul_eq_zero.mp hfac).resolve_left hb_ne
      linear_combination -h0
    have hdet_m := fibMat_det_pow p m
    rw [fibMat_pow, Matrix.det_fin_two] at hdet_m
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at hdet_m
    have hc_val : c = -((-1 : ZMod p) ^ m) := by
      linear_combination -h00 - hdet_m - a * h2a
    rw [hm_odd.neg_one_pow, neg_neg] at hc_val
    rw [hc_val, orderOf_one]
  · -- Case 3: rho % 4 = 0 => c = -1 => orderOf c = 2
    intro hmod0
    rw [hfz]
    let m := rho / 2
    have hrho2m : rho = 2 * m := by dsimp only [m]; omega
    have hm_even : Even m := by dsimp only [m]; exact ⟨rho / 4, by omega⟩
    have hm_pos : 0 < m := by omega
    have hm_lt : m < rho := by omega
    have hb_ne : (Nat.fib m : ZMod p) ≠ 0 := by
      intro h0
      have hd : p ∣ Nat.fib m := (ZMod.natCast_eq_zero_iff _ p).mp h0
      have := Nat.le_of_dvd hm_pos ((hrho_iff m).mp hd)
      omega
    have hsq_m : M ^ m * M ^ m = c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
      rw [← pow_add, ← two_mul, ← hrho2m, hM_rho]
    set a : ZMod p := (Nat.fib (m + 1) : ZMod p)
    set b : ZMod p := (Nat.fib m : ZMod p)
    have h01 := congrFun (congrFun hsq_m 0) 1
    have h00 := congrFun (congrFun hsq_m 0) 0
    rw [fibMat_pow] at h01 h00
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul, mul_one] at h01 h00
    have h2a : b = 2 * a := by
      have hfac : b * (2 * a - b) = 0 := by linear_combination h01
      have h0 := (mul_eq_zero.mp hfac).resolve_left hb_ne
      linear_combination -h0
    have hdet_m := fibMat_det_pow p m
    rw [fibMat_pow, Matrix.det_fin_two] at hdet_m
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at hdet_m
    have hc_val : c = -((-1 : ZMod p) ^ m) := by
      linear_combination -h00 - hdet_m - a * h2a
    rw [hm_even.neg_one_pow] at hc_val
    rw [hc_val]
    have h2 : (-1 : ZMod p) ^ 2 = 1 := by ring
    have hdvd2 : orderOf (-1 : ZMod p) ∣ 2 := orderOf_dvd_of_pow_eq_one h2
    have hne1 : orderOf (-1 : ZMod p) ≠ 1 := fun h1 => hneg1_ne (orderOf_eq_one_iff.mp h1)
    have hle2 : orderOf (-1 : ZMod p) ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
    interval_cases orderOf (-1 : ZMod p)
    · norm_num at hdvd2
    · exact (hne1 rfl).elim
    · rfl

/-- Binet formula for an odd split prime, extracted from Corcholog's R1 proof. -/
lemma split_prime_binet {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp5mod : p % 5 = 1 ∨ p % 5 = 4) :
    ∃ s α β : ZMod p, s ≠ 0 ∧ α * β = -1 ∧
      ∀ n : ℕ, s * (Nat.fib n : ZMod p) = α ^ n - β ^ n := by
  have : Fact p.Prime := ⟨hp⟩
  have hp5 : p ≠ 5 := by omega
  -- 5 is a square in ZMod p by quadratic reciprocity.
  have hsq5 : IsSquare (5 : ZMod p) := by
    have hleg : legendreSym p 5 = 1 := by
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      have hqr := legendreSym.quadratic_reciprocity hp2 (by decide : (5 : ℕ) ≠ 2) hp5
      have hsign : (-1 : ℤ) ^ (p / 2 * (5 / 2)) = 1 := by
        exact ((show Even (5 / 2 : ℕ) by decide).mul_left (p / 2)).neg_one_pow
      rw [hsign] at hqr
      have hcast : ((p : ℤ) : ZMod 5) = ((p % 5 : ℕ) : ZMod 5) := by
        rw [Int.cast_natCast, ZMod.natCast_mod]
      have hleg5 : legendreSym 5 (p : ℤ) = 1 := by
        rcases hp5mod with h1 | h4
        · rw [legendreSym.eq_one_iff]
          · rw [hcast, h1]; exact ⟨1, by norm_num⟩
          · rw [hcast, h1]; norm_num
        · rw [legendreSym.eq_one_iff]
          · rw [hcast, h4]; exact ⟨2, by norm_num⟩
          · rw [hcast, h4]
            intro h0
            have hd := (ZMod.natCast_eq_zero_iff 4 5).mp h0
            norm_num at hd
      rw [hleg5, one_mul] at hqr
      exact hqr
    simpa using (legendreSym.eq_one_iff p (by
      intro h0
      have hd : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using h0)
      exact hp5 ((Nat.dvd_prime_two_le (by decide : Nat.Prime 5) hp.two_le).mp hd))).mp hleg
  obtain ⟨s, hs⟩ := hsq5
  have hs2 : s ^ 2 = 5 := by rw [sq, ← hs]
  have hs_ne : s ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hs2
    have hd5 : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp hs2.symm
    exact hp5 ((Nat.dvd_prime_two_le (by decide : Nat.Prime 5) hp.two_le).mp hd5)
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    exact hp2 ((Nat.dvd_prime_two_le Nat.prime_two hp.two_le).mp hd2)
  let α : ZMod p := (1 + s) / 2
  let β : ZMod p := (1 - s) / 2
  have hα2 : α ^ 2 = α + 1 := by
    dsimp only [α]
    field_simp [h2_ne]
    linear_combination hs2
  have hβ2 : β ^ 2 = β + 1 := by
    dsimp only [β]
    field_simp [h2_ne]
    linear_combination hs2
  have hαβ : α * β = -1 := by
    dsimp only [α, β]
    field_simp [h2_ne]
    linear_combination -hs2
  -- Binet's formula in ZMod p: s * F_n = α^n - β^n
  have hbinet : ∀ n : ℕ, s * (Nat.fib n : ZMod p) = α ^ n - β ^ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 => simp
      | 1 =>
        simp only [Nat.fib_one, Nat.cast_one, mul_one, pow_one, α, β]
        field_simp [h2_ne]
        ring
      | n + 2 =>
        rw [Nat.fib_add_two, Nat.cast_add, mul_add, ih n (by omega), ih (n + 1) (by omega)]
        rw [pow_add α n 2, pow_add β n 2, hα2, hβ2]
        ring
  exact ⟨s, α, β, hs_ne, hαβ, hbinet⟩

/-- In the first split-prime column the rank is 2 modulo 4. -/
lemma rank_mod_four_of_split_mod_four_three {p : ℕ} (hp : p.Prime)
    (hsplit : p % 5 = 1 ∨ p % 5 = 4) (hp4 : p % 4 = 3) :
    sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k} % 4 = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨s, α, β, hs, hαβ, hbinet⟩ := split_prime_binet hp hp2 hsplit
  have hα : α ≠ 0 := by
    intro h
    rw [h, zero_mul] at hαβ
    exact one_ne_zero (neg_eq_zero.mp hαβ.symm)
  have hβ : β ≠ 0 := by
    intro h
    rw [h, mul_zero] at hαβ
    exact one_ne_zero (neg_eq_zero.mp hαβ.symm)
  have hneg : (-1 : ZMod p) ≠ 1 := by
    intro h
    have htwo : (2 : ZMod p) = 0 := by linear_combination -h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp htwo
    have := Nat.le_of_dvd (by decide) hd
    have := hp.two_le
    omega
  obtain ⟨_, hiff⟩ := fib_dvd_iff_rho_dvd hp
  let r := sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k}
  let m := (p - 1) / 2
  have hm : 2 * m = p - 1 := by dsimp [m]; omega
  have hmOdd : Odd m := ⟨(p - 1) / 4, by dsimp [m]; omega⟩
  have hfull : r ∣ 2 * m := by
    apply (hiff _).mp
    rw [hm]
    have hzero := hbinet (p - 1)
    rw [ZMod.pow_card_sub_one_eq_one hα, ZMod.pow_card_sub_one_eq_one hβ, sub_self] at hzero
    exact (ZMod.natCast_eq_zero_iff _ p).mp ((mul_eq_zero.mp hzero).resolve_left hs)
  have hhalf : ¬ r ∣ m := by
    intro hd
    have hz := (ZMod.natCast_eq_zero_iff _ p).mpr ((hiff _).mpr hd)
    have heq := hbinet m
    rw [hz, mul_zero] at heq
    have heq' : α ^ m = β ^ m := sub_eq_zero.mp heq.symm
    have hprod : α ^ m * β ^ m = -1 := by
      rw [← mul_pow, hαβ, hmOdd.neg_one_pow]
    rw [← heq', ← pow_two, ← pow_mul, mul_comm m 2, hm,
      ZMod.pow_card_sub_one_eq_one hα] at hprod
    exact hneg hprod.symm
  have hnodd : ¬ Odd r := by
    intro ho
    exact hhalf (ho.coprime_two_right.dvd_of_dvd_mul_left hfull)
  have hn4 : ¬ 4 ∣ r := by
    intro h
    have hmEven : 4 ∣ 2 * m := h.trans hfull
    rw [Nat.odd_iff] at hmOdd
    omega
  change r % 4 = 2
  rw [Nat.odd_iff] at hnodd
  omega

/-- For primes `p = 21` or `29 (mod 40)`, `4` does not divide `rho p`. -/
lemma not_four_dvd_rho_mod40 {p : ℕ} (hp : p.Prime) (hmod : p % 40 = 21 ∨ p % 40 = 29) :
    sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k} % 4 ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hp5mod : p % 5 = 1 ∨ p % 5 = 4 := by omega
  obtain ⟨s, α, β, hs_ne, hαβ, hbinet⟩ := split_prime_binet hp hp2 hp5mod
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have := Nat.le_of_dvd (by decide) hd2
    omega
  -- Show F_{(p-1)/2} = 0 in ZMod p.
  let h := (p - 1) / 2
  have hh_eq : 2 * h = p - 1 := by dsimp only [h]; omega
  have hh_even : Even h := ⟨(p - 1) / 4, by dsimp only [h]; omega⟩
  have hh_pos : 0 < h := by dsimp only [h]; omega
  have hα_ne : α ≠ 0 := fun h0 => by rw [h0, zero_mul] at hαβ; exact one_ne_zero (neg_eq_zero.mp hαβ.symm)
  have hβ_ne : β ≠ 0 := fun h0 => by rw [h0, mul_zero] at hαβ; exact one_ne_zero (neg_eq_zero.mp hαβ.symm)
  have hα_sq : (α ^ h) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm h 2, hh_eq]
    exact ZMod.pow_card_sub_one_eq_one hα_ne
  have hβ_sq : (β ^ h) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm h 2, hh_eq]
    exact ZMod.pow_card_sub_one_eq_one hβ_ne
  have hprod_h : α ^ h * β ^ h = 1 := by
    rw [← mul_pow, hαβ, hh_even.neg_one_pow]
  have hαβ_eq : α ^ h = β ^ h := by
    rcases sq_eq_one_iff.mp hα_sq with h1 | h1 <;> rcases sq_eq_one_iff.mp hβ_sq with h2 | h2
    · rw [h1, h2]
    · rw [h1, h2, one_mul] at hprod_h
      have h20 : (2 : ZMod p) = 0 := by linear_combination -hprod_h
      exact absurd h20 h2_ne
    · rw [h1, h2, mul_one] at hprod_h
      have h20 : (2 : ZMod p) = 0 := by linear_combination -hprod_h
      exact absurd h20 h2_ne
    · rw [h1, h2]
  have hfib_h : p ∣ Nat.fib h := by
    have hz : s * (Nat.fib h : ZMod p) = 0 := by rw [hbinet h, hαβ_eq, sub_self]
    exact (ZMod.natCast_eq_zero_iff _ p).mp ((mul_eq_zero.mp hz).resolve_left hs_ne)
  obtain ⟨_, hrho_iff⟩ := fib_dvd_iff_rho_dvd hp
  have hdvd_h : sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k} ∣ h := (hrho_iff h).mp hfib_h
  intro hmod0
  have h4dvd : 4 ∣ h := (Nat.dvd_of_mod_eq_zero hmod0).trans hdvd_h
  have : h % 4 = 2 := by dsimp only [h]; omega
  omega

theorem main : H1 → H2 → H3 → (R015718Anchor.density_1_9_1 ∧ R015718Anchor.density_1_9_2 ∧
      R015718Anchor.density_1_9_4 ∧ R015718Anchor.density_21_29_1 ∧
      R015718Anchor.density_21_29_4) := by
  classical
  intro h1 h2 h3
  -- Helper: fibZeros p = 1 <-> rho p % 4 = 2, fibZeros p = 4 <-> Odd (rho p), fibZeros p = 2 <-> rho p % 4 = 0
  have hchar : ∀ {p : ℕ}, p.Prime → p ≠ 2 →
      let rho := sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k}
      (R015718Anchor.fibZeros p = 1 ↔ rho % 4 = 2) ∧
      (R015718Anchor.fibZeros p = 2 ↔ rho % 4 = 0) ∧
      (R015718Anchor.fibZeros p = 4 ↔ Odd rho) := by
    intro p hp hp2
    obtain ⟨h4, h1', h2'⟩ := vinson_fibZeros hp hp2
    set rho := sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k}
    have hcases : Odd rho ∨ rho % 4 = 2 ∨ rho % 4 = 0 := by
      rcases Nat.even_or_odd rho with ⟨k, hk⟩ | ho
      · by_cases h4k : rho % 4 = 0
        · exact Or.inr (Or.inr h4k)
        · exact Or.inr (Or.inl (by omega))
      · exact Or.inl ho
    refine ⟨⟨fun hv => ?_, h1'⟩, ⟨fun hv => ?_, h2'⟩, ⟨fun hv => ?_, h4⟩⟩
    · rcases hcases with ho | hm2 | hm0
      · rw [h4 ho] at hv; omega
      · exact hm2
      · rw [h2' hm0] at hv; omega
    · rcases hcases with ho | hm2 | hm0
      · rw [h4 ho] at hv; omega
      · rw [h1' hm2] at hv; omega
      · exact hm0
    · rcases hcases with ho | hm2 | hm0
      · exact ho
      · rw [h1' hm2] at hv; omega
      · rw [h2' hm0] at hv; omega
  -- 1. densityMod40 1 9 1 -> 1/6
  have hd19_1 : Tendsto (R015718Anchor.densityMod40 1 9 1) atTop (𝓝 (1 / 6)) := by
    refine h1.congr fun x => ?_
    unfold R015718Anchor.densityMod40 R015718Anchor.primesMod40
    congr 3
    apply Finset.filter_congr
    intro p hp
    obtain ⟨_, hpr, hmod⟩ := Finset.mem_filter.mp hp
    exact (hchar hpr (by omega)).1.symm
  -- 2. densityMod40 1 9 4 -> 1/6
  have hd19_4 : Tendsto (R015718Anchor.densityMod40 1 9 4) atTop (𝓝 (1 / 6)) := by
    refine h2.congr fun x => ?_
    unfold R015718Anchor.densityMod40 R015718Anchor.primesMod40
    congr 3
    apply Finset.filter_congr
    intro p hp
    obtain ⟨_, hpr, hmod⟩ := Finset.mem_filter.mp hp
    exact (hchar hpr (by omega)).2.2.symm
  -- 3. densityMod40 1 9 2 -> 2/3 (from 1 - 1/6 - 1/6 = 2/3)
  have hd19_2 : Tendsto (R015718Anchor.densityMod40 1 9 2) atTop (𝓝 (2 / 3)) := by
    have hsum_tend : Tendsto (fun x : ℕ =>
        1 - R015718Anchor.densityMod40 1 9 1 x - R015718Anchor.densityMod40 1 9 4 x)
        atTop (𝓝 (1 - 1 / 6 - 1 / 6 : ℝ)) :=
      (tendsto_const_nhds.sub hd19_1).sub hd19_4
    rw [show (1 - 1 / 6 - 1 / 6 : ℝ) = 2 / 3 by norm_num] at hsum_tend
    refine hsum_tend.congr' ?_
    filter_upwards [eventually_ge_atTop 42] with x hx
    have hne : (R015718Anchor.primesMod40 1 9 x).Nonempty :=
      ⟨41, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by decide, Or.inl (by decide)⟩⟩
    have hpos : ((R015718Anchor.primesMod40 1 9 x).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
    set S := R015718Anchor.primesMod40 1 9 x
    have hpart : (S.filter (fun p => R015718Anchor.fibZeros p = 1)).card +
        (S.filter (fun p => R015718Anchor.fibZeros p = 2)).card +
        (S.filter (fun p => R015718Anchor.fibZeros p = 4)).card = S.card := by
      have hd12 : Disjoint (S.filter (fun p => R015718Anchor.fibZeros p = 1))
          (S.filter (fun p => R015718Anchor.fibZeros p = 2)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      have hd124 : Disjoint (S.filter (fun p => R015718Anchor.fibZeros p = 1) ∪
          S.filter (fun p => R015718Anchor.fibZeros p = 2))
          (S.filter (fun p => R015718Anchor.fibZeros p = 4)) := by
        rw [Finset.disjoint_union_left]
        exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h4 => by omega,
          Finset.disjoint_filter.mpr fun _ _ h2 h4 => by omega⟩
      rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd124]
      congr 1
      ext p
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
      · intro hp
        obtain ⟨_, hpr, hmod⟩ := Finset.mem_filter.mp hp
        obtain ⟨h4, h1', h2'⟩ := vinson_fibZeros hpr (by omega)
        set rho := sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k}
        rcases Nat.even_or_odd rho with ⟨k, hk⟩ | ho
        · by_cases h4k : rho % 4 = 0
          · exact Or.inl (Or.inr ⟨hp, h2' h4k⟩)
          · exact Or.inl (Or.inl ⟨hp, h1' (by omega)⟩)
        · exact Or.inr ⟨hp, h4 ho⟩
    unfold R015718Anchor.densityMod40
    have hpartR : ((S.filter (fun p => R015718Anchor.fibZeros p = 1)).card : ℝ) +
        ((S.filter (fun p => R015718Anchor.fibZeros p = 2)).card : ℝ) +
        ((S.filter (fun p => R015718Anchor.fibZeros p = 4)).card : ℝ) = (S.card : ℝ) := by
      exact_mod_cast hpart
    field_simp [hpos]
    linarith
  -- 4. densityMod40 21 29 4 -> 1/2
  have hd2129_4 : Tendsto (R015718Anchor.densityMod40 21 29 4) atTop (𝓝 (1 / 2)) := by
    refine h3.congr fun x => ?_
    unfold R015718Anchor.densityMod40 R015718Anchor.primesMod40
    congr 3
    apply Finset.filter_congr
    intro p hp
    obtain ⟨_, hpr, hmod⟩ := Finset.mem_filter.mp hp
    exact (hchar hpr (by omega)).2.2.symm
  -- 5. densityMod40 21 29 1 -> 1/2 (from 1 - 1/2 = 1/2 since fibZeros p in {1, 4})
  have hd2129_1 : Tendsto (R015718Anchor.densityMod40 21 29 1) atTop (𝓝 (1 / 2)) := by
    have hsum_tend : Tendsto (fun x : ℕ => 1 - R015718Anchor.densityMod40 21 29 4 x)
        atTop (𝓝 (1 - 1 / 2 : ℝ)) := tendsto_const_nhds.sub hd2129_4
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at hsum_tend
    refine hsum_tend.congr' ?_
    filter_upwards [eventually_ge_atTop 30] with x hx
    have hne : (R015718Anchor.primesMod40 21 29 x).Nonempty :=
      ⟨29, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by decide, Or.inr (by decide)⟩⟩
    have hpos : ((R015718Anchor.primesMod40 21 29 x).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
    set S := R015718Anchor.primesMod40 21 29 x
    have hpart : (S.filter (fun p => R015718Anchor.fibZeros p = 1)).card +
        (S.filter (fun p => R015718Anchor.fibZeros p = 4)).card = S.card := by
      have hd14 : Disjoint (S.filter (fun p => R015718Anchor.fibZeros p = 1))
          (S.filter (fun p => R015718Anchor.fibZeros p = 4)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h4 => by omega
      rw [← Finset.card_union_of_disjoint hd14]
      congr 1
      ext p
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      · intro hp
        obtain ⟨_, hpr, hmod⟩ := Finset.mem_filter.mp hp
        obtain ⟨h4, h1', _⟩ := vinson_fibZeros hpr (by omega)
        have hnot0 := not_four_dvd_rho_mod40 hpr hmod
        set rho := sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k}
        rcases Nat.even_or_odd rho with ⟨k, hk⟩ | ho
        · exact Or.inl ⟨hp, h1' (by omega)⟩
        · exact Or.inr ⟨hp, h4 ho⟩
    unfold R015718Anchor.densityMod40
    have hpartR : ((S.filter (fun p => R015718Anchor.fibZeros p = 1)).card : ℝ) +
        ((S.filter (fun p => R015718Anchor.fibZeros p = 4)).card : ℝ) = (S.card : ℝ) := by
      exact_mod_cast hpart
    field_simp [hpos]
    linarith
  exact ⟨hd19_1, hd19_2, hd19_4, hd2129_1, hd2129_4⟩

end OMA.R_oeis_a001176_R1

/-!
Compatibility port from Mathlib PR #43238 at 99fb99cb24fb9e339255260a2090c4770563fa43.
All imported modules still come from the pinned Mathlib. The declarations
added after that pin are reproduced below under their original copyright.
-/

/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
-/

noncomputable section

open scoped Topology ContDiff
open Filter Metric Real Finset Function

namespace SchwartzMap

variable {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F} [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφ1 : φ =ᶠ[𝓝 0] 1)
  (f : 𝓢(E, F))

include hφ hφc hφ1 in
/-- Multiplying a Schwartz function `f` by the rescaled cutoff `fun x ↦ φ (ε • x)` converges to
`f` in each Schwartz seminorm as `ε → 0`, when `φ` is smooth, compactly supported, and equal to
`1` near the origin. -/
lemma tendsto_seminorm_smulLeftCLM_comp_smul_sub (k n : ℕ) :
    Tendsto
      (fun ε : ℝ ↦ (smulLeftCLM F (fun x ↦ φ (ε • x)) f - f).seminorm ℝ k n) (𝓝 0) (𝓝 0) := by
  obtain ⟨r, hr, hφr⟩ := eventually_nhds_iff_ball.mp hφ1
  obtain ⟨A, hA0, hA⟩ := PisanoDensityCompat.exists_bound_iteratedFDeriv hφc hφ n
  have hψ : ∀ i ≤ n, ∀ y, ‖iteratedFDeriv ℝ i (fun z ↦ φ z - 1) y‖ ≤ A + 1 := by
    rintro (- | i) hi y
    · grind [norm_iteratedFDeriv_zero, norm_sub_le, norm_one, hA 0 hi y]
    · rw [fun_iteratedFDeriv_sub_apply (hφ.contDiffAt.of_le (mod_cast le_top)) contDiffAt_const,
        iteratedFDeriv_succ_const, Pi.zero_apply, sub_zero]
      linarith [hA _ hi y]
  refine squeeze_zero' (g := fun ε ↦
      ‖ε‖ * (∑ i ∈ range (n + 1), n.choose i * (A + 1) * f.seminorm ℝ (k + 1) (n - i)) / r)
    (.of_forall fun _ ↦ apply_nonneg _ _) ?_
    (by simpa only [zero_mul, zero_div] using (tendsto_norm_zero.mul_const _).div_const r)
  filter_upwards [closedBall_mem_nhds (0 : ℝ) one_pos] with ε hε
  have hg : ∀ i ≤ n, ∀ x, ‖iteratedFDeriv ℝ i (fun y ↦ φ (ε • y) - 1) x‖ ≤ A + 1 := by
    intro i hi x
    rw [iteratedFDeriv_comp_const_smul (f := fun z ↦ φ z - 1) _
      ((hφ.sub contDiff_const).of_le (mod_cast le_top)), norm_smul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hε))).trans (hψ i hi _)
  have hsmul : ⇑(smulLeftCLM F (fun x ↦ φ (ε • x)) f - f) = fun x ↦ (φ (ε • x) - 1) • f x := by
    ext x
    simp [show (fun x ↦ φ (ε • x)).HasTemperateGrowth by fun_prop, sub_smul]
  refine seminorm_le_bound ℝ k n _ (by positivity) fun x ↦ ?_
  rw [hsmul, le_div_iff₀ hr]
  rcases lt_or_ge ‖ε • x‖ r with hx | hx
  · have : (fun y ↦ (φ (ε • y) - 1) • f y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isOpen_ball.preimage (continuous_const_smul ε)).mem_nhds
        (mem_ball_zero_iff.mpr hx)] with y hy
      simp [hφr (ε • y) hy]
    calc
      _ = (0 : ℝ) := by simp [(this.iteratedFDeriv ℝ n).eq_of_nhds]
      _ ≤ _ := by positivity
  · rw [norm_smul] at hx
    calc
      _ ≤ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y ↦ (φ (ε • y) - 1) • f y) x‖ * (‖ε‖ * ‖x‖) := by
          gcongr
      _ ≤ ‖ε‖ * ∑ i ∈ range (n + 1), n.choose i *
            ‖iteratedFDeriv ℝ i (fun y ↦ φ (ε • y) - 1) x‖ *
            (‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (n - i) f x‖) := by
          grw [norm_iteratedFDeriv_smul_le (by fun_prop) (f.smooth ⊤) x (mod_cast le_top)]
          simp only [mul_sum, sum_mul]
          exact (sum_congr rfl fun _ _ ↦ by ring).le
      _ ≤ _ := by
          gcongr with i hi
          · exact hg i (by grind) x
          · exact le_seminorm ℝ _ _ f x

include hφ hφc hφ1 in
/-- As `ε → 0`, multiplying `f` by the rescaled cutoff `fun x ↦ φ (ε • x)` converges to `f` in
the Schwartz topology, for any smooth, compactly supported `φ` equal to `1` near the origin. -/
theorem tendsto_smulLeftCLM_comp_smul :
    Tendsto (fun ε : ℝ ↦ smulLeftCLM F (fun x ↦ φ (ε • x)) f) (𝓝 0) (𝓝 f) := by
  rw [(schwartz_withSeminorms ℝ E F).tendsto_nhds]
  rintro ⟨k, n⟩ δ hδ
  simpa using (tendsto_seminorm_smulLeftCLM_comp_smul_sub hφ hφc hφ1 f k n).eventually
    (isOpen_Iio.mem_nhds hδ)

/-- Compactly supported Schwartz functions are dense in `𝓢(E, F)`. -/
theorem dense_hasCompactSupport [FiniteDimensional ℝ E] :
    Dense {f : 𝓢(E, F) | HasCompactSupport (f : E → F)} := by
  intro f
  set b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩ with hb
  refine mem_closure_of_tendsto ((tendsto_smulLeftCLM_comp_smul b.contDiff b.hasCompactSupport
    b.eventuallyEq_one f).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hcs : HasCompactSupport (fun x ↦ b (ε • x)) := b.hasCompactSupport.comp_smul hε
  rw [smulLeftCLM_apply <| hcs.hasTemperateGrowth <| b.contDiff.comp <| contDiff_const_smul _]
  exact hcs.smul_right

end SchwartzMap
end

/-
Copyright (c) 2026 The PrimeNumberTheoremAnd contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jose Francisco Antonio Balderas, Vincent Beffara, Alex Kontorovich, Terence Tao,
  Ruben Van de Velde, Arend Mellendijk, Alastair Irving
-/

noncomputable section

open Complex hiding log
open Real MeasureTheory Filter Set FourierTransform LSeries Asymptotics SchwartzMap
  Function
open scoped Topology ContDiff ComplexConjugate

namespace SchwartzMap

variable (ψ : 𝓢(ℝ, ℂ)) (u : ℝ)

private def Q : ℝ := (𝓕 ψ).seminorm ℝ 0 0 + (𝓕 ψ).seminorm ℝ 2 0

private lemma Q_nonneg : 0 ≤ ψ.Q := add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)

private lemma continuous_Q : Continuous Q :=
  (((schwartz_withSeminorms ℝ ℝ ℂ).continuous_seminorm (0, 0)).comp (by fun_prop)).add
    (((schwartz_withSeminorms ℝ ℝ ℂ).continuous_seminorm (2, 0)).comp (by fun_prop))

private lemma norm_fourier_le_Q_mul : ‖𝓕 ψ u‖ ≤ ψ.Q * (1 + u ^ 2)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < 1 + u ^ 2), Q]
  have h := norm_pow_mul_le_seminorm ℝ (𝓕 ψ) 2 u
  rw [Real.norm_eq_abs, sq_abs] at h
  linarith [norm_le_seminorm ℝ (𝓕 ψ) u]

end SchwartzMap

namespace WienerIkehara

private lemma integral_cexp_neg_mul_Ioi_neg_log {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    ∫ u in Ioi (-log x), Complex.exp (-s * u) = (x : ℂ) ^ s / s := by
  rw [integral_exp_mul_complex_Ioi (by simpa using hs), neg_div_neg_eq,
    Complex.cpow_def_of_ne_zero (mod_cast hx.ne'), Complex.ofReal_neg, neg_mul_neg,
    Complex.ofReal_log hx.le, mul_comm s]

variable (f : ℕ → ℝ) (A : ℝ) (σ : ℝ) (φ : 𝓢(ℝ, ℂ)) (x : ℝ)

private abbrev c₀ := π⁻¹ * 2⁻¹

private def S₁ : ℂ := ∑' n, term (fun n : ℕ ↦ (f n : ℂ)) σ n * φ (c₀ * log (n / x))

private def S₂ : ℂ := A * ↑(x ^ (1 - σ)) * ∫ u in Ici (-log x), rexp (-u * (σ - 1)) * φ (c₀ * u)

private def S : ℂ := S₁ f σ φ x - S₂ A σ φ x

private lemma S₂_one : S₂ A 1 φ x = A * ∫ u in Ici (-log x), φ (c₀ * u) := by
  simp [S₂]

/- The data and hypotheses for the Wiener-Ikehara theorem, supplied as individual hypotheses:
a nonnegative function `f` (`hpos`) obeying a Chebyshev-type bound with constant `C` (`bound`),
an asymptotic constant `A`, and a continuous extension `G` of `s ↦ LSeries f s - A / (s - 1)`
to `re s ≥ 1` (`hG`, `hG'`). -/
variable {f : ℕ → ℝ} {C A : ℝ} {G : ℂ → ℂ} (bound : ∀ n, ∑ i ∈ .range n, f i ≤ C * n)
  (hG : ContinuousOn G {s | 1 ≤ s.re})
  (hG' : EqOn G (fun s ↦ LSeries (fun n : ℕ ↦ (f n : ℂ)) s - A / (s - 1)) {s | 1 < s.re}) (hpos : 0 ≤ f)

include bound hpos in
private lemma C_nonneg : 0 ≤ C := (hpos 0).trans (by simpa using bound 1)

section FourierIdentities

variable {x σ : ℝ} (ψ : 𝓢(ℝ, ℂ)) (hx : 0 < x) (hσ : 1 < σ)

include hpos bound hσ in
private lemma lSeriesSummable : LSeriesSummable (fun n : ℕ ↦ (f n : ℂ)) (σ : ℂ) := by
  refine LSeriesSummable_of_sum_norm_bigO_and_nonneg (r := 1) ?_ hpos zero_le_one (by simpa)
  refine isBigO_of_le' (c := 2 * C) _ fun n ↦ ?_
  rw [norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ hpos k), rpow_one, Real.norm_natCast]
  calc
    _ ≤ ∑ k ∈ .range (2 * n), f k :=
      Finset.sum_le_sum_of_subset_of_nonneg (by grind) fun k _ _ ↦ hpos k
    _ ≤ _ := (bound (2 * n)).trans_eq (by push_cast; ring)

include hx in
private lemma fourierChar_neg_mul_log_div {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    (𝐞 (-(c₀ * log (n / x) * t)) : ℂ) = x ^ (t * I) / n ^ (t * I) := by
  simp [fourierChar_apply, cpow_def_of_ne_zero, hx.ne', hn, ← Complex.exp_sub, log_div,
    ofReal_log, hx.le]
  congr
  field

include bound hpos hx hσ in
private lemma sum_term_mul_fourier_eq :
    S₁ f σ (𝓕 ψ) x = ∫ t : ℝ, LSeries (fun n : ℕ ↦ (f n : ℂ)) (σ + t * I) * ψ t * x ^ (t * I) :=
  calc
    _ = ∑' n, ∫ t, term (fun n : ℕ ↦ (f n : ℂ)) σ n * 𝐞 (-(c₀ * log (n / x) * t)) • ψ t := by
      simp [S₁, fourier_coe, fourier_eq, integral_const_mul]
    _ = ∫ t, ∑' n, _ := by
      refine integral_tsum_of_summable_integral_norm (fun n ↦ ?_) ?_
      · exact (ψ.integrable.norm.const_mul ‖term (fun n : ℕ ↦ (f n : ℂ)) σ n‖).mono' (by fun_prop)
          (.of_forall fun t ↦ by simp)
      · simpa [integral_const_mul] using
          (lSeriesSummable bound hpos hσ).norm.mul_right (∫ t, ‖ψ t‖)
    _ = _ := by
      congr with t
      rw [LSeries, mul_assoc, ← tsum_mul_right]
      congr with n
      by_cases hn : n = 0
      · simp [*]
      rw [Circle.smul_def, fourierChar_neg_mul_log_div hx hn]
      simp [cpow_add, field, *]

include hx hσ in
private lemma mul_integral_exp_mul_fourierChar_eq (t : ℝ) :
    ↑(x ^ (1 - σ)) * ∫ u in Ici (-log x), (rexp (-u * (σ - 1)) : ℂ) * 𝐞 (-(t * (c₀ * u))) =
      x ^ (t * I) / (σ + t * I - 1) := by
  have : ∫ u in Ici (-log x), (rexp (-u * (σ - 1)) : ℂ) * 𝐞 (-(t * (c₀ * u))) =
      ∫ u in Ioi (-log x), cexp (-(σ - 1 + t * I) * u) := by
    rw [integral_Ici_eq_integral_Ioi]
    congr with u
    push_cast [fourierChar_apply, ← Complex.exp_add]
    congr 1
    field
  rw [this, integral_cexp_neg_mul_Ioi_neg_log hx (by simpa using hσ), ofReal_cpow hx.le,
    mul_div_assoc', ← cpow_add _ _ (mod_cast hx.ne')]
  push_cast
  ring_nf

include hx hσ in
private lemma integral_exp_mul_fourier_eq :
    S₂ A σ (𝓕 ψ) x = A * ∫ t, (1 / (σ + t * I - 1)) * ψ t * x ^ (t * I) := by
  have hint : IntegrableOn (fun u ↦ rexp (-u * (σ - 1))) (Ici (-log x)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    simpa only [neg_mul, mul_neg, mul_comm _ (σ - 1)] using
      exp_neg_integrableOn_Ioi (-log x) (sub_pos.mpr hσ)
  rw [S₂, mul_assoc]; congr 1
  calc
  _ = ↑(x ^ (1 - σ)) * ∫ u in Ici (-log x),
      ∫ t, (rexp (-u * (σ - 1)) : ℂ) • 𝐞 (-(t * (c₀ * u))) • ψ t := by
    simp_rw [fourier_coe, fourier_real_eq, ← smul_eq_mul, ← integral_smul]
  _ = ↑(x ^ (1 - σ)) * ∫ t, ∫ u in Ici (-log x), _ :=
    congr(_ * $(integral_integral_swap ((Integrable.mul_prod hint ψ.integrable.norm).mono'
      (by fun_prop) (.of_forall fun ⟨u, t⟩ ↦ by simp [Complex.norm_exp]))))
  _ = _ := by
    rw [← integral_const_mul]
    congr with t
    simp_rw [Circle.smul_def, smul_smul, smul_eq_mul, integral_mul_const]
    rw [← mul_assoc, mul_integral_exp_mul_fourierChar_eq hx hσ]
    ring

include hx in
private lemma continuous_cpow_mul_I : Continuous fun t : ℝ ↦ (x : ℂ) ^ (t * I) :=
  continuous_const.cpow (by fun_prop) (by simp [hx])

include bound hpos hG hG' hx in

private lemma sum_term_mul_sub_mul_integral_eq {ψ : 𝓢(ℝ, ℂ)} (hψ : HasCompactSupport ψ)
    {σ : ℝ} (hσ : 1 < σ) : S f A σ (𝓕 ψ) x = ∫ t : ℝ, G (σ + t * I) * ψ t * x ^ (t * I) := by
  have hσt (t : ℝ) : 1 < (σ + t * I).re := by simpa using hσ
  have (t : ℝ) : (σ : ℂ) + t * I - 1 ≠ 0 := ne_zero_of_re_pos (by simpa using hσ)
  have hcpow := continuous_cpow_mul_I hx
  have hGc : Continuous fun t : ℝ ↦ G (σ + t * I) :=
    hG.comp_continuous (by fun_prop) fun t ↦ (hσt t).le
  have hint₁ : Integrable fun t : ℝ ↦ G (σ + t * I) * ψ t * x ^ (t * I) :=
    ((hGc.mul ψ.continuous).mul hcpow).integrable_of_hasCompactSupport hψ.mul_left.mul_right
  have hint₂ : Integrable fun t : ℝ ↦ A * (1 / (σ + t * I - 1) * ψ t * x ^ (t * I)) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) hψ.mul_left.mul_right.mul_left
  rw [S, sum_term_mul_fourier_eq bound hpos ψ hx hσ, integral_exp_mul_fourier_eq ψ hx hσ,
    sub_eq_iff_eq_add, ← integral_const_mul, ← integral_add hint₁ hint₂]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [hG' (hσt t)]
  ring

end FourierIdentities

section Weight

variable {a c t x : ℝ} {n : ℕ}

private def w (t : ℝ) : ℝ := (t * (1 + (c₀ * log t) ^ 2))⁻¹

private lemma w_nonneg (ht : 0 ≤ t) : 0 ≤ w t := by rw [w]; positivity

private lemma hasDerivAt_w (ht : t ≠ 0) : HasDerivAt w
    (- (c₀ ^ 2 * (log t + 1) ^ 2 + (1 - c₀) * (1 + c₀)) * w t ^ 2) t := by
  have : HasDerivAt (fun t ↦ t * (1 + (c₀ * log t) ^ 2))
      (1 + 2 * c₀ ^ 2 * log t + (c₀ * log t) ^ 2) t := by
    have h := (hasDerivAt_id' t).mul ((((hasDerivAt_log ht).const_mul c₀).pow 2).const_add 1)
    refine h.congr_deriv ?_
    norm_num [id]
    field_simp [ht] <;> ring
  refine (this.inv (mul_ne_zero ht (by positivity))).congr_deriv ?_
  rw [div_eq_mul_inv, w, inv_pow]
  congr 1
  ring

private lemma antitoneOn_w : AntitoneOn w (Ioi 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _)
    (fun _ _ ↦ (hasDerivAt_w (by grind)).continuousAt.continuousWithinAt)
    (fun _ _ ↦ (hasDerivAt_w (fun _ ↦ by simp_all)).hasDerivWithinAt)
    fun x _ ↦ ?_
  have : 0 < c₀ ^ 2 * (log x + 1) ^ 2 + (1 - c₀) * (1 + c₀) := by
    have : π⁻¹ ≤ 2⁻¹ := by simp [field, two_le_pi]
    positivity [(by nlinarith : 0 < 1 - π⁻¹ * 2⁻¹)]
  simp only [neg_mul, Left.neg_nonpos_iff]
  positivity

private lemma integrableOn_mul_w_div (hc : 0 < c) :
    IntegrableOn (fun t ↦ a * w (t / c)) (Ici 0) := by
  have (t) (ht : 0 < t) : t⁻¹ • (a * c * (1 + (c₀ * (log t - log c)) ^ 2)⁻¹) = a * w (t / c)
      := by
    have : 0 < 1 + (c₀ * (log t - log c)) ^ 2 := by positivity
    simp [w, log_div ht.ne' hc.ne', field]
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact ((PisanoDensityCompat.integrableOn_comp_log_Ioi_zero _).2
    (((PisanoDensityCompat.integrable_inv_one_add_mul_sq (by positivity)).comp_sub_right _).const_mul _)).congr_fun
    this measurableSet_Ioi

private lemma antitoneOn_inv_mul_w_div (hx : 0 < x) :
    AntitoneOn (fun t ↦ x⁻¹ * w (t / x)) (Ioc 0 n) := by
  intro u ⟨_, _⟩ v ⟨_, _⟩ huv
  apply mul_le_mul le_rfl ?_ (w_nonneg (by positivity)) (by positivity)
  exact antitoneOn_w (by rw [mem_Ioi]; positivity) (by rw [mem_Ioi]; positivity) (by grw [huv])

private lemma integrableOn_inv_mul_w_div (hx : 0 < x) :
    IntegrableOn (fun t ↦ x⁻¹ * w (t / x)) (Icc 0 n) :=
  .mono_set (integrableOn_mul_w_div (by positivity)) Icc_subset_Ici_self

private lemma inv_mul_w_div (hx : x ≠ 0) (t : ℝ) :
    x⁻¹ * w (t / x) = (t * (1 + (c₀ * log (t / x)) ^ 2))⁻¹ := by
  rw [w, ← mul_inv, ← mul_assoc, mul_div_cancel₀ t hx]

private lemma inv_mul_w_div_le_one (hx : x ≠ 0) (ht : 1 ≤ t) : x⁻¹ * w (t / x) ≤ 1 := by
  rw [inv_mul_w_div hx]
  exact inv_le_one_of_one_le₀ <| one_le_mul_of_one_le_of_one_le ht <|
    le_add_of_nonneg_right (sq_nonneg _)

private lemma antitone_ite_w (hx : 0 < x) :
    Antitone fun i : ℕ ↦ if i = 0 then (1 : ℝ) else x⁻¹ * w (i / x) := by
  intro i j hij
  rcases eq_or_ne j 0 with rfl | hj
  · simp [Nat.le_zero.mp hij]
  simp only [hj, ↓reduceIte]
  split_ifs with hi
  · exact inv_mul_w_div_le_one hx.ne' (mod_cast Nat.one_le_iff_ne_zero.mpr hj)
  · gcongr
    exact antitoneOn_w (by rw [mem_Ioi]; positivity) (by rw [mem_Ioi]; positivity) (by gcongr)

end Weight

section LimitingFourierIdentity

private lemma tendsto_integral_mul_cpow_mul_I {ψ : ℝ → ℂ} :
    Tendsto (fun x : ℝ ↦ ∫ t, ψ t * x ^ (t * I)) atTop (𝓝 0) := by
  have : ∀ᶠ x : ℝ in atTop, ∫ t, ψ t * x ^ (t * I) = ∫ t, ψ t * exp (log x * t * I) := by
    filter_upwards [eventually_ne_atTop 0, eventually_ge_atTop 0] with x hx hx'
    refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)
    simp [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx), ofReal_log hx', mul_assoc]
  simp_rw [tendsto_congr' this]
  convert_to Tendsto (fun x ↦ 𝓕 ψ (-c₀ * log x)) atTop (𝓝 0)
  · ext; congr with _
    simp only [← ofReal_mul, mul_comm (ψ _), fourierChar, Circle.exp,
      innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, AddChar.coe_mk, mul_neg]
    congr; field
  exact (zero_at_infty_fourier ψ).comp <| Tendsto.mono_right
    (tendsto_log_atTop.const_mul_atTop_of_neg (by simp [pi_pos])) atBot_le_cocompact

private abbrev C₀ := 1 + ∫ t in Ioi 0, w t

private lemma C₀_nonneg : 0 ≤ C₀ :=
  add_nonneg zero_le_one (setIntegral_nonneg measurableSet_Ioi (by grind [w_nonneg]))

variable {x : ℝ} (Ψ : 𝓢(ℝ, ℂ)) (hΨ : HasCompactSupport Ψ) (hx : 1 ≤ x) (n : ℕ)

include hx in
private lemma sum_range_ite_w_le :
    ∑ i ∈ .range n, (if i = 0 then 1 else x⁻¹ * w (i / x)) ≤ 1 + ∫ t in Ioi 0, w t := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  rcases n with _ | m
  · simpa using C₀_nonneg
  simp only [Finset.sum_range_succ', Nat.add_one_ne_zero, ↓reduceIte]
  rw [add_comm _ (1 : ℝ)]
  gcongr
  calc
    _ ≤ ∫ t in 0..m, x⁻¹ * w (t / x) := by
      simpa using PisanoDensityCompat.sum_le_integral_of_integrableOn 0 m (fun t ↦ x⁻¹ * w (t / x))
        (by simpa using antitoneOn_inv_mul_w_div hx₀)
        (by simpa using integrableOn_inv_mul_w_div hx₀)
    _ = ∫ t in 0..m / x, w t := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div w hx₀.ne',
        zero_div, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hx₀.ne', one_mul]
    _ ≤ ∫ t in Ioi 0, w t := by
      rw [intervalIntegral.integral_of_le (by positivity)]
      exact setIntegral_mono_set
        (by simpa using (integrableOn_mul_w_div (a := 1) zero_lt_one).mono_set Ioi_subset_Ici_self)
        (eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun t ht ↦ w_nonneg ht.le)
        (Filter.Eventually.of_forall (fun _ h ↦ Ioc_subset_Ioi_self h))

include bound hpos hx in
private lemma bound_sum_log_range :
    ∑ i ∈ .range n, ‖f i‖ / i * (1 + (c₀ * log (i / x)) ^ 2)⁻¹ ≤ C * C₀ := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have := C_nonneg bound hpos
  calc
    _ ≤ ∑ i ∈ .range n, ‖f i‖ * (if i = 0 then 1 else x⁻¹ * w (i / x)) := by
      gcongr 1 with i
      by_cases i = 0 <;> simp [*, w, field]
    _ ≤ ∑ i ∈ .range n, C * (if i = 0 then 1 else x⁻¹ * w (i / x)) :=
      PisanoDensityCompat.sum_mul_le_sum_mul_of_sum_range_le
        (fun k _ ↦ by simpa [mul_comm, Real.norm_of_nonneg (hpos _)] using bound k)
        (fun i ↦ by
          simp only [Pi.zero_apply]
          split_ifs
          exacts [zero_le_one, mul_nonneg (by positivity) (w_nonneg (by positivity))])
        ((antitone_ite_w hx₀).antitoneOn _)
    _ ≤ C * C₀ := by
      rw [← Finset.mul_sum]
      gcongr
      exact sum_range_ite_w_le hx n

include bound hpos hx in
private lemma summable_sum_log_range :
    Summable fun n ↦ ‖f n‖ / n * (1 + (c₀ * log (n / x)) ^ 2)⁻¹ := summable_of_sum_range_le
  (fun _ ↦ by positivity) (fun n ↦ by simpa using bound_sum_log_range bound hpos hx n)

private lemma norm_term_mul_le (x : ℝ) (f : ℕ → ℂ) (n : ℕ) :
    ‖(term f 1 n) * 𝓕 Ψ (c₀ * log (n / x))‖ ≤
    Ψ.Q * (‖f n‖ / n * (1 + (c₀ * log (n / x)) ^ 2)⁻¹) := by
  have hterm : term f 1 n = f n / n := by
    by_cases hn : n = 0
    · simp [hn]
    · simp [term_of_ne_zero', hn]
  rw [hterm, norm_mul, norm_div, Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left (Ψ.norm_fourier_le_Q_mul (c₀ * log (n / x)))
    (by positivity)).trans_eq (by ring)

include bound hpos hx in
private theorem tendsto_S₁ : Tendsto (S₁ f · (𝓕 Ψ) x) (𝓝[>] 1) (𝓝 (S₁ f 1 (𝓕 Ψ) x)) := by
  simp only [S₁]
  refine tendsto_tsum_of_dominated_convergence
    ((summable_sum_log_range bound hpos hx).mul_left Ψ.Q) (fun n ↦ ?_) ?_
  · refine (Continuous.tendsto ?_ 1).mono_left nhdsWithin_le_nhds
    rcases eq_or_ne n 0 with rfl | hn
    · simpa [term] using continuous_const
    · simp only [term, hn, ↓reduceIte]
      have hcis : ∀ z : ℂ, (n : ℂ) ^ z ≠ 0 :=
        fun z => Complex.cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast hn))
      have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      have hpow : Continuous (fun z : ℝ => (n : ℂ) ^ (z : ℂ)) :=
        Complex.continuous_ofReal.const_cpow (.inl hnC)
      exact (continuous_const.div₀ hpow (fun z => hcis z)).mul continuous_const
  · refine eventually_nhdsWithin_of_forall fun σ (hσ : 1 < σ) n ↦ ?_
    refine le_trans ?_ ((norm_term_mul_le Ψ x (fun n : ℕ ↦ (f n : ℂ)) n).trans_eq (by simp))
    simp only [norm_mul]
    gcongr
    exact norm_term_le_of_re_le_re _ (by simpa using hσ.le) n

include hx in
private theorem tendsto_S₂ : Tendsto (S₂ A · (𝓕 Ψ) x) (𝓝[>] 1) (𝓝 (S₂ A 1 (𝓕 Ψ) x)) := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  apply Tendsto.mul
  · exact (Continuous.tendsto (by fun_prop (disch := simp [hx₀.ne'])) 1).mono_left
      nhdsWithin_le_nhds
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ x * ‖𝓕 Ψ (c₀ * t)‖)
    (.of_forall fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop)) ?_
    (((𝓕 Ψ).integrable.comp_mul_left' (by positivity)).norm.const_mul x).restrict
    (.of_forall fun t ↦ (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds)
  filter_upwards [Ioo_mem_nhdsGT one_lt_two] with σ ⟨hσ₁, hσ₂⟩
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : -log x ≤ t)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (exp_nonneg _)]
  gcongr
  calc
    rexp (-t * (σ - 1)) ≤ rexp (log x) := exp_le_exp.mpr (by nlinarith [log_nonneg hx])
    _ = x := exp_log hx₀

include hG hΨ hx in
private theorem tendsto_integral_G_mul :
    Tendsto (fun σ : ℝ ↦ ∫ t : ℝ, G (σ + t * I) * Ψ t * x ^ (t * I)) (𝓝[>] 1)
      (𝓝 (∫ t : ℝ, G (1 + t * I) * Ψ t * x ^ (t * I))) := by
  have hcpow := continuous_cpow_mul_I (zero_lt_one.trans_le hx)
  have hGc : Continuous fun p : ℝ × ℝ ↦ G (max p.1 1 + p.2 * I) :=
    hG.comp_continuous (by fun_prop) fun p ↦ by simp
  have hF : Continuous (uncurry fun σ t : ℝ ↦ G (max σ 1 + t * I) * Ψ t * x ^ (t * I)) :=
    (hGc.mul (Ψ.continuous.comp continuous_snd)).mul (hcpow.comp continuous_snd)
  have hI (σ : ℝ) : ∫ (t : ℝ) in tsupport Ψ, G (max σ 1 + t * I) * Ψ t * x ^ (t * I) =
      ∫ t : ℝ, G (max σ 1 + t * I) * Ψ t * x ^ (t * I) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
      simp [image_eq_zero_of_notMem_tsupport ht]
  have := (continuous_parametric_integral_of_continuous (μ := volume) hF hΨ).tendsto 1
  simp only [hI] at this
  simp only [max_self, ofReal_one] at this
  refine (this.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
  simp only [max_eq_left hσ.le]

include bound hG hG' hpos hΨ in
private lemma tendsto_S_one_fourier_of_hasCompactSupport :
    Tendsto (S f A 1 (𝓕 Ψ)) atTop (𝓝 0) := by
  apply (tendsto_integral_mul_cpow_mul_I (ψ := fun t ↦ G (1 + t * I) * (Ψ t))).congr'
  filter_upwards [eventually_ge_atTop 1] with x hx
  rw [S]
  apply (tendsto_nhds_unique_of_eventuallyEq ((tendsto_S₁ bound hpos Ψ hx).sub (tendsto_S₂ Ψ hx))
    (tendsto_integral_G_mul hG Ψ hΨ hx) _).symm
  exact (eventuallyEq_nhdsWithin_iff.mpr (.of_forall fun σ hσ ↦
    sum_term_mul_sub_mul_integral_eq bound hG hG' hpos (by linarith) hΨ hσ))

end LimitingFourierIdentity

section LimitingFourierIdentitySchwartz

variable (Ψ φ φ' : 𝓢(ℝ, ℂ)) {x : ℝ} (hx : 1 ≤ x)

private lemma norm_setIntegral_fourier_le (x : ℝ) :
    ‖∫ u in Ici (-log x), 𝓕 Ψ (c₀ * u)‖ ≤ Ψ.Q * ∫ u, (1 + (c₀ * u) ^ 2)⁻¹ := by
  have hint : Integrable fun u : ℝ ↦ Ψ.Q * (1 + (c₀ * u) ^ 2)⁻¹ :=
    (integrable_inv_one_add_sq.comp_mul_left' (by positivity)).const_mul _
  rw [← integral_const_mul]
  exact (norm_integral_le_of_norm_le hint.integrableOn
    (.of_forall fun u ↦ Ψ.norm_fourier_le_Q_mul _)).trans
    (setIntegral_le_integral hint (.of_forall fun _ ↦ mul_nonneg Ψ.Q_nonneg (by positivity)))

include bound hpos hx in
private lemma summable_term_mul : Summable fun n ↦ ‖(term (fun n : ℕ ↦ (f n : ℂ)) 1 n) * 𝓕 Ψ (c₀ * log (n / x))‖ :=
  .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_term_mul_le Ψ x (fun n : ℕ ↦ (f n : ℂ)))
    (by simpa using (summable_sum_log_range bound hpos hx).const_smul Ψ.Q)

include bound hpos hx in
/-- The map `φ ↦ S f A 1 (𝓕 φ) x` is linear in the test function. -/
private lemma S_one_sub : S f A 1 (𝓕 (φ - φ')) x = S f A 1 (𝓕 φ) x - S f A 1 (𝓕 φ') x := by
  have hs (ψ : 𝓢(ℝ, ℂ)) := (summable_term_mul bound hpos ψ hx).of_norm
  have hi (ψ : 𝓢(ℝ, ℂ)) : IntegrableOn (fun u ↦ 𝓕 ψ (c₀ * u)) (Ici (-log x)) :=
    ((𝓕 ψ).integrable.comp_mul_left' (by positivity)).integrableOn
  have hfourier : 𝓕 (φ - φ') = 𝓕 φ - 𝓕 φ' :=
    map_sub (FourierTransform.fourierCLM ℝ (𝓢(ℝ, ℂ))) φ φ'
  simp only [S, S₁, S₂_one, hfourier, sub_apply, mul_sub, ofReal_one]
  rw [Summable.tsum_sub (hs φ) (hs φ'), integral_sub (hi φ) (hi φ')]
  ring

include bound hpos in

private lemma exists_norm_S_one_le :
    ∃ K, ∀ (φ : 𝓢(ℝ, ℂ)) {x : ℝ}, 1 ≤ x → ‖S f A 1 (𝓕 φ) x‖ ≤ φ.Q * K := by
  refine ⟨C * C₀ + |A| * ∫ u, (1 + (c₀ * u) ^ 2)⁻¹, fun φ x hx ↦ ?_⟩
  have h₁ : ‖S₁ f 1 (𝓕 φ) x‖ ≤ φ.Q * (C * C₀) := by
    rw [S₁, ofReal_one]
    refine (norm_tsum_le_tsum_norm (summable_term_mul bound hpos φ hx)).trans ?_
    calc
      _ ≤ ∑' n, φ.Q * (‖f n‖ / n * (1 + (c₀ * log (n / x)) ^ 2)⁻¹) :=
        (summable_term_mul bound hpos φ hx).tsum_mono
          ((summable_sum_log_range bound hpos hx).mul_left _)
          fun n ↦ (norm_term_mul_le φ x (fun n : ℕ ↦ (f n : ℂ)) n).trans_eq (by simp)
      _ ≤ _ := by
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (tsum_le_of_sum_range_le (fun _ ↦ by positivity)
          (bound_sum_log_range bound hpos hx)) φ.Q_nonneg
  have h₂ : ‖S₂ A 1 (𝓕 φ) x‖ ≤ φ.Q * (|A| * ∫ u, (1 + (c₀ * u) ^ 2)⁻¹) := by
    simp only [S₂_one, norm_mul, norm_real, norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (norm_setIntegral_fourier_le φ x) (abs_nonneg A)).trans_eq
      (by ring)
  rw [S]
  exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (mul_add ..).symm)

include bound hG hG' hpos in
private lemma tendsto_S_one_fourier : Tendsto (S f A 1 (𝓕 Ψ)) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := exists_norm_S_one_le (A := A) bound hpos
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨φ, hφQ : _ < ε / 2, hφcs⟩ := SchwartzMap.dense_hasCompactSupport.inter_open_nonempty
    {φ | (Ψ - φ).Q * K < ε / 2}
    (isOpen_lt ((SchwartzMap.continuous_Q.comp (by fun_prop)).mul continuous_const)
      continuous_const)
    ⟨Ψ, by simpa [Q] using half_pos hε⟩
  filter_upwards [eventually_ge_atTop 1, Metric.tendsto_nhds.mp
    (tendsto_S_one_fourier_of_hasCompactSupport bound hG hG' hpos φ hφcs) (ε / 2)
    (half_pos hε)] with x hx hφ
  rw [dist_zero_right] at hφ ⊢
  calc
    _ = ‖S f A 1 (𝓕 (Ψ - φ)) x + S f A 1 (𝓕 φ) x‖ := by
      rw [S_one_sub bound hpos Ψ φ hx, sub_add_cancel]
    _ < _ := by grw [norm_add_le, hφ, hK (Ψ - φ) hx, hφQ]; grind

end LimitingFourierIdentitySchwartz

section Smooth

variable {ψ : ℝ → ℂ} (hsmooth : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ)
    (hplus : tsupport ψ ⊆ Ioi 0)

include hplus in
private lemma eventually_eq_zero_of_tsupport_subset : ∀ᶠ x in 𝓝 0, ψ x = 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ lt_irrefl 0 <| mem_Ioi.mp (hplus h))

include hsupp hplus in
private theorem hasCompactSupport_comp_exp : HasCompactSupport (ψ ∘ rexp) := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop] at hsupp ⊢
  exact ⟨tendsto_exp_atBot <| eventually_eq_zero_of_tsupport_subset hplus,
    tendsto_exp_atTop hsupp.2⟩

private lemma eventually_setIntegral_Ioi_inv_eq (hψ : ∀ᶠ x in 𝓝 0, ψ x = 0) :
    ∀ᶠ x : ℝ in atTop, ∫ y in Ioi x⁻¹, ψ y = ∫ y in Ioi 0, ψ y := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp hψ
  filter_upwards [eventually_gt_atTop ε⁻¹] with x hx
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Ioi_subset_Ioi (inv_pos.mpr ((inv_pos.mpr hε).trans hx)).le) fun y ⟨hy, hy'⟩ ↦ h ?_).symm
  rw [Real.dist_eq, sub_zero, abs_of_pos (Set.mem_Ioi.mp hy)]
  exact (le_of_not_gt (fun hlt => hy' (Set.mem_Ioi.mpr hlt))).trans_lt (inv_lt_of_inv_lt₀ hε hx)

include hsmooth hsupp hplus in
/-- `y ↦ y * ψ y`, written in the variable `c₀ * log y`, is a Fourier transform. -/
private lemma exists_fourier_eq : ∃ g : 𝓢(ℝ, ℂ), ∀ y > 0, 𝓕 g (c₀ * log y) = y * ψ y := by
  let h x := rexp (2 * π * x) * ψ (exp (2 * π * x))
  have h1 : ContDiff ℝ ∞ h := by
    have : ContDiff ℝ ∞ fun x ↦ rexp (2 * π * x) := (contDiff_const.mul contDiff_id).exp
    exact (ofRealCLM.contDiff.comp this).mul (hsmooth.comp this)
  have h2 : HasCompactSupport h := by
    simpa using! (hasCompactSupport_comp_exp hsupp hplus).comp_smul two_pi_pos.ne' |>.mul_left
  refine ⟨𝓕⁻ (h2.toSchwartzMap h1), fun y hy ↦ ?_⟩
  simp only [fourier_fourierInv_eq, HasCompactSupport.toSchwartzMap_toFun, h]
  field_simp
  rw [exp_log hy]

include bound hG hG' hpos hsmooth hsupp hplus in

lemma tendsto_sum_div_smooth : Tendsto (fun x ↦ (∑' n, f n * ψ (n / x)) / x)
    atTop (𝓝 (A * ∫ y in Ioi 0, ψ y)) := by
  obtain ⟨g, hg⟩ := exists_fourier_eq hsmooth hsupp hplus
  have h3 : ∀ᶠ x in atTop,
      S f A 1 (𝓕 g) x = ∑' n, f n * ψ (n / x) / x - A * ∫ y in Ioi 0, ψ y := by
    filter_upwards [eventually_gt_atTop 0, eventually_setIntegral_Ioi_inv_eq
      (eventually_eq_zero_of_tsupport_subset hplus)] with x hx hint
    simp only [S, S₁, S₂_one, ← hint, ofReal_one]
    congr 1
    · refine tsum_congr fun n ↦ ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [(eventually_eq_zero_of_tsupport_subset hplus).self_of_nhds]
      rw [hg _ (by positivity)]
      simp [term, hn, field]
    · rw [integral_Ici_eq_integral_Ioi, show x⁻¹ = rexp (-log x) by rw [Real.exp_neg, exp_log hx],
        ← integral_comp_exp_Ioi]
      exact congr(_ * $(setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
        rw [real_smul, ← hg _ (exp_pos u), Real.log_exp]))
  simpa [tendsto_sub_nhds_zero_iff, tsum_div_const] using
    (tendsto_S_one_fourier bound hG hG' hpos g).congr' h3

include bound hG hG' hpos in
/-- A version of smoothed Wiener-Ikehara for real-valued cutoffs. -/
lemma tendsto_sum_div_smooth_real {Ψ : ℝ → ℝ} (hsmooth : ContDiff ℝ ∞ Ψ)
    (hsupp : HasCompactSupport Ψ) (hplus : tsupport Ψ ⊆ Ioi 0) :
    Tendsto (fun x ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (𝓝 (A * ∫ y in Ioi 0, Ψ y)) := by
  have := (continuous_re.tendsto _).comp (tendsto_sum_div_smooth bound hG hG' hpos
      (ofRealCLM.contDiff.comp hsmooth) (hsupp.comp_left rfl)
      (by rwa [tsupport, support_comp_eq]; simp))
  simp at this; norm_cast at this

end Smooth

/-- A smooth Urysohn lemma for cutoffs supported away from the
origin, additionally controlling the integral of the cutoff from above and below by the lengths of
`Ioo a d` and `Icc b c` respectively. -/
private lemma exists_cutoff {a b c d : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    ∃ ψ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioi 0 ∧
      indicator (Icc b c) 1 ≤ ψ ∧ ψ ≤ indicator (Ioo a d) 1 ∧
      c - b ≤ ∫ y in Ioi 0, ψ y ∧ ∫ y in Ioi 0, ψ y ≤ d - a := by
  obtain ⟨ψ, h1, h2, h3, h4⟩ := PisanoDensityCompat.exists_contDiff_support_eq_eq_one_iff
    isOpen_Ioo isClosed_Icc (Icc_subset_Ioo hab hcd)
  have h5 := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (h3 ▸ Ioo_subset_Icc_self)
  have h6 := indicator_le' (fun x hx ↦ ((h4 x).mp hx).ge) fun x _ ↦ (h2 (mem_range_self x)).1
  have h7 : ψ ≤ indicator (Ioo a d) 1 := fun x ↦ le_indicator_apply
    (fun _ ↦ (h2 (mem_range_self x)).2) (by
      intro hx
      apply le_of_eq
      apply notMem_support.mp
      rwa [h3])
  have h8 : tsupport ψ ⊆ Ioi 0 := by grind [tsupport, closure_Ioo]
  have h9 : Integrable ψ := h1.continuous.integrable_of_hasCompactSupport h5
  have h10 : ∫ y in Ioi 0, ψ y = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      notMem_support.1 fun h ↦ hx (h8 (subset_tsupport _ h))
  have h11 {s} (hs : MeasurableSet s) (hs' : volume s ≠ ⊤) : Integrable (indicator s (1 : ℝ → ℝ))
    := (integrable_indicator_iff hs).2 (integrableOn_const hs' (by simp))
  refine ⟨ψ, h1, h5, h8, h6, h7, ?_, ?_⟩
  · rw [h10, ← volume_real_Icc_of_le hbc, ← integral_indicator_one measurableSet_Icc]
    exact integral_mono (h11 measurableSet_Icc (by simp)) h9 h6
  · rw [h10, ← volume_real_Ioo_of_le (by order), ← integral_indicator_one measurableSet_Ioo]
    exact integral_mono h9 (h11 measurableSet_Ioo (by simp)) h7

include hpos bound hG hG' in
private lemma A_nonneg : 0 ≤ A := by
  obtain ⟨ψ, h1, h2, h3, h4, -, h6, -⟩ :=
    exists_cutoff one_pos one_lt_two (by norm_num : (2 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) < 4)
  have hψ (y : ℝ) : 0 ≤ ψ y := (indicator_nonneg (fun _ _ ↦ zero_le_one) y).trans (h4 y)
  refine nonneg_of_mul_nonneg_left (ge_of_tendsto
    (tendsto_sum_div_smooth_real bound hG hG' hpos h1 h2 h3) ?_) (by linarith)
  filter_upwards [eventually_ge_atTop 0] with x hx
  exact div_nonneg (tsum_nonneg fun n ↦ mul_nonneg (hpos n) (hψ _)) hx

private lemma summable_mul {x : ℝ} {g : ℝ → ℝ} (hg : HasCompactSupport g) (hx : 0 < x) :
    Summable fun n ↦ f n * g (n / x) := by
  obtain ⟨M, hM⟩ := hg.bddAbove.mono subset_closure
  apply summable_of_hasFiniteSupport
  simp only [HasFiniteSupport, support_mul]
  apply Finite.inter_of_right
  rw [finite_iff_bddAbove]
  exact ⟨Nat.ceil (M * x), fun i hi ↦ by simpa using Nat.ceil_mono ((div_le_iff₀ hx).mp (hM hi))⟩

private lemma hasCompactSupport_indicator_Ico (u v : ℝ) :
    HasCompactSupport (indicator (Ico u v) (1 : ℝ → ℝ)) :=
  .of_support_subset_isCompact isCompact_Icc (support_indicator_subset.trans Ico_subset_Icc_self)

private lemma tsum_mul_indicator_Ico {N : ℕ} (hN : (0 : ℝ) < N) (u : ℝ) :
    ∑' n, f n * (indicator (Ico u 1) 1 (n / N)) = ∑ i ∈ .Ico ⌈u * N⌉₊ N, f i := by
  rw [tsum_eq_sum (s := .Ico ⌈u * N⌉₊ N)]
  · apply Finset.sum_congr rfl
    simp +contextual [Nat.ceil_le, le_div_iff₀, div_lt_iff₀, hN]
  · simp +contextual [Nat.ceil_le, le_div_iff₀, div_lt_iff₀, hN]

include bound hG hG' hpos in
private lemma eventually_lt_sum_range_div {c : ℝ} (hc : c < A) :
    ∀ᶠ N : ℕ in atTop, c < (∑ i ∈ .range N, f i) / N := by
  have hg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), c < _ := (by fun_prop : ContinuousWithinAt
      (fun ε ↦ A * (1 - 3 * ε)) (Ioi 0) 0) (Ioi_mem_nhds (by grind))
  obtain ⟨ε, _, hε, _⟩ := (hg.and (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1/3))).exists
  obtain ⟨ψ, h1, h2, h3, -, h5, _, -⟩ := exists_cutoff hε (by linarith : ε < 2 * ε)
    (by linarith) (by linarith : 1 - ε < 1)
  filter_upwards [(tendsto_sum_div_smooth_real bound hG hG' hpos h1 h2 h3).comp
    tendsto_natCast_atTop_atTop (Ioi_mem_nhds (by nlinarith [A_nonneg bound hG hG' hpos])
    (a := c)), eventually_gt_atTop 0] with N hN1 _
  have : (0 : ℝ) < N := by norm_cast
  refine hN1.trans_le ?_
  simp only [comp_apply]
  grw [(h5.trans (indicator_le_indicator_of_subset (by grind : Ioo ε 1 ⊆ Ico 0 1) (by simp))) _,
    tsum_mul_indicator_Ico this, zero_mul, Nat.ceil_zero, Nat.Ico_zero_eq_range]
  exacts [hpos _, summable_mul h2 this, summable_mul (hasCompactSupport_indicator_Ico 0 1) this]

include bound hG hG' hpos in
private lemma eventually_sum_range_div_lt {c : ℝ} (hc : A < c) :
    ∀ᶠ N : ℕ in atTop, (∑ i ∈ .range N, f i) / N < c := by
  have hg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), _ < c := (by fun_prop : ContinuousWithinAt
      (fun ε ↦ A + 2 * C * ε + ε) (Ioi 0) 0) (Iio_mem_nhds (by grind))
  obtain ⟨ε, _, hε, _⟩ := (hg.and (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4))).exists
  obtain ⟨ψ, h1, h2, h3, h4, -, -, _⟩ := exists_cutoff hε (by linarith : ε < 2 * ε)
    (by linarith) (by linarith : 1 < 1 + ε)
  have hcψ : A * ∫ y in Ioi 0, ψ y < c - 2 * C * ε - ε := by
    nlinarith [A_nonneg bound hG hG' hpos]
  filter_upwards [(tendsto_sum_div_smooth_real bound hG hG' hpos h1 h2 h3).comp
    tendsto_natCast_atTop_atTop (Iio_mem_nhds hcψ), eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat C).eventually (gt_mem_nhds hε)] with N hN1 _ hN3
  have hN : (0 : ℝ) < N := by norm_cast
  grw [← Finset.sum_range_add_sum_Ico _ (by rw [Nat.ceil_le]; nlinarith : ⌈2 * ε * N⌉₊ ≤ N),
    add_div, ← tsum_mul_indicator_Ico hN, ((indicator_le_indicator_of_subset Ico_subset_Icc_self
    (by simp)).trans h4) _, (by exact hN1 : (∑' n, f n * ψ (n / N)) / N < _),
    bound, Nat.ceil_lt_add_one, mul_add, add_div, mul_one, hN3]
  · field_simp; grind
  · exact C_nonneg bound hpos
  · positivity
  exacts [hpos _, summable_mul (hasCompactSupport_indicator_Ico _ _) hN, summable_mul h2 hN]

include bound hG hG' hpos in
/-- The *Wiener-Ikehara Tauberian Theorem*, summing over naturals `n < N`; see
`WienerIkehara.tendsto_sum_div` for the version summing over reals `n ≤ x`. -/
theorem tendsto_sum_range_div : Tendsto (fun N ↦ (∑ i ∈ .range N, f i) / N) atTop (𝓝 A) :=
  tendsto_order.mpr ⟨fun _ ↦ eventually_lt_sum_range_div bound hG hG' hpos,
    fun _ ↦ eventually_sum_range_div_lt bound hG hG' hpos⟩

include bound hG hG' hpos in
/-- The *Wiener-Ikehara Tauberian Theorem*, summing over naturals `n ≤ x` for real `x`; see
`WienerIkehara.tendsto_sum_range_div` for the version summing over naturals `n < N`. -/
theorem tendsto_sum_div : Tendsto (fun x ↦ (∑ n ∈ .Icc 0 ⌊x⌋₊, f n) / x) atTop (𝓝 A) := by
  have : Tendsto (fun x ↦ (∑ i ∈ .range (⌊x⌋₊ + 1), f i) / (⌊x⌋₊ + 1) * ((⌊x⌋₊ + 1) / x)) atTop
      (𝓝 A) := by
    rw [← mul_one A]
    apply Tendsto.mul
    · simpa [Function.comp_def] using (tendsto_sum_range_div bound hG hG' hpos).comp
        ((tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop)
    · convert (tendsto_nat_floor_div_atTop (R := ℝ)).add tendsto_inv_atTop_zero <;> grind
  apply this.congr'
  filter_upwards [eventually_gt_atTop 0] with x
  have : (⌊x⌋₊ : ℝ) + 1 ≠ 0 := by positivity
  rw [Nat.range_eq_Icc_zero_sub_one _ (by lia)]
  simp [field]

end WienerIkehara
end

/-
Copyright (c) 2025 Alastair Irving. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Irving, Terry Tao, Ruben Van de Velde
-/

section
open Nat hiding log
open Finset Real Asymptotics Filter
open ArithmeticFunction hiding log id
open scoped Nat.Prime
namespace Chebyshev
/-- Chebyshev's bound `∑ i < N, Λ i ≤ c N` with an explicit constant. -/
theorem sum_range_vonMangoldt_le (N : ℕ) : ∑ i ∈ range N, Λ i ≤ (log 4 + 4) * N := by
  rcases eq_or_ne N 0 with rfl | h
  · simp
  grw [range_eq_Icc_zero_sub_one _ h, (by simp : N - 1 = ⌊(N : ℝ) - 1⌋₊), ← psi_eq_sum_Icc,
    psi_le_const_mul_self <| sub_nonneg_of_le <| one_le_cast_iff_ne_zero.mpr h,
    (by linarith : (N : ℝ) - 1 ≤ N)]

/-- Prime powers contribute a sublinear error to the Chebyshev functions. -/
theorem isLittleO_psi_sub_theta_id : (ψ - θ) =o[atTop] id := by
  refine isBigO_psi_sub_theta_sqrt.trans_isLittleO ?_
  rw [isLittleO_iff_tendsto (by intro x hx; change x = 0 at hx; subst x; exact sqrt_zero)]
  apply ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_sqrt_atTop).congr
  grind

open Asymptotics Filter in
/-- Restricting to any predicate preserves the sublinear error from prime powers. -/
theorem isLittleO_sum_vonMangoldt_with_sum_prime_log_with (P : ℕ → Prop) [DecidablePred P] :
    (fun x : ℝ ↦ (∑ n ∈ Ioc 0 ⌊x⌋₊ with P n, Λ n) -
      ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ P p, log p) =o[atTop] id := by
  refine (IsBigO.of_bound' (.of_forall fun x ↦ ?_)).trans_isLittleO isLittleO_psi_sub_theta_id
  rw [Pi.sub_apply, norm_of_nonneg (sub_nonneg.mpr (theta_le_psi x)),
    psi_sub_theta_eq_sum_not_prime]
  simp_rw [sum_filter, ← sum_sub_distrib, ite_and]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ ↦ ?_)
  split_ifs <;> simp [*, vonMangoldt_apply_prime, abs_of_nonneg]

/-- Replacing the logarithm of each prime by `log x` gives a sublinear error. -/
theorem isLittleO_primeCounting_mul_log_sub_theta :
    (fun x ↦ π ⌊x⌋₊ * log x - θ x) =o[atTop] id := by
  refine (integral_theta_div_log_sq_isLittleO.mul_isBigO (isBigO_refl log atTop)).congr' ?_ ?_
  · filter_upwards [eventually_ge_atTop 2]
    grind [primeCounting_eq_theta_div_log_add_integral, Real.log_pos]
  · filter_upwards [eventually_gt_atTop 1] with x hx
    grind [log_pos hx]

/-- Restricting to any predicate preserves the sublinear error from replacing `log p`
by `log x`. -/
theorem isLittleO_card_prime_with_mul_log_sum_prime_log_with (P : ℕ → Prop) [DecidablePred P] :
    (fun x : ℝ ↦ (#{p ∈ Ioc 0 ⌊x⌋₊ | p.Prime ∧ P p} : ℝ) * log x -
      ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ P p, log p) =o[atTop] id := by
  refine (IsBigO.of_bound' ?_).trans_isLittleO isLittleO_primeCounting_mul_log_sub_theta
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hnonneg (n : ℕ) (hn : n ∈ Ioc 0 ⌊x⌋₊) : 0 ≤ log x - log n :=
    sub_nonneg.mpr (log_le_log (mod_cast (mem_Ioc.mp hn).1)
      ((Nat.le_floor_iff hx.le).mp (mem_Ioc.mp hn).2))
  rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib, Real.norm_of_nonneg <| sum_nonneg <| by grind]
  calc
    _ ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, _ :=
      sum_le_sum_of_subset_of_nonneg (by grind) (by grind)
    _ = π ⌊x⌋₊ * log x - θ x := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← primesLE_eq_filter_Ioc_zero,
        primesLE_card_eq_primeCounting, theta_eq_sum_primesLE]
    _ ≤ _ := le_norm_self _

end Chebyshev
end

section

open Nat hiding log
open ArithmeticFunction.vonMangoldt Filter LSeries Chebyshev Real Finset ZMod Asymptotics
open scoped Topology Nat

theorem ArithmeticFunction.vonMangoldt.tendsto_sum_residueClass_div_atTop {q : ℕ} [NeZero q]
    {a : ZMod q} (ha : IsUnit a) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Icc 0 ⌊x⌋₊, residueClass a n) / x) atTop (𝓝 (Nat.totient q)⁻¹) :=
  WienerIkehara.tendsto_sum_div (C := log 4 + 4) (G := LFunctionResidueClassAux a)
    (fun N ↦ (sum_le_sum fun i _ ↦ residueClass_le a i).trans (sum_range_vonMangoldt_le N))
    (continuousOn_LFunctionResidueClassAux a)
    (fun s hs ↦ by rw [eqOn_LFunctionResidueClassAux ha hs]; push_cast; ring)
    (residueClass_nonneg a)

theorem ArithmeticFunction.vonMangoldt.tendsto_sum_modEq_div_atTop {q a : ℕ} [NeZero q]
    (ha : a.Coprime q) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Icc 0 ⌊x⌋₊ with n ≡ a [MOD q], Λ n) / x) atTop (𝓝 (Nat.totient q)⁻¹) := by
  apply (tendsto_sum_residueClass_div_atTop ((isUnit_iff_coprime a q).mpr ha)).congr
  simp [residueClass, Set.indicator_apply, sum_filter, natCast_eq_natCast_iff]

namespace Chebyshev

theorem tendsto_sum_log_prime_modEq_div_atTop {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    Tendsto (fun x : ℝ ↦ (∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ p ≡ a [MOD q], log p) / x) atTop
      (𝓝 (Nat.totient q)⁻¹) := by
  have hψ : Tendsto (fun x : ℝ ↦ (∑ n ∈ Ioc 0 ⌊x⌋₊ with n ≡ a [MOD q], Λ n) / x) atTop
      (𝓝 (Nat.totient q)⁻¹) :=
    (tendsto_sum_modEq_div_atTop ha).congr fun x ↦ by
      rw [sum_filter, sum_filter, ← add_sum_Ioc_eq_sum_Icc] <;> simp
  simpa using (hψ.sub (isLittleO_sum_vonMangoldt_with_sum_prime_log_with
    (· ≡ a [MOD q])).tendsto_div_nhds_zero).congr <| fun x => by simp only [id_eq]; ring

end Chebyshev

namespace Nat

theorem tendsto_card_prime_modEq_mul_log_div_atTop {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    Tendsto (fun x : ℝ ↦ #{p ∈ Ioc 0 ⌊x⌋₊ | p.Prime ∧ p ≡ a [MOD q]} * Real.log x / x) atTop
      (𝓝 (Nat.totient q)⁻¹) := by
  simpa using ((tendsto_sum_log_prime_modEq_div_atTop ha).add
    (isLittleO_card_prime_with_mul_log_sum_prime_log_with
      (· ≡ a [MOD q])).tendsto_div_nhds_zero).congr fun x ↦ by simp only [id_eq]; ring

end Nat
end

/-!
The finite subtractions follow @tczyzycki's Left to Solve note (2026-11-28),
using Moree, *Counting Divisors of Lucas Numbers* (1998), Lemma 5, (16), the
proof of Theorem 3, and Table 1. This section separates the elementary
counting from the natural-density inputs to Moree's argument.
-/

namespace PisanoMoree
open Filter Topology

noncomputable def primesWhere (Q : ℕ → Prop) (x : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range x).filter fun p => p.Prime ∧ Q p

noncomputable def primeShare (Q : ℕ → Prop) (x : ℕ) : ℝ :=
  (primesWhere Q x).card / ((primesWhere (fun _ => True) x).card : ℝ)

def HasPrimeShare (Q : ℕ → Prop) (d : ℝ) : Prop :=
  Tendsto (primeShare Q) atTop (𝓝 d)

theorem mem_primesWhere {Q : ℕ → Prop} {x p : ℕ} :
    p ∈ primesWhere Q x ↔ p < x ∧ p.Prime ∧ Q p := by
  classical
  simp [primesWhere]

theorem primeShare_congr {Q R : ℕ → Prop} (h : ∀ p, p.Prime → (Q p ↔ R p)) :
    primeShare Q = primeShare R := by
  funext x
  have hs : primesWhere Q x = primesWhere R x := by
    ext p
    simp only [mem_primesWhere]
    constructor <;> rintro ⟨hpx, hp, hq⟩
    · exact ⟨hpx, hp, (h p hp).mp hq⟩
    · exact ⟨hpx, hp, (h p hp).mpr hq⟩
  simp [primeShare, hs]

theorem hasPrimeShare_congr {Q R : ℕ → Prop} {d : ℝ}
    (h : ∀ p, p.Prime → (Q p ↔ R p)) : HasPrimeShare Q d ↔ HasPrimeShare R d := by
  unfold HasPrimeShare
  rw [primeShare_congr h]

theorem primeShare_or {Q R : ℕ → Prop} (h : ∀ p, p.Prime → Q p → ¬ R p) (x : ℕ) :
    primeShare (fun p => Q p ∨ R p) x = primeShare Q x + primeShare R x := by
  classical
  have hs : primesWhere (fun p => Q p ∨ R p) x = primesWhere Q x ∪ primesWhere R x := by
    ext p
    simp only [mem_primesWhere, Finset.mem_union]
    tauto
  have hd : Disjoint (primesWhere Q x) (primesWhere R x) := by
    refine Finset.disjoint_left.mpr fun p hq hr => ?_
    obtain ⟨_, hp, hq⟩ := mem_primesWhere.mp hq
    exact h p hp hq (mem_primesWhere.mp hr).2.2
  simp [primeShare, hs, Finset.card_union_of_disjoint hd, add_div]

def residues (r s p : ℕ) : Prop := p % 40 = r ∨ p % 40 = s
abbrev pairA := residues 1 9
abbrev pairB := residues 21 29
def split (p : ℕ) : Prop := p % 5 = 1 ∨ p % 5 = 4

noncomputable def rank (p : ℕ) : ℕ := sInf {k : ℕ | 0 < k ∧ p ∣ Nat.fib k}
def rankOdd (p : ℕ) : Prop := Odd (rank p)
def rankTwo (p : ℕ) : Prop := rank p % 4 = 2

def row (Q : ℕ → Prop) (p : ℕ) : Prop := split p ∧ Q p
def firstCell (Q : ℕ → Prop) (p : ℕ) : Prop := row Q p ∧ p % 4 = 3
def secondCell (Q : ℕ → Prop) (p : ℕ) : Prop := row Q p ∧ p % 8 = 5

theorem row_partition (Q : ℕ → Prop) {p : ℕ} (hp : p.Prime) :
    row Q p ↔ (firstCell Q p ∨ secondCell Q p) ∨ (pairA p ∧ Q p) := by
  have hodd := hp.eq_two_or_odd
  unfold row firstCell secondCell pairA residues split
  constructor
  · rintro ⟨hs, hq⟩
    by_cases h₁ : p % 4 = 3
    · exact Or.inl (Or.inl ⟨⟨hs, hq⟩, h₁⟩)
    by_cases h₂ : p % 8 = 5
    · exact Or.inl (Or.inr ⟨⟨hs, hq⟩, h₂⟩)
    refine Or.inr ⟨?_, hq⟩
    have h₃ : p % 8 = 1 := by omega
    omega
  · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨hA, hq⟩)
    · exact h
    · exact h
    · exact ⟨by omega, hq⟩

theorem secondCell_iff_pairB (Q : ℕ → Prop) (p : ℕ) :
    secondCell Q p ↔ pairB p ∧ Q p := by
  unfold secondCell row split pairB residues
  constructor
  · rintro ⟨⟨hs, hq⟩, hmod⟩
    exact ⟨by omega, hq⟩
  · rintro ⟨hm, hq⟩
    exact ⟨⟨by omega, hq⟩, by omega⟩

/-- Finite subtraction of the first two columns of a split-prime row. -/
theorem hasPrimeShare_pairA_of_row (Q : ℕ → Prop) {d d₁ d₂ : ℝ}
    (h : HasPrimeShare (row Q) d) (h₁ : HasPrimeShare (firstCell Q) d₁)
    (h₂ : HasPrimeShare (secondCell Q) d₂) :
    HasPrimeShare (fun p => pairA p ∧ Q p) (d - d₁ - d₂) := by
  have hs (x : ℕ) : primeShare (row Q) x =
      primeShare (firstCell Q) x + primeShare (secondCell Q) x +
        primeShare (fun p => pairA p ∧ Q p) x := by
    rw [primeShare_congr fun p hp => row_partition Q hp]
    rw [primeShare_or, primeShare_or]
    · intro p hp hf h₂
      exact (by have hh := hf.2; have hh₂ := h₂.2; omega)
    · intro p hp hf hA
      have hh := hA.1
      unfold pairA residues at hh
      rcases hf with h₁ | h₂
      · have hm := h₁.2
        omega
      · have hm := h₂.2
        omega
  exact ((h.sub h₁).sub h₂).congr (fun x => by linarith [hs x])

theorem relative_of_primeShare {Q : ℕ → Prop} [DecidablePred Q] {r s : ℕ} {a b : ℝ}
    (hn : HasPrimeShare (fun p => residues r s p ∧ Q p) a)
    (hd : HasPrimeShare (residues r s) b) (hb : b ≠ 0) :
    Tendsto (fun x : ℕ => ((((R015718Anchor.primesMod40 r s x).filter Q).card : ℝ) /
      ((R015718Anchor.primesMod40 r s x).card : ℝ))) atTop (𝓝 (a / b)) := by
  classical
  refine (hn.div hd hb).congr' ?_
  filter_upwards [eventually_ge_atTop 3] with x hx
  have ht : 0 < (primesWhere (fun _ => True) x).card :=
    Finset.card_pos.mpr ⟨2, mem_primesWhere.mpr ⟨by omega, Nat.prime_two, trivial⟩⟩
  have htn : ((primesWhere (fun _ => True) x).card : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have hden : primesWhere (residues r s) x = R015718Anchor.primesMod40 r s x := by
    ext p
    simp [mem_primesWhere, residues, R015718Anchor.primesMod40]
  have hnum : primesWhere (fun p => residues r s p ∧ Q p) x =
      (R015718Anchor.primesMod40 r s x).filter Q := by
    ext p
    rw [Finset.mem_filter, ← hden, mem_primesWhere, mem_primesWhere]
    tauto
  change primeShare (fun p => residues r s p ∧ Q p) x / primeShare (residues r s) x = _
  unfold primeShare
  rw [hnum, hden]
  exact div_div_div_cancel_right₀ htn _ _

/-- Moree's split-prime row totals and initial cells, together with the two
progression-pair denominator limits, imply the immutable anchor conjunction. -/
theorem anchors_of_moree_rows
    (ha : HasPrimeShare pairA (1 / 8))
    (hb : HasPrimeShare pairB (1 / 8))
    (hOdd : HasPrimeShare (row rankOdd) (1 / 12))
    (hOdd₁ : HasPrimeShare (firstCell rankOdd) 0)
    (hOdd₂ : HasPrimeShare (secondCell rankOdd) (1 / 16))
    (hTwo : HasPrimeShare (row rankTwo) (1 / 3))
    (hTwo₁ : HasPrimeShare (firstCell rankTwo) (1 / 4))
    (hTwo₂ : HasPrimeShare (secondCell rankTwo) (1 / 16)) :
    R015718Anchor.density_1_9_1 ∧ R015718Anchor.density_1_9_2 ∧
      R015718Anchor.density_1_9_4 ∧ R015718Anchor.density_21_29_1 ∧
      R015718Anchor.density_21_29_4 := by
  classical
  apply OMA.R_oeis_a001176_R1.main
  · have h := hasPrimeShare_pairA_of_row rankTwo hTwo hTwo₁ hTwo₂
    unfold OMA.R_oeis_a001176_R1.H1
    convert relative_of_primeShare h ha (by norm_num) using 1 <;> try norm_num
    funext x
    unfold R015718Anchor.primesMod40
    congr 3
    ext p
    simp only [Finset.mem_filter, rankTwo, rank]

  · have h := hasPrimeShare_pairA_of_row rankOdd hOdd hOdd₁ hOdd₂
    unfold OMA.R_oeis_a001176_R1.H2
    convert relative_of_primeShare h ha (by norm_num) using 1 <;> try norm_num
    funext x
    unfold R015718Anchor.primesMod40
    congr 3
    ext p
    simp only [Finset.mem_filter, rankOdd, rank]

  · have h := (hasPrimeShare_congr (fun p _ => secondCell_iff_pairB rankOdd p)).mp hOdd₂
    unfold OMA.R_oeis_a001176_R1.H3
    convert relative_of_primeShare h hb (by norm_num) using 1 <;> try norm_num
    funext x
    unfold R015718Anchor.primesMod40
    congr 3
    ext p
    simp only [Finset.mem_filter, rankOdd, rank]

end PisanoMoree

namespace PisanoMoree
open Filter Topology

/-- Changing from the inclusive real cutoff to the strict natural cutoff. -/
private theorem strict_count_eq_inclusive (Q : ℕ → Prop) (x : ℕ) :
    primesWhere Q x = by
      classical
      exact (Finset.Ioc 0 (x - 1)).filter fun p => p.Prime ∧ Q p := by
  classical
  ext p
  simp only [mem_primesWhere, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨hpx, hp, hq⟩
    exact ⟨⟨hp.pos, by omega⟩, hp, hq⟩
  · rintro ⟨⟨_, hpx⟩, hp, hq⟩
    have hp₂ := hp.two_le
    exact ⟨by omega, hp, hq⟩

theorem hasPrimeShare_modEq {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    HasPrimeShare (fun p => p ≡ a [MOD q]) ((Nat.totient q : ℝ)⁻¹) := by
  classical
  let n : ℕ → ℝ := fun x => ((x - 1 : ℕ) : ℝ)
  have hn_nat : Tendsto (fun x : ℕ => x - 1) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop (b + 1)] with x hx
    omega
  have hn : Tendsto n atTop atTop := tendsto_natCast_atTop_atTop.comp hn_nat
  have hnum := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop ha).comp hn
  have hden := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop
    (q := 1) (a := 0) (by decide)).comp hn
  have hnum' : Tendsto (fun x =>
      (primesWhere (fun p => p ≡ a [MOD q]) x).card * (Real.log (n x) / n x))
      atTop (𝓝 ((Nat.totient q : ℝ)⁻¹)) := by
    refine hnum.congr fun x => ?_
    simp only [Function.comp_apply, n, Nat.floor_natCast, strict_count_eq_inclusive, mul_div_assoc]
    congr 3
    ext p
    simp
  have hden' : Tendsto (fun x =>
      (primesWhere (fun _ => True) x).card * (Real.log (n x) / n x)) atTop (𝓝 (1 : ℝ)) := by
    refine (show Tendsto _ atTop (𝓝 (1 : ℝ)) by simpa using hden).congr fun x => ?_
    simp only [Function.comp_apply, n, Nat.floor_natCast, strict_count_eq_inclusive, mul_div_assoc]
    congr 3
    ext p
    simp [Nat.ModEq, Nat.mod_one]
  refine (div_one ((Nat.totient q : ℝ)⁻¹) ▸
    hnum'.div hden' one_ne_zero).congr' ?_
  filter_upwards [eventually_ge_atTop 3] with x hx
  have hn1 : (1 : ℝ) < n x := by
    dsimp [n]
    exact_mod_cast (show 1 < x - 1 by omega)
  exact mul_div_mul_right _ _ (div_ne_zero (Real.log_pos hn1).ne' (by linarith))

/-- A pair of distinct reduced residues modulo 40 has natural prime share 1/8. -/
theorem hasPrimeShare_residues {r s : ℕ} (hr : r < 40) (hs : s < 40)
    (hr' : r.Coprime 40) (hs' : s.Coprime 40) (hrs : r ≠ s) :
    HasPrimeShare (residues r s) (1 / 8) := by
  have h (a : ℕ) (ha : a < 40) (hc : a.Coprime 40) :
      HasPrimeShare (fun p => p % 40 = a) (1 / 16) := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt ha, show Nat.totient 40 = 16 by decide, one_div]
      using hasPrimeShare_modEq (q := 40) hc
  have hDis : ∀ p : ℕ, p.Prime → p % 40 = r → ¬ p % 40 = s := by
    intro p _ hp₁ hp₂
    exact hrs (hp₁.symm.trans hp₂)
  have hsum := (h r hr hr').add (h s hs hs')
  rw [show ((1 : ℝ) / 16 + 1 / 16) = 1 / 8 by norm_num] at hsum
  exact hsum.congr fun x => (primeShare_or hDis x).symm

/-- The remaining inputs to the anchor conjunction are the natural
prime-counting limits from Moree's two split-prime rows and their initial cells. -/
theorem anchors_of_moree
    (hOdd : HasPrimeShare (row rankOdd) (1 / 12))
    (hOdd₁ : HasPrimeShare (firstCell rankOdd) 0)
    (hOdd₂ : HasPrimeShare (secondCell rankOdd) (1 / 16))
    (hTwo : HasPrimeShare (row rankTwo) (1 / 3))
    (hTwo₁ : HasPrimeShare (firstCell rankTwo) (1 / 4))
    (hTwo₂ : HasPrimeShare (secondCell rankTwo) (1 / 16)) :
    R015718Anchor.density_1_9_1 ∧ R015718Anchor.density_1_9_2 ∧
      R015718Anchor.density_1_9_4 ∧ R015718Anchor.density_21_29_1 ∧
      R015718Anchor.density_21_29_4 :=
  anchors_of_moree_rows
    (hasPrimeShare_residues (by decide) (by decide) (by decide) (by decide) (by decide))
    (hasPrimeShare_residues (by decide) (by decide) (by decide) (by decide) (by decide))
    hOdd hOdd₁ hOdd₂ hTwo hTwo₁ hTwo₂

end PisanoMoree

namespace PisanoMoree
open Filter Topology

theorem hasPrimeShare_firstCell_odd : HasPrimeShare (firstCell rankOdd) 0 := by
  refine (hasPrimeShare_congr (R := fun _ => False) fun p hp => ?_).mpr ?_
  · refine iff_false_intro fun h => ?_
    have h₂ := OMA.R_oeis_a001176_R1.rank_mod_four_of_split_mod_four_three hp h.1.1 h.2
    have ho : rank p % 2 = 1 := Nat.odd_iff.mp h.1.2
    change rank p % 4 = 2 at h₂
    omega
  · have h (x : ℕ) : primeShare (fun _ => False) x = 0 := by
      classical
      simp [primeShare, primesWhere]
    exact tendsto_const_nhds.congr fun x => (h x).symm

theorem hasPrimeShare_firstCell_two : HasPrimeShare (firstCell rankTwo) (1 / 4) := by
  let Q (p : ℕ) := p % 20 = 11
  let R (p : ℕ) := p % 20 = 19
  have h₁ : HasPrimeShare Q (1 / 8) := by
    simpa [Q, Nat.ModEq, show Nat.totient 20 = 8 by decide, one_div]
      using hasPrimeShare_modEq (q := 20) (a := 11) (by decide)
  have h₂ : HasPrimeShare R (1 / 8) := by
    simpa [R, Nat.ModEq, show Nat.totient 20 = 8 by decide, one_div]
      using hasPrimeShare_modEq (q := 20) (a := 19) (by decide)
  have hDis : ∀ p : ℕ, p.Prime → Q p → ¬ R p := by
    dsimp [Q, R]
    omega
  refine (hasPrimeShare_congr (R := fun p => Q p ∨ R p) fun p hp => ?_).mpr ?_
  · constructor
    · rintro ⟨⟨hs, _⟩, hp4⟩
      unfold split at hs
      dsimp [Q, R]
      omega
    · intro h
      change p % 20 = 11 ∨ p % 20 = 19 at h
      have hs : p % 5 = 1 ∨ p % 5 = 4 := by omega
      have hp4 : p % 4 = 3 := by omega
      exact ⟨⟨hs, OMA.R_oeis_a001176_R1.rank_mod_four_of_split_mod_four_three hp hs hp4⟩, hp4⟩
  · have hsum := h₁.add h₂
    rw [show ((1 : ℝ) / 8 + 1 / 8) = 1 / 4 by norm_num] at hsum
    exact hsum.congr fun x => (primeShare_or hDis x).symm

theorem hasPrimeShare_secondCell_two_of_odd
    (hOdd : HasPrimeShare (secondCell rankOdd) (1 / 16)) :
    HasPrimeShare (secondCell rankTwo) (1 / 16) := by
  have hB : HasPrimeShare pairB (1 / 8) :=
    hasPrimeShare_residues (by decide) (by decide) (by decide) (by decide) (by decide)
  have hpB (p : ℕ) (hp : p.Prime) :
      pairB p ↔ secondCell rankOdd p ∨ secondCell rankTwo p := by
    rw [secondCell_iff_pairB, secondCell_iff_pairB]
    constructor
    · intro hb
      have h4 := OMA.R_oeis_a001176_R1.not_four_dvd_rho_mod40 hp hb
      change rank p % 4 ≠ 0 at h4
      by_cases ho : Odd (rank p)
      · exact Or.inl ⟨hb, ho⟩
      · rw [Nat.not_odd_iff] at ho
        exact Or.inr ⟨hb, by unfold rankTwo; omega⟩
    · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
  have hDis : ∀ p : ℕ, p.Prime → secondCell rankOdd p → ¬ secondCell rankTwo p := by
    intro p hp ho h₂
    have hom := Nat.odd_iff.mp ho.1.2
    have htwo := h₂.1.2
    unfold rankTwo at htwo
    omega
  have hEq (x : ℕ) := congrFun (primeShare_congr hpB) x
  have h := hB.sub hOdd
  rw [show ((1 : ℝ) / 8 - 1 / 16) = 1 / 16 by norm_num] at h
  refine h.congr fun x => ?_
  have heq := hEq x
  rw [primeShare_or hDis] at heq
  linarith

/-- It suffices to count Moree's two split-prime rows and the odd-rank
second column. All local algebra, denominator limits and finite subtractions
are discharged by this derivation. -/
theorem anchors_of_three_counts
    (hOdd : HasPrimeShare (row rankOdd) (1 / 12))
    (hTwo : HasPrimeShare (row rankTwo) (1 / 3))
    (hOdd₂ : HasPrimeShare (secondCell rankOdd) (1 / 16)) :
    R015718Anchor.density_1_9_1 ∧ R015718Anchor.density_1_9_2 ∧
      R015718Anchor.density_1_9_4 ∧ R015718Anchor.density_21_29_1 ∧
      R015718Anchor.density_21_29_4 :=
  anchors_of_moree hOdd hasPrimeShare_firstCell_odd hOdd₂ hTwo
    hasPrimeShare_firstCell_two (hasPrimeShare_secondCell_two_of_odd hOdd₂)

end PisanoMoree

/-!
For the two split-prime rows of Moree's Table 1, prove the passage
from fixed natural densities to row densities using the fixed-progression
tail argument in R015718, §3. The cell limits remain hypotheses.
-/
namespace PisanoMoree
open Filter Topology

def columnIndex (p : ℕ) : ℕ := padicValNat 2 (p - 1)
def column (Q : ℕ → Prop) (j p : ℕ) : Prop :=
  row Q p ∧ columnIndex p = j
def before (Q : ℕ → Prop) (N p : ℕ) : Prop :=
  row Q p ∧ 2 ≤ columnIndex p ∧ columnIndex p < N + 2
def afterFirst (Q : ℕ → Prop) (p : ℕ) : Prop := row Q p ∧ 2 ≤ columnIndex p

private theorem le_columnIndex_iff {p : ℕ} (hp : p.Prime) (j : ℕ) :
    j ≤ columnIndex p ↔ p ≡ 1 [MOD 2 ^ j] := by
  have ht : 1 ≤ p := hp.one_lt.le
  have hne : p - 1 ≠ 0 := by have := hp.two_le; omega
  change j ≤ padicValNat 2 (p - 1) ↔ _
  rw [← padicValNat_dvd_iff_le_of_ne_one (by decide : (2 : ℕ) ≠ 1) hne]
  exact (Nat.modEq_iff_dvd' ht).symm.trans ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩

private theorem one_le_columnIndex {p : ℕ} (hp : p.Prime) (hs : split p) :
    1 ≤ columnIndex p := by
  apply (le_columnIndex_iff hp 1).mpr
  have h := hp.eq_two_or_odd
  unfold split at hs
  change p % 2 = 1
  omega

theorem firstCell_iff_column_one (Q : ℕ → Prop) {p : ℕ} (hp : p.Prime) :
    firstCell Q p ↔ column Q 1 p := by
  unfold firstCell column
  constructor
  · rintro ⟨⟨hs, hq⟩, hm⟩
    have h₁ := one_le_columnIndex hp hs
    have h₂ : ¬ 2 ≤ columnIndex p := by
      rw [le_columnIndex_iff hp 2]
      change p % 4 ≠ 1
      omega
    exact ⟨⟨hs, hq⟩, by omega⟩
  · rintro ⟨hr, hj⟩
    have h₁ : p % 2 = 1 := (le_columnIndex_iff hp 1).mp (by omega)
    have h₂ : p % 4 ≠ 1 := by
      exact fun h => (show ¬ 2 ≤ columnIndex p by omega) ((le_columnIndex_iff hp 2).mpr h)
    exact ⟨hr, by omega⟩

theorem secondCell_iff_column_two (Q : ℕ → Prop) {p : ℕ} (hp : p.Prime) :
    secondCell Q p ↔ column Q 2 p := by
  unfold secondCell column
  constructor
  · rintro ⟨hr, hm⟩
    have h₂ : 2 ≤ columnIndex p := (le_columnIndex_iff hp 2).mpr (show p % 4 = 1 by omega)
    have h₃ : ¬ 3 ≤ columnIndex p := by
      rw [le_columnIndex_iff hp 3]
      change p % 8 ≠ 1
      omega
    exact ⟨hr, by omega⟩
  · rintro ⟨hr, hj⟩
    have h₂ : p % 4 = 1 := (le_columnIndex_iff hp 2).mp (by omega)
    have h₃ : p % 8 ≠ 1 := by
      exact fun h => (show ¬ 3 ≤ columnIndex p by omega) ((le_columnIndex_iff hp 3).mpr h)
    exact ⟨hr, by omega⟩

private theorem primeShare_mono {Q R : ℕ → Prop}
    (h : ∀ p, p.Prime → Q p → R p) (x : ℕ) : primeShare Q x ≤ primeShare R x := by
  have hs : primesWhere Q x ⊆ primesWhere R x := by
    intro p hx
    obtain ⟨hpx, hp, hq⟩ := mem_primesWhere.mp hx
    exact mem_primesWhere.mpr ⟨hpx, hp, h p hp hq⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hs) (by positivity)

private theorem primeShare_union_le (Q R : ℕ → Prop) (x : ℕ) :
    primeShare (fun p => Q p ∨ R p) x ≤ primeShare Q x + primeShare R x := by
  classical
  have hu : primesWhere (fun p => Q p ∨ R p) x = primesWhere Q x ∪ primesWhere R x := by
    ext p
    simp only [mem_primesWhere, Finset.mem_union]
    tauto
  unfold primeShare
  rw [hu, ← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_union_le _ _) (by positivity)

private theorem density_before (Q : ℕ → Prop) (N : ℕ)
    (hc : ∀ j, 2 ≤ j → HasPrimeShare (column Q j) ((1 / 4 : ℝ) ^ j)) :
    HasPrimeShare (before Q N) ((1 - (1 / 4 : ℝ) ^ N) / 12) := by
  induction N with
  | zero =>
    have h (x : ℕ) : primeShare (before Q 0) x = 0 := by
      have hfalse (p : ℕ) (_ : p.Prime) : before Q 0 p ↔ False := by
        refine iff_false_intro fun hp => ?_
        have hlo := hp.2.1
        have hhi := hp.2.2
        omega
      rw [primeShare_congr hfalse]
      classical
      simp [primeShare, primesWhere]
    rw [show (1 - (1 / 4 : ℝ) ^ (0 : ℕ)) / 12 = 0 by norm_num]
    exact (tendsto_const_nhds (x := (0 : ℝ))).congr fun x => (h x).symm
  | succ N ih =>
    have hDis : ∀ p : ℕ, p.Prime → before Q N p → ¬ column Q (N + 2) p := by
      unfold before column
      omega
    have hPart : ∀ p : ℕ, p.Prime →
        (before Q (N + 1) p ↔ before Q N p ∨ column Q (N + 2) p) := by
      intro p hp
      constructor
      · rintro ⟨hrow, hmin, hmax⟩
        by_cases hlt : columnIndex p < N + 2
        · exact Or.inl ⟨hrow, hmin, hlt⟩
        · exact Or.inr ⟨hrow, by omega⟩
      · rintro (⟨hrow, hmin, hmax⟩ | ⟨hrow, hcol⟩)
        · exact ⟨hrow, hmin, by omega⟩
        · exact ⟨hrow, by omega, by omega⟩
    have h := ih.add (hc (N + 2) (by omega))
    have hval : (1 - (1 / 4 : ℝ) ^ N) / 12 + (1 / 4) ^ (N + 2) =
        (1 - (1 / 4 : ℝ) ^ (N + 1)) / 12 := by rw [pow_add, pow_succ]; ring
    rw [hval] at h
    refine (hasPrimeShare_congr hPart).mpr (h.congr fun x => ?_)
    exact (primeShare_or hDis x).symm

theorem hasPrimeShare_afterFirst (Q : ℕ → Prop)
    (hc : ∀ j, 2 ≤ j → HasPrimeShare (column Q j) ((1 / 4 : ℝ) ^ j)) :
    HasPrimeShare (afterFirst Q) (1 / 12) := by
  let low (N : ℕ) : ℝ := (1 - (1 / 4 : ℝ) ^ N) / 12
  let tail (N : ℕ) (p : ℕ) : Prop := p ≡ 1 [MOD 2 ^ (N + 2)]
  let err (N : ℕ) : ℝ := ((Nat.totient (2 ^ (N + 2)) : ℕ) : ℝ)⁻¹
  have hlow : Tendsto low atTop (𝓝 (1 / 12)) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)
    simpa [low] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).div_const 12
  have herr : Tendsto err atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    have ht : Tendsto (fun N => (1 / 2 : ℝ) ^ N * (1 / 2)) atTop (𝓝 0) := by
      simpa only [zero_mul] using hpow.mul_const (1 / 2)
    refine ht.congr fun N => ?_
    change _ = ((Nat.totient (2 ^ (N + 2)) : ℕ) : ℝ)⁻¹
    rw [show N + 2 = N + 1 + 1 by omega, Nat.totient_prime_pow_succ Nat.prime_two]
    simp [pow_succ, one_div, mul_comm, inv_pow]
  have htail (N : ℕ) : HasPrimeShare (tail N) (err N) :=
    hasPrimeShare_modEq (Nat.coprime_one_left _)
  have hsub (N p : ℕ) (_ : p.Prime) (h : before Q N p) : afterFirst Q p :=
    ⟨h.1, h.2.1⟩
  have hsup (N p : ℕ) (hp : p.Prime) (h : afterFirst Q p) :
      before Q N p ∨ tail N p := by
    by_cases hh : columnIndex p < N + 2
    · exact Or.inl ⟨h.1, h.2, hh⟩
    · exact Or.inr ((le_columnIndex_iff hp (N + 2)).mp (by omega))
  apply tendsto_order.mpr
  constructor
  · intro c hc'
    obtain ⟨N, hN⟩ := (hlow.eventually_const_lt hc').exists
    filter_upwards [(density_before Q N hc).eventually_const_lt hN] with x hx
    exact hx.trans_le (primeShare_mono (hsub N) x)
  · intro c hc'
    have hsum : Tendsto (fun N => low N + err N) atTop (𝓝 (1 / 12)) := by
      simpa using hlow.add herr
    obtain ⟨N, hN⟩ := (hsum.eventually_lt_const hc').exists
    have hl := (density_before Q N hc).add (htail N)
    filter_upwards [hl.eventually_lt_const hN] with x hx
    exact ((primeShare_mono (hsup N) x).trans (primeShare_union_le _ _ x)).trans_lt hx

theorem hasPrimeShare_row_of_fixed_columns (Q : ℕ → Prop) {d : ℝ}
    (hfirst : HasPrimeShare (firstCell Q) d)
    (hc : ∀ j, 2 ≤ j → HasPrimeShare (column Q j) ((1 / 4 : ℝ) ^ j)) :
    HasPrimeShare (row Q) (d + 1 / 12) := by
  have hPart (p : ℕ) (hp : p.Prime) : row Q p ↔ firstCell Q p ∨ afterFirst Q p := by
    rw [firstCell_iff_column_one Q hp]
    constructor
    · intro hr
      have h₁ := one_le_columnIndex hp hr.1
      by_cases h : columnIndex p = 1
      · exact Or.inl ⟨hr, h⟩
      · exact Or.inr ⟨hr, by omega⟩
    · rintro (h | h) <;> exact h.1
  have hDis (p : ℕ) (hp : p.Prime) : firstCell Q p → ¬ afterFirst Q p := by
    rw [firstCell_iff_column_one Q hp]
    unfold column afterFirst
    omega
  exact (hasPrimeShare_congr hPart).mpr
    ((hfirst.add (hasPrimeShare_afterFirst Q hc)).congr fun x => (primeShare_or hDis x).symm)

theorem anchors_of_fixed_columns
    (ho : ∀ j, 2 ≤ j → HasPrimeShare (column rankOdd j) ((1 / 4 : ℝ) ^ j))
    (ht : ∀ j, 2 ≤ j → HasPrimeShare (column rankTwo j) ((1 / 4 : ℝ) ^ j)) :
    R015718Anchor.density_1_9_1 ∧ R015718Anchor.density_1_9_2 ∧
      R015718Anchor.density_1_9_4 ∧ R015718Anchor.density_21_29_1 ∧
      R015718Anchor.density_21_29_4 := by
  apply anchors_of_three_counts
  · simpa using hasPrimeShare_row_of_fixed_columns rankOdd hasPrimeShare_firstCell_odd ho
  · have h := hasPrimeShare_row_of_fixed_columns rankTwo hasPrimeShare_firstCell_two ht
    norm_num at h ⊢
    exact h
  · have h := ho 2 (by decide)
    rw [show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num] at h
    exact (hasPrimeShare_congr (fun p hp => secondCell_iff_column_two rankOdd hp)).mpr h

end PisanoMoree

namespace PisanoMoree

end PisanoMoree

/-!
## Fixed columns in Moree's split-prime table

The finite-field tests and the set differences below formalize the elementary
parts of Moree, *Counting Divisors of Lucas Numbers* (1998), Lemmas 4–5.
-/
namespace PisanoMoree

open Filter Topology

/-- The reduction of Moree's `θ = -(3 + √5) / 2` at a choice of square root of 5. -/
def reducedTheta {p : ℕ} [Fact p.Prime] (s : ZMod p) : ZMod p := -(3 + s) / (2 : ZMod p)

theorem exists_sqrt_five {p : ℕ} [Fact p.Prime] (hsplit : split p) :
    ∃ s : ZMod p, s ^ 2 = 5 := by
  have hp := Fact.out (p := p.Prime)
  have hp2 : p ≠ 2 := by unfold split at hsplit; omega
  obtain ⟨s, a, b, hs, hab, hbinet⟩ :=
    OMA.R_oeis_a001176_R1.split_prime_binet hp hp2 hsplit
  have h1 : s = a - b := by simpa using hbinet 1
  have h2 : s = (a - b) * (a + b) := by
    rw [mul_comm (a - b), ← sq_sub_sq]
    simpa using hbinet 2
  have hsum : a + b = 1 := by
    apply mul_left_cancel₀ hs
    simpa only [← h1, mul_one] using h2.symm
  refine ⟨s, ?_⟩
  calc
    s ^ 2 = (a + b) ^ 2 - 4 * (a * b) := by rw [h1]; ring
    _ = 5 := by rw [hsum, hab]; ring

theorem reducedTheta_mul_conj {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {s : ZMod p} (hs : s ^ 2 = 5) : reducedTheta s * reducedTheta (-s) = 1 := by
  have hp := Fact.out (p := p.Prime)
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    exact hp2 ((Nat.dvd_prime_two_le Nat.prime_two hp.two_le).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  unfold reducedTheta
  field_simp [htwo]
  linear_combination -hs

theorem fib_dvd_iff_theta_pow_eq_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (s : ZMod p) (hs : s ^ 2 = 5) (n : ℕ) :
    p ∣ Nat.fib n ↔ reducedTheta s ^ n = 1 := by
  have hp := Fact.out (p := p.Prime)
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact hp2 ((Nat.dvd_prime_two_le Nat.prime_two hp.two_le).mp hd)
  have hs0 : s ≠ 0 := by
    intro h
    have h5 : (5 : ZMod p) = 0 := by simpa [h] using hs.symm
    have hd := (ZMod.natCast_eq_zero_iff 5 p).mp h5
    exact hp5 ((Nat.dvd_prime_two_le (by decide : Nat.Prime 5) hp.two_le).mp hd)
  let a : ZMod p := (1 + s) / 2
  let b : ZMod p := (1 - s) / 2
  have ha : a ^ 2 = a + 1 := by
    dsimp [a]
    field_simp [htwo]
    linear_combination hs
  have hb : b ^ 2 = b + 1 := by
    dsimp [b]
    field_simp [htwo]
    linear_combination hs
  have hab : a * b = -1 := by
    dsimp [a, b]
    field_simp [htwo]
    linear_combination -hs
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, mul_zero] at hab
    exact one_ne_zero (neg_eq_zero.mp hab.symm)
  have htheta : reducedTheta s = a / b := by
    have h : reducedTheta s = -a ^ 2 := by
      rw [ha]
      dsimp [reducedTheta, a]
      field_simp [htwo]
      ring
    rw [h, eq_div_iff_mul_eq hb0]
    linear_combination -a * hab
  have hbinet : ∀ k : ℕ, s * (Nat.fib k : ZMod p) = a ^ k - b ^ k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      match k with
      | 0 => simp
      | 1 =>
        simp only [Nat.fib_one, Nat.cast_one, mul_one, pow_one, a, b]
        field_simp [htwo]
        ring
      | k + 2 =>
        rw [Nat.fib_add_two, Nat.cast_add, mul_add, ih k (by omega), ih (k + 1) (by omega)]
        rw [pow_add a k 2, pow_add b k 2, ha, hb]
        ring
  rw [htheta, div_pow, div_eq_iff (pow_ne_zero n hb0), one_mul, ← sub_eq_zero,
    ← hbinet, mul_eq_zero, or_iff_right hs0]
  exact (ZMod.natCast_eq_zero_iff (Nat.fib n) p).symm

/-- Euler's criterion for an arbitrary divisor of the order of the unit group. -/
theorem exists_pow_eq_iff {p m : ℕ} [Fact p.Prime] (hm : m ∣ p - 1)
    {u : ZMod p} (hu : u ≠ 0) :
    (∃ v : ZMod p, v ^ m = u) ↔ u ^ ((p - 1) / m) = 1 := by
  have hp := Fact.out (p := p.Prime)
  have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hp1 (zero_dvd_iff.mp hm)
  have hq : (p - 1) / m * m = p - 1 := Nat.div_mul_cancel hm
  have hqpos : 0 < (p - 1) / m := by
    apply Nat.pos_of_ne_zero
    intro h
    simp only [h, zero_mul] at hq
    exact hp1 hq.symm
  constructor
  · rintro ⟨v, rfl⟩
    have hv : v ≠ 0 := by rintro rfl; exact hu (zero_pow hm0)
    rw [← pow_mul, mul_comm, hq]
    exact ZMod.pow_card_sub_one_eq_one hv
  · intro h
    obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod p)ˣ)
    have horder : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_powers hg, Nat.card_eq_fintype_card, ZMod.card_units]
    obtain ⟨k, hk⟩ := hg (Units.mk0 u hu)
    have hk' : (g.val : ZMod p) ^ k = u := by
      exact congrArg (fun x : (ZMod p)ˣ => x.val) hk
    have hkq : p - 1 ∣ k * ((p - 1) / m) := by
      rw (occs := .pos [1]) [← horder]
      apply orderOf_dvd_of_pow_eq_one
      apply Units.ext
      change (g.val : ZMod p) ^ (k * ((p - 1) / m)) = 1
      rw [pow_mul, hk', h]
    have hmk : m ∣ k := by
      apply Nat.dvd_of_mul_dvd_mul_right hqpos
      simpa only [mul_comm m ((p - 1) / m), hq] using hkq
    obtain ⟨l, rfl⟩ := hmk
    refine ⟨g.val ^ l, ?_⟩
    rw [← pow_mul, mul_comm l m, hk']

theorem rank_dvd_pred {p : ℕ} (hp : p.Prime) (hs : split p) : rank p ∣ p - 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by unfold split at hs; omega
  have hp5 : p ≠ 5 := by unfold split at hs; omega
  obtain ⟨s, hs5⟩ := exists_sqrt_five hs
  obtain ⟨_, hr⟩ := OMA.R_oeis_a001176_R1.fib_dvd_iff_rho_dvd hp
  apply (hr _).mp
  apply (fib_dvd_iff_theta_pow_eq_one hp2 hp5 s hs5 _).mpr
  exact ZMod.pow_card_sub_one_eq_one
    (left_ne_zero_of_mul_eq_one (reducedTheta_mul_conj hp2 hs5))

/-- The prime predicate tested by Moree's splitting field (K_{a,b}). -/
def powerPrimeSet (a b p : ℕ) : Prop :=
  split p ∧ b ≤ columnIndex p ∧ p ∣ Nat.fib ((p - 1) / 2 ^ a)

theorem powerPrimeSet_iff_root {p a b : ℕ} [Fact p.Prime] (hab : a ≤ b)
    (hsplit : split p) (s : ZMod p) (hs : s ^ 2 = 5) :
    powerPrimeSet a b p ↔
      p ≡ 1 [MOD 2 ^ b] ∧ ∃ v : ZMod p, v ^ (2 ^ a : ℕ) = reducedTheta s := by
  have hp := Fact.out (p := p.Prime)
  have hp2 : p ≠ 2 := by unfold split at hsplit; omega
  have hp5 : p ≠ 5 := by unfold split at hsplit; omega
  simp only [powerPrimeSet, hsplit, true_and, ← le_columnIndex_iff hp]
  refine and_congr_right fun hb => ?_
  have hpred : p - 1 ≠ 0 := by have := hp.two_le; omega
  have hd : (2 : ℕ) ^ a ∣ p - 1 :=
    (padicValNat_dvd_iff_le_of_ne_one (by decide) hpred).mpr (hab.trans hb)
  exact (fib_dvd_iff_theta_pow_eq_one hp2 hp5 s hs _).trans
    (exists_pow_eq_iff hd (left_ne_zero_of_mul_eq_one (reducedTheta_mul_conj hp2 hs))).symm

private theorem rank_dvd_quotient_iff {p a : ℕ} (hp : p.Prime) (hs : split p)
    (ha : a ≤ columnIndex p) :
    rank p ∣ (p - 1) / 2 ^ a ↔ padicValNat 2 (rank p) + a ≤ columnIndex p := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpred : p - 1 ≠ 0 := by have := hp.two_le; omega
  have hd : (2 : ℕ) ^ a ∣ p - 1 := (padicValNat_dvd_iff_le hpred).mpr ha
  have hr : rank p ≠ 0 := Nat.ne_of_gt (OMA.R_oeis_a001176_R1.fib_dvd_iff_rho_dvd hp).1
  obtain ⟨k, hk⟩ := rank_dvd_pred hp hs
  have hk0 : k ≠ 0 := by rintro rfl; simp [hpred] at hk
  have hadd : columnIndex p = padicValNat 2 (rank p) + padicValNat 2 k := by
    unfold columnIndex
    rw [hk, padicValNat.mul hr hk0]
  rw [Nat.dvd_div_iff_mul_dvd hd, mul_comm, hk,
    Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hr), padicValNat_dvd_iff_le hk0, hadd]
  omega

private theorem rankOdd_iff_valuation {p : ℕ} (hp : p.Prime) :
    rankOdd p ↔ padicValNat 2 (rank p) = 0 := by
  have hr : rank p ≠ 0 := Nat.ne_of_gt (OMA.R_oeis_a001176_R1.fib_dvd_iff_rho_dvd hp).1
  have ht : 2 ∣ rank p ↔ 1 ≤ padicValNat 2 (rank p) := by
    simpa using (padicValNat_dvd_iff_le_of_ne_one (by decide : 2 ≠ 1) (n := 1) hr)
  rw [rankOdd, Nat.odd_iff, Nat.dvd_iff_mod_eq_zero] at *
  omega

private theorem rankTwo_iff_valuation {p : ℕ} (hp : p.Prime) :
    rankTwo p ↔ padicValNat 2 (rank p) = 1 := by
  have hr : rank p ≠ 0 := Nat.ne_of_gt (OMA.R_oeis_a001176_R1.fib_dvd_iff_rho_dvd hp).1
  have ht : 2 ∣ rank p ↔ 1 ≤ padicValNat 2 (rank p) := by
    simpa using (padicValNat_dvd_iff_le_of_ne_one (by decide : 2 ≠ 1) (n := 1) hr)
  have hf : 4 ∣ rank p ↔ 2 ≤ padicValNat 2 (rank p) := by
    exact (padicValNat_dvd_iff_le_of_ne_one (by decide : 2 ≠ 1) (n := 2) hr)
  rw [Nat.dvd_iff_mod_eq_zero] at ht hf
  unfold rankTwo
  omega

theorem column_rankOdd_iff {j p : ℕ} (hp : p.Prime) :
    column rankOdd j p ↔ powerPrimeSet j j p ∧ ¬ powerPrimeSet j (j + 1) p := by
  by_cases hsplit : split p
  · have hfib := (OMA.R_oeis_a001176_R1.fib_dvd_iff_rho_dvd hp).2
    change ∀ k, p ∣ Nat.fib k ↔ rank p ∣ k at hfib
    by_cases hcol : j = columnIndex p
    · have hd := rank_dvd_quotient_iff hp hsplit hcol.le
      simp only [column, row, powerPrimeSet, hsplit, true_and, ← hcol, le_rfl,
        Nat.not_succ_le_self, false_and, not_false_eq_true, and_true, hfib,
        rankOdd_iff_valuation hp]
      omega
    · simp only [column, row, powerPrimeSet, hsplit, true_and, eq_comm (a := columnIndex p),
        hcol, and_false, false_iff]
      omega
  · simp [column, row, powerPrimeSet, hsplit]

theorem column_rankTwo_iff {j p : ℕ} (hp : p.Prime) (hj : 1 ≤ j) :
    column rankTwo j p ↔
      (powerPrimeSet (j - 1) j p ∧ ¬ powerPrimeSet (j - 1) (j + 1) p) ∧
      ¬ column rankOdd j p := by
  by_cases hsplit : split p
  · have hfib := (OMA.R_oeis_a001176_R1.fib_dvd_iff_rho_dvd hp).2
    change ∀ k, p ∣ Nat.fib k ↔ rank p ∣ k at hfib
    by_cases hcol : j = columnIndex p
    · have hd := rank_dvd_quotient_iff hp hsplit (by omega : j - 1 ≤ columnIndex p)
      simp only [column, row, powerPrimeSet, hsplit, true_and, ← hcol, le_rfl,
        Nat.not_succ_le_self, false_and, not_false_eq_true, and_true, hfib,
        rankOdd_iff_valuation hp, rankTwo_iff_valuation hp]
      omega
    · simp only [column, row, powerPrimeSet, hsplit, true_and, eq_comm (a := columnIndex p),
        hcol, and_false, not_false_eq_true, and_true, false_iff]
      omega
  · simp [column, row, powerPrimeSet, hsplit]

private theorem hasPrimeShare_diff {Q R : ℕ → Prop} {d e : ℝ}
    (hR : ∀ p, p.Prime → R p → Q p)
    (hQ : HasPrimeShare Q d) (h : HasPrimeShare R e) :
    HasPrimeShare (fun p => Q p ∧ ¬ R p) (d - e) := by
  classical
  have heq (x : ℕ) : primeShare Q x =
      primeShare R x + primeShare (fun p => Q p ∧ ¬ R p) x := by
    rw [primeShare_congr (R := fun p => R p ∨ Q p ∧ ¬ R p) (fun p hp => by
      by_cases hr : R p
      · simp [hr, hR p hp hr]
      · simp [hr]), primeShare_or]
    intro p _ hr hx
    exact hx.2 hr
  exact (hQ.sub h).congr fun x => by linarith [heq x]

theorem hasPrimeShare_fixedColumns_of_powerSets {j : ℕ} (hj : 2 ≤ j)
    (h₁ : HasPrimeShare (powerPrimeSet j j) (2 * (1 / 4 : ℝ) ^ j))
    (h₂ : HasPrimeShare (powerPrimeSet j (j + 1)) ((1 / 4 : ℝ) ^ j))
    (h₃ : HasPrimeShare (powerPrimeSet (j - 1) j) (4 * (1 / 4 : ℝ) ^ j))
    (h₄ : HasPrimeShare (powerPrimeSet (j - 1) (j + 1)) (2 * (1 / 4 : ℝ) ^ j)) :
    HasPrimeShare (column rankOdd j) ((1 / 4 : ℝ) ^ j) ∧
      HasPrimeShare (column rankTwo j) ((1 / 4 : ℝ) ^ j) := by
  have hdiff (a : ℕ) (p : ℕ) (_ : p.Prime) (h : powerPrimeSet a (j + 1) p) :
      powerPrimeSet a j p := ⟨h.1, (Nat.le_succ j).trans h.2.1, h.2.2⟩
  have ho := hasPrimeShare_diff (hdiff j) h₁ h₂
  rw [show 2 * (1 / 4 : ℝ) ^ j - (1 / 4 : ℝ) ^ j = (1 / 4 : ℝ) ^ j by ring] at ho
  have ho' := (hasPrimeShare_congr (fun _ hp => column_rankOdd_iff (j := j) hp)).mpr ho
  have ht := hasPrimeShare_diff (hdiff (j - 1)) h₃ h₄
  have hsub (p : ℕ) (hp : p.Prime) (h : column rankOdd j p) :
      powerPrimeSet (j - 1) j p ∧ ¬ powerPrimeSet (j - 1) (j + 1) p := by
    obtain ⟨⟨hsp, ho⟩, hc⟩ := h
    have hvol := (rankOdd_iff_valuation hp).mp ho
    have hd := (rank_dvd_quotient_iff hp hsp (by omega : j - 1 ≤ columnIndex p)).mpr (by omega)
    have hf := (OMA.R_oeis_a001176_R1.fib_dvd_iff_rho_dvd hp).2 _ |>.mpr hd
    exact ⟨⟨hsp, hc.ge, hf⟩, fun h' => by have := h'.2.1; omega⟩
  have h := hasPrimeShare_diff hsub ht ho'
  rw [show 4 * (1 / 4 : ℝ) ^ j - 2 * (1 / 4 : ℝ) ^ j - (1 / 4 : ℝ) ^ j =
      (1 / 4 : ℝ) ^ j by ring] at h
  exact ⟨ho', (hasPrimeShare_congr (fun _ hp => column_rankTwo_iff hp (by omega))).mpr h⟩

/-- The exact five anchor propositions follow from the four natural split-prime
counts for each j ≥ 2 in Moree's inclusion–exclusion computation. -/
theorem anchors_of_powerSets
    (h : ∀ j, 2 ≤ j →
      HasPrimeShare (powerPrimeSet j j) (2 * (1 / 4 : ℝ) ^ j) ∧
      HasPrimeShare (powerPrimeSet j (j + 1)) ((1 / 4 : ℝ) ^ j) ∧
      HasPrimeShare (powerPrimeSet (j - 1) j) (4 * (1 / 4 : ℝ) ^ j) ∧
      HasPrimeShare (powerPrimeSet (j - 1) (j + 1)) (2 * (1 / 4 : ℝ) ^ j)) :
    R015718Anchor.density_1_9_1 ∧ R015718Anchor.density_1_9_2 ∧
      R015718Anchor.density_1_9_4 ∧ R015718Anchor.density_21_29_1 ∧
      R015718Anchor.density_21_29_4 := by
  have hc j hj := hasPrimeShare_fixedColumns_of_powerSets hj
    (h j hj).1 (h j hj).2.1 (h j hj).2.2.1 (h j hj).2.2.2
  exact anchors_of_fixed_columns (fun j hj => (hc j hj).1) (fun j hj => (hc j hj).2)

end PisanoMoree

namespace PisanoMoree

open Polynomial

private theorem two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by
  intro h
  exact hp2 ((Nat.dvd_prime_two_le Nat.prime_two (Fact.out (p := p.Prime)).two_le).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp h))

private theorem split_of_sqrt_five {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    {s : ZMod p} (hs : s ^ 2 = 5) : split p := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h5 : (5 : ZMod p) ≠ 0 := by
    intro h
    exact hp5 ((Nat.dvd_prime_two_le (by decide : Nat.Prime 5) (Fact.out (p := p.Prime)).two_le).mp
      ((ZMod.natCast_eq_zero_iff 5 p).mp h))
  have hp5' : ((p : ℤ) : ZMod 5) ≠ 0 := by
    rw [Int.cast_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun h => hp5 ((Nat.dvd_prime_two_le (Fact.out (p := p.Prime))
      (by decide : 2 ≤ 5)).mp h).symm
  have h5' : ((5 : ℤ) : ZMod p) ≠ 0 := by simpa only [Int.cast_ofNat] using h5
  have hleg : legendreSym p 5 = 1 :=
    (legendreSym.eq_one_iff p h5').mpr ⟨s, by simpa only [Int.cast_ofNat, sq] using hs.symm⟩
  have hqr := legendreSym.quadratic_reciprocity hp2 (by decide : (5 : ℕ) ≠ 2) hp5
  have hsign : (-1 : ℤ) ^ (p / 2 * (5 / 2)) = 1 :=
    ((show Even (5 / 2 : ℕ) by decide).mul_left (p / 2)).neg_one_pow
  change legendreSym 5 (p : ℤ) * legendreSym p (5 : ℤ) = _ at hqr
  rw [hleg, hsign, mul_one] at hqr
  obtain ⟨r, hr⟩ := (legendreSym.eq_one_iff 5 hp5').mp hqr
  have hrCast : (p : ZMod 5) = ((r.val * r.val : ℕ) : ZMod 5) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    exact_mod_cast hr
  have hr' : p % 5 = (r.val * r.val) % 5 := by
    simpa only [ZMod.val_natCast] using congrArg ZMod.val hrCast
  have hpmod : p % 5 ≠ 0 := by
    intro h
    apply hp5'
    rw [Int.cast_natCast, ← ZMod.natCast_mod p 5, h, Nat.cast_zero]
  have hv := r.val_lt
  unfold split
  interval_cases h : r.val <;> norm_num [h] at hr' <;> omega

private theorem exists_primitiveRoot_zmod_iff {p m : ℕ} [Fact p.Prime] (hm : m ≠ 0) :
    (∃ z : ZMod p, IsPrimitiveRoot z m) ↔ m ∣ p - 1 := by
  constructor
  · rintro ⟨z, hz⟩
    have h0 : z ≠ 0 := by
      rintro rfl
      have hh := hz.pow_eq_one
      rw [zero_pow hm] at hh
      exact zero_ne_one hh
    exact (hz.pow_eq_one_iff_dvd _).mp (ZMod.pow_card_sub_one_eq_one h0)
  · intro hd
    obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod p)ˣ)
    have h1 : p - 1 ≠ 0 := by have := (Fact.out (p := p.Prime)).two_le; omega
    have horder : orderOf (g : ZMod p) = p - 1 := by
      rw [orderOf_units, orderOf_eq_card_of_forall_mem_powers hg,
        Nat.card_eq_fintype_card, ZMod.card_units]
    refine ⟨(g : ZMod p) ^ ((p - 1) / m), IsPrimitiveRoot.iff_orderOf.mpr ?_⟩
    simpa only [horder] using
      (orderOf_pow_orderOf_div (x := (g : ZMod p)) (horder ▸ h1) (horder ▸ hd))

private theorem unity_splits_iff {p b : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (X ^ (2 ^ b : ℕ) - 1 : (ZMod p)[X]).Splits ↔ (2 ^ b : ℕ) ∣ p - 1 := by
  classical
  let m := (2 ^ b : ℕ)
  have hm : m ≠ 0 := pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)
  let _ : NeZero m := ⟨hm⟩
  change (X ^ m - 1 : (ZMod p)[X]).Splits ↔ m ∣ p - 1
  rw [← exists_primitiveRoot_zmod_iff hm]
  constructor
  · intro h
    have hcast : (m : ZMod p) ≠ 0 := by
      push_cast [m]
      exact pow_ne_zero _ (two_ne_zero_zmod hp2)
    have hsep : (X ^ m - C (1 : ZMod p)).Separable :=
      separable_X_pow_sub_C 1 hcast one_ne_zero
    have hroots : (nthRoots m (1 : ZMod p)).card = m := by
      change (X ^ m - C (1 : ZMod p)).roots.card = m
      calc
        (X ^ m - C (1 : ZMod p)).roots.card = (X ^ m - C (1 : ZMod p)).natDegree :=
          splits_iff_card_roots.mp (by simpa only [map_one] using h)
        _ = m := natDegree_X_pow_sub_C
    have hnodup : (nthRoots m (1 : ZMod p)).Nodup := nodup_roots hsep
    apply card_rootsOfUnity_eq_iff_exists_isPrimitiveRoot.mp
    rw [Nat.card_congr (rootsOfUnityEquivNthRoots (ZMod p) m), Nat.card_eq_fintype_card,
      Fintype.card_of_subtype (nthRoots m (1 : ZMod p)).toFinset (by simp),
      Multiset.toFinset_card_of_nodup hnodup, hroots]
  · rintro ⟨z, hz⟩
    simpa only [map_one] using X_pow_sub_C_splits_of_isPrimitiveRoot hz (one_pow m : (1 : ZMod p) ^ m = 1)

/-- The polynomial whose roots are the 2^a-th roots of the two conjugates
of Moree's quadratic unit. -/
noncomputable def thetaPolynomial (R : Type*) [CommRing R] (a : ℕ) : R[X] :=
  X ^ ((2 ^ a : ℕ) * 2) + (C 3 * X ^ (2 ^ a : ℕ) + 1)

private theorem thetaPolynomial_natDegree {F : Type*} [Field F] (a : ℕ) :
    (thetaPolynomial F a).natDegree = 2 ^ a * 2 := by
  have hpos : 0 < (2 : ℕ) ^ a := by positivity
  unfold thetaPolynomial
  rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow]
  refine lt_of_le_of_lt (natDegree_add_le ..) ?_
  apply max_lt
  · exact (natDegree_C_mul_le _ _).trans_lt (by rw [natDegree_X_pow]; omega)
  · rw [natDegree_one]
    omega

private theorem thetaPolynomial_factor {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (a : ℕ) (s : ZMod p) (hs : s ^ 2 = 5) :
    thetaPolynomial (ZMod p) a =
      (X ^ (2 ^ a : ℕ) - C (reducedTheta s)) * (X ^ (2 ^ a : ℕ) - C (reducedTheta (-s))) := by
  have hsum : reducedTheta s + reducedTheta (-s) = -3 := by
    unfold reducedTheta
    field_simp [two_ne_zero_zmod hp2]
    ring
  have hprod := reducedTheta_mul_conj hp2 hs
  unfold thetaPolynomial
  rw [pow_mul, show (C 3 : (ZMod p)[X]) = -(C (reducedTheta s) + C (reducedTheta (-s))) by
        rw [← map_add, hsum, map_neg, neg_neg],
      show (1 : (ZMod p)[X]) = C (reducedTheta s) * C (reducedTheta (-s)) by
        rw [← map_mul, hprod, map_one]]
  ring

/-- The finite polynomial version of Moree's complete-splitting test. -/
theorem powerPrimeSet_iff_polynomials_split {p a b : ℕ} [Fact p.Prime] (hab : a ≤ b)
    (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    powerPrimeSet a b p ↔
      (thetaPolynomial (ZMod p) a).Splits ∧
      (X ^ (2 ^ b : ℕ) - 1 : (ZMod p)[X]).Splits := by
  have hp := Fact.out (p := p.Prime)
  have hpred : p - 1 ≠ 0 := by have := hp.two_le; omega
  have hm : (2 ^ a : ℕ) ≠ 0 := by positivity
  rw [unity_splits_iff hp2]
  constructor
  · intro h
    have hb := (padicValNat_dvd_iff_le_of_ne_one (by decide) hpred).mpr h.2.1
    have ha : (2 ^ a : ℕ) ∣ p - 1 := (pow_dvd_pow 2 hab).trans hb
    obtain ⟨s, hs⟩ := exists_sqrt_five h.1
    obtain ⟨v, hv⟩ := ((powerPrimeSet_iff_root hab h.1 s hs).mp h).2
    obtain ⟨z, hz⟩ := (exists_primitiveRoot_zmod_iff hm).mpr ha
    have hconj : (v⁻¹) ^ (2 ^ a : ℕ) = reducedTheta (-s) := by
      rw [inv_pow, hv]
      have ht := reducedTheta_mul_conj hp2 hs
      calc
        (reducedTheta s)⁻¹ = (reducedTheta s)⁻¹ * 1 := by rw [mul_one]
        _ = reducedTheta (-s) := by
          rw [← ht, inv_mul_cancel_left₀ (left_ne_zero_of_mul_eq_one ht)]
    refine ⟨?_, hb⟩
    rw [thetaPolynomial_factor hp2 a s hs]
    exact (X_pow_sub_C_splits_of_isPrimitiveRoot hz hv).mul
      (X_pow_sub_C_splits_of_isPrimitiveRoot hz hconj)
  · rintro ⟨h, hb⟩
    have hd : (thetaPolynomial (ZMod p) a).degree ≠ 0 := by
      apply degree_ne_of_natDegree_ne
      rw [thetaPolynomial_natDegree]
      positivity
    obtain ⟨v, hv⟩ := h.exists_eval_eq_zero hd
    simp only [thetaPolynomial, eval_add, eval_pow, eval_X, eval_mul, eval_C, eval_one,
      pow_mul] at hv
    let s : ZMod p := -2 * v ^ (2 ^ a : ℕ) - 3
    have hs : s ^ 2 = 5 := by
      dsimp [s]
      linear_combination 4 * hv
    have hv' : v ^ (2 ^ a : ℕ) = reducedTheta s := by
      unfold reducedTheta s
      field_simp [two_ne_zero_zmod hp2]
      ring
    have hsp := split_of_sqrt_five hp2 hp5 hs
    refine (powerPrimeSet_iff_root hab hsp s hs).mpr ⟨?_, v, hv'⟩
    exact (le_columnIndex_iff hp b).mp
      ((padicValNat_dvd_iff_le_of_ne_one (by decide) hpred).mp hb)

/-- The rational-prime predicate for the two reductions, with bad primes removed. -/
def polynomialPrimeSet (a b p : ℕ) : Prop :=
  p ≠ 2 ∧ p ≠ 5 ∧ (thetaPolynomial (ZMod p) a).Splits ∧
    (X ^ (2 ^ b : ℕ) - 1 : (ZMod p)[X]).Splits

theorem powerPrimeSet_iff_polynomialPrimeSet {a b p : ℕ} (hab : a ≤ b) (hp : p.Prime) :
    powerPrimeSet a b p ↔ polynomialPrimeSet a b p := by
  let _ : Fact p.Prime := ⟨hp⟩
  constructor
  · intro h
    have hsplit := h.1
    have hp2 : p ≠ 2 := by unfold split at hsplit; omega
    have hp5 : p ≠ 5 := by unfold split at hsplit; omega
    exact ⟨hp2, hp5, (powerPrimeSet_iff_polynomials_split hab hp2 hp5).mp h⟩
  · rintro ⟨hp2, hp5, hs⟩
    exact (powerPrimeSet_iff_polynomials_split hab hp2 hp5).mpr hs

end PisanoMoree

namespace PisanoMoree

open Filter Topology Finset Asymptotics ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt

theorem hasPrimeShare_of_chebyshev_limit (Q : ℕ → Prop) (A : ℕ → ℝ)
    (d : ℝ) (hd : 0 < d) (h₀ : ∀ n, 0 ≤ A n) (hΛ : ∀ n, A n ≤ d * ArithmeticFunction.vonMangoldt n)
    (B : ℕ) (hp : ∀ p, p.Prime → B < p →
      A p = by classical exact if Q p then d * Real.log p else 0)
    (hlim : Tendsto (fun x : ℝ => (∑ n ∈ Icc 0 ⌊x⌋₊, A n) / x) atTop (𝓝 1)) :
    HasPrimeShare Q (1 / d) := by
  classical
  have hA0 : A 0 = 0 := le_antisymm (by simpa using hΛ 0) (h₀ 0)
  let target : ℕ → ℝ := fun n => if n.Prime ∧ Q n then d * Real.log n else 0
  let E : ℝ := ∑ n ∈ Ioc 0 B, ‖A n - target n‖
  have hE : 0 ≤ E := sum_nonneg fun _ _ => norm_nonneg _
  let A' : ℕ → ℝ := fun n => if n.Prime then target n else A n
  have hcut (x : ℝ) : ‖(∑ n ∈ Ioc 0 ⌊x⌋₊, A n) -
      ∑ n ∈ Ioc 0 ⌊x⌋₊, A' n‖ ≤ E := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hs (n : ℕ) (hn : n ∈ Ioc 0 ⌊x⌋₊) :
        ‖A n - A' n‖ ≤ if n ≤ B then ‖A n - target n‖ else 0 := by
      by_cases hnP : n.Prime
      · by_cases hB : n ≤ B
        · simp [A', hnP, hB]
        · simp [A', target, hnP, hB, hp n hnP (lt_of_not_ge hB)]
      · simp [A', hnP]; split_ifs <;> positivity
    refine (sum_le_sum hs).trans ?_
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (by
      intro n hn
      obtain ⟨hlo, hi⟩ := mem_filter.mp hn
      exact mem_Ioc.mpr ⟨(mem_Ioc.mp hlo).1, hi⟩)
      (fun _ _ _ => norm_nonneg _)
  have herror (x : ℝ) : ‖(∑ n ∈ Ioc 0 ⌊x⌋₊, A' n) -
      d * ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ Q p, Real.log p‖ ≤
      d * (Chebyshev.psi x - Chebyshev.theta x) := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Finset.mul_sum, sum_filter,
      Finset.mul_sum, sum_filter, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
    by_cases hP : n.Prime
    · by_cases hQ : Q n <;> simp [A', target, hP, hQ]
    · simp [A', hP, Real.norm_of_nonneg (h₀ n), hΛ n]
  have hmain (x : ℝ) :
      ‖(∑ n ∈ Ioc 0 ⌊x⌋₊, A n) -
        d * ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ Q p, Real.log p‖ ≤
      E + d * (Chebyshev.psi x - Chebyshev.theta x) := by
    have heq : (∑ n ∈ Ioc 0 ⌊x⌋₊, A n) -
        d * ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ Q p, Real.log p =
        ((∑ n ∈ Ioc 0 ⌊x⌋₊, A n) - ∑ n ∈ Ioc 0 ⌊x⌋₊, A' n) +
        ((∑ n ∈ Ioc 0 ⌊x⌋₊, A' n) -
          d * ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ Q p, Real.log p) := by ring
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add (hcut x) (herror x))
  have hsmall : (fun x : ℝ => (∑ n ∈ Ioc 0 ⌊x⌋₊, A n) -
      d * ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ Q p, Real.log p) =o[atTop] id := by
    have hb := (isLittleO_const_id_atTop (c := E)).add
      ((Chebyshev.isLittleO_psi_sub_theta_id).const_mul_left d)
    refine (IsBigO.of_bound' (Eventually.of_forall fun x => ?_)).trans_isLittleO hb
    exact (hmain x).trans (Real.le_norm_self _)
  have hlim' : Tendsto (fun x : ℝ => (∑ n ∈ Ioc 0 ⌊x⌋₊, A n) / x) atTop (𝓝 1) := by
    refine hlim.congr fun x => ?_
    rw [← Finset.sum_Ioc_add_eq_sum_Icc (Nat.zero_le ⌊x⌋₊), hA0, add_zero]
  have hweighted : Tendsto (fun x : ℝ =>
      (∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ Q p, Real.log p) / x) atTop (𝓝 (1 / d)) := by
    have h := (hlim'.sub hsmall.tendsto_div_nhds_zero).div_const d
    rw [sub_zero] at h
    refine h.congr fun x => ?_
    simp only [id_eq]
    field_simp [hd.ne']
    <;> ring
  have hcard : Tendsto (fun x : ℝ =>
      (#{p ∈ Ioc 0 ⌊x⌋₊ | p.Prime ∧ Q p} : ℝ) * Real.log x / x) atTop (𝓝 (1 / d)) := by
    have h := hweighted.add
      (Chebyshev.isLittleO_card_prime_with_mul_log_sum_prime_log_with Q).tendsto_div_nhds_zero
    rw [add_zero] at h
    exact h.congr fun x => by simp only [id_eq]; ring
  let n : ℕ → ℝ := fun x => ((x - 1 : ℕ) : ℝ)
  have hn_nat : Tendsto (fun x : ℕ => x - 1) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop (b + 1)] with x hx
    omega
  have hn : Tendsto n atTop atTop := tendsto_natCast_atTop_atTop.comp hn_nat
  have hnum : Tendsto (fun x =>
      (primesWhere Q x).card * (Real.log (n x) / n x))
      atTop (𝓝 (1 / d)) := by
    refine (hcard.comp hn).congr fun x => ?_
    simp only [Function.comp_apply, n, Nat.floor_natCast, strict_count_eq_inclusive, mul_div_assoc]
  have hden : Tendsto (fun x =>
      (primesWhere (fun _ => True) x).card * (Real.log (n x) / n x))
      atTop (𝓝 (1 : ℝ)) := by
    have h := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop
      (q := 1) (a := 0) (by decide)).comp hn
    refine (show Tendsto _ atTop (𝓝 (1 : ℝ)) by simpa using h).congr fun x => ?_
    simp only [Function.comp_apply, n, Nat.floor_natCast, strict_count_eq_inclusive, mul_div_assoc]
    congr 3
    ext p
    simp [Nat.ModEq, Nat.mod_one]
  refine (div_one (1 / d) ▸ hnum.div hden one_ne_zero).congr' ?_
  filter_upwards [eventually_ge_atTop 3] with x hx
  have hn1 : (1 : ℝ) < n x := by
    dsimp [n]
    exact_mod_cast (show 1 < x - 1 by omega)
  exact mul_div_mul_right _ _ (div_ne_zero (Real.log_pos hn1).ne' (by linarith))

theorem anchors_of_polynomialCounts
    (h : ∀ j, 2 ≤ j →
      HasPrimeShare (polynomialPrimeSet j j) (2 * (1 / 4 : ℝ) ^ j) ∧
      HasPrimeShare (polynomialPrimeSet j (j + 1)) ((1 / 4 : ℝ) ^ j) ∧
      HasPrimeShare (polynomialPrimeSet (j - 1) j) (4 * (1 / 4 : ℝ) ^ j) ∧
      HasPrimeShare (polynomialPrimeSet (j - 1) (j + 1)) (2 * (1 / 4 : ℝ) ^ j)) :
    R015718Anchor.density_1_9_1 ∧ R015718Anchor.density_1_9_2 ∧
      R015718Anchor.density_1_9_4 ∧ R015718Anchor.density_21_29_1 ∧
      R015718Anchor.density_21_29_4 := by
  refine anchors_of_powerSets fun j hj => ?_
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h j hj
  exact ⟨(hasPrimeShare_congr (fun _ hp => powerPrimeSet_iff_polynomialPrimeSet (by omega) hp)).mpr h₁,
    (hasPrimeShare_congr (fun _ hp => powerPrimeSet_iff_polynomialPrimeSet (by omega) hp)).mpr h₂,
    (hasPrimeShare_congr (fun _ hp => powerPrimeSet_iff_polynomialPrimeSet (by omega) hp)).mpr h₃,
    (hasPrimeShare_congr (fun _ hp => powerPrimeSet_iff_polynomialPrimeSet (by omega) hp)).mpr h₄⟩

end PisanoMoree

/- Compatibility port from AxiomMath/DedekindZetaZeroFree at 15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4. Apache-2.0. Each following section is labelled by its upstream module. -/

/- Upstream module DedekindZetaZeroFree.Arithmetic.RayClasses.Character -/
section

namespace DedekindZetaZeroFree

noncomputable section
open scoped NumberField Classical

structure RayClassCharacter (F : Type) [Field F] [NumberField F] (𝔪 : Ideal (𝓞 F)) where
  toFun : Ideal (𝓞 F) → ℂ
  map_mul' : ∀ I J, toFun (I * J) = toFun I * toFun J
  map_top' : toFun ⊤ = 1
  eq_zero_iff' : ∀ I, toFun I = 0 ↔ (I = ⊥ ∨ I ⊔ 𝔪 ≠ ⊤)
  map_span' : ∀ α : 𝓞 F, α ≠ 0 → α - 1 ∈ 𝔪 → (∀ φ : F →+* ℝ, 0 < φ (α : F)) →
    toFun (Ideal.span {α}) = 1

instance (F : Type) [Field F] [NumberField F] (𝔪 : Ideal (𝓞 F)) :
    CoeFun (RayClassCharacter F 𝔪) (fun _ => Ideal (𝓞 F) → ℂ) :=
  ⟨RayClassCharacter.toFun⟩

def RayClassCharacter.IsPrimitive {F : Type} [Field F] [NumberField F] {𝔪 : Ideal (𝓞 F)}
    (η : RayClassCharacter F 𝔪) : Prop :=
  ∀ 𝔣 : Ideal (𝓞 F), 𝔪 < 𝔣 → ∃ α : 𝓞 F, α ≠ 0 ∧ α - 1 ∈ 𝔣 ∧ (∀ φ : F →+* ℝ, 0 < φ (α : F)) ∧
    Ideal.span {α} ⊔ 𝔪 = ⊤ ∧ η (Ideal.span {α}) ≠ 1

def RayClassCharacter.IsPrincipal {F : Type} [Field F] [NumberField F] {𝔪 : Ideal (𝓞 F)}
    (η : RayClassCharacter F 𝔪) : Prop :=
  ∀ I : Ideal (𝓞 F), I ≠ ⊥ → I ⊔ 𝔪 = ⊤ → η I = 1

structure QuadraticHeckeFamily (F : Type) [Field F] [NumberField F] (𝔠 : Ideal (𝓞 F)) where
  cond : Ideal (𝓞 F) → Ideal (𝓞 F)
  χ : (𝔞 : Ideal (𝓞 F)) → RayClassCharacter F (cond 𝔞)
  primitive : ∀ 𝔞, Squarefree 𝔞 → 𝔞 ⊔ 𝔠 = ⊤ → cond 𝔞 ≠ ⊥ ∧ (χ 𝔞).IsPrimitive
  quadratic : ∀ 𝔞 𝔟, Squarefree 𝔞 → 𝔞 ⊔ 𝔠 = ⊤ → (χ 𝔞) 𝔟 ^ 3 = (χ 𝔞) 𝔟
  G : Type
  instGroup : Group G
  instFinite : Finite G
  cls : Ideal (𝓞 F) → G
  cls_top : cls ⊤ = 1
  cls_mul : ∀ 𝔞 𝔟, 𝔞 ⊔ 𝔠 = ⊤ → 𝔟 ⊔ 𝔠 = ⊤ → cls (𝔞 * 𝔟) = cls 𝔞 * cls 𝔟
  C : G → G → ℂ
  C_sq : ∀ g h, C g h ^ 2 = 1
  reciprocity : ∀ 𝔞 𝔟, Squarefree 𝔞 → 𝔞 ⊔ 𝔠 = ⊤ → Squarefree 𝔟 → 𝔟 ⊔ 𝔠 = ⊤ → 𝔞 ⊔ 𝔟 = ⊤ →
    (χ 𝔞) 𝔟 = (χ 𝔟) 𝔞 * C (cls 𝔞) (cls 𝔟)
  product_primitive : ∀ 𝔞 𝔟, Squarefree 𝔞 → 𝔞 ⊔ 𝔠 = ⊤ → Squarefree 𝔟 → 𝔟 ⊔ 𝔠 = ⊤ →
    𝔞 ⊔ 𝔟 = ⊤ → cls 𝔞 = cls 𝔟 →
    ∃ ψ : RayClassCharacter F (𝔞 * 𝔟), ψ.IsPrimitive ∧
      ∀ 𝔫, 𝔫 ⊔ (cond 𝔞 * cond 𝔟) = ⊤ → ψ 𝔫 = (χ 𝔞) 𝔫 * (starRingEnd ℂ) ((χ 𝔟) 𝔫)

end

end DedekindZetaZeroFree
end

/- Upstream module DedekindZetaZeroFree.Arithmetic.Ideals.PrimeFactorization -/
section

/-
Copyright (c) 2026 The FLT Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FLT Project
-/

/-
Vendored from https://github.com/LeanPool/lean-pool,
commit 68aa6ee63d20ad76bcc15f595adfc72949991f06.
Original source: LeanPool/Odlyzko/DedekindZeta/IdealPrimeFactorization.lean.
Port to Lean 4.35.0-rc2: local imports and namespace renamed; module visibility syntax removed.
The full upstream Apache-2.0 license is included in LICENSE.
-/

noncomputable section

open Ideal IsDedekindDomain UniqueFactorizationMonoid

open NumberField

namespace DedekindZetaZeroFree.Odlyzko

variable (K : Type*) [Field K] [NumberField K]

abbrev NonzeroIdeal :=
  {I : Ideal (𝓞 K) // I ≠ 0}

noncomputable def idealPrimeFactors (I : NonzeroIdeal K) :
    Multiset (HeightOneSpectrum (𝓞 K)) :=
  Multiset.pmap
    (p := fun P : Ideal (𝓞 K) ↦ Prime P)
    (fun _ hP ↦ HeightOneSpectrum.ofPrime hP)
    (normalizedFactors (I : Ideal (𝓞 K)))
    prime_of_normalized_factor

noncomputable def idealOfPrimeFactors
    (m : Multiset (HeightOneSpectrum (𝓞 K))) : NonzeroIdeal K :=
  ⟨(m.map HeightOneSpectrum.asIdeal).prod, by
    exact Multiset.prod_ne_zero fun h ↦
      let ⟨P, hP, heq⟩ := Multiset.mem_map.mp h
      P.ne_bot (heq ▸ rfl)⟩

omit [NumberField K] in
@[simp] theorem idealOfPrimeFactors_coe
    (m : Multiset (HeightOneSpectrum (𝓞 K))) :
    (idealOfPrimeFactors K m : Ideal (𝓞 K)) =
      (m.map HeightOneSpectrum.asIdeal).prod :=
  rfl

theorem idealOfPrimeFactors_idealPrimeFactors (I : NonzeroIdeal K) :
    idealOfPrimeFactors K (idealPrimeFactors K I) = I := by
  apply Subtype.ext
  simp only [idealOfPrimeFactors_coe, idealPrimeFactors, Multiset.map_pmap]
  rw [show Multiset.pmap
      (fun _ hP ↦ (HeightOneSpectrum.ofPrime hP).asIdeal)
      (normalizedFactors (I : Ideal (𝓞 K))) prime_of_normalized_factor =
      normalizedFactors (I : Ideal (𝓞 K)) by
        calc
          _ = Multiset.pmap (fun P (_ : Prime P) ↦ P)
              (normalizedFactors (I : Ideal (𝓞 K)))
              prime_of_normalized_factor := by simp
          _ = Multiset.map id (normalizedFactors (I : Ideal (𝓞 K))) :=
                Multiset.pmap_eq_map _ _ _ _
          _ = normalizedFactors (I : Ideal (𝓞 K)) := Multiset.map_id _]
  simpa only [normalize_eq] using prod_normalizedFactors_eq I.2

theorem idealPrimeFactors_idealOfPrimeFactors
    (m : Multiset (HeightOneSpectrum (𝓞 K))) :
    idealPrimeFactors K (idealOfPrimeFactors K m) = m := by
  rw [idealPrimeFactors]
  have hprime :
      ∀ P ∈ m.map HeightOneSpectrum.asIdeal, Prime P := by
    intro P hP
    obtain ⟨Q, -, rfl⟩ := Multiset.mem_map.mp hP
    exact Q.prime
  have hpmap :
      Multiset.pmap (fun _ hP ↦ HeightOneSpectrum.ofPrime hP)
        (m.map HeightOneSpectrum.asIdeal) hprime = m := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons P m ih =>
        simp_all
  have hnorm : normalizedFactors
      (idealOfPrimeFactors K m : Ideal (𝓞 K)) =
      m.map HeightOneSpectrum.asIdeal := by
    rw [idealOfPrimeFactors_coe]
    exact normalizedFactors_prod_of_prime hprime
  simp_all

noncomputable def nonzeroIdealEquivPrimeFactors :
    NonzeroIdeal K ≃ Multiset (HeightOneSpectrum (𝓞 K)) where
  toFun := idealPrimeFactors K
  invFun := idealOfPrimeFactors K
  left_inv := idealOfPrimeFactors_idealPrimeFactors K
  right_inv := idealPrimeFactors_idealOfPrimeFactors K

end DedekindZetaZeroFree.Odlyzko

end
end

/- Upstream module DedekindZetaZeroFree.Analysis.FiniteFiberDirichletSeries -/
section

/-
Vendored from https://github.com/LeanPool/lean-pool,
commit 68aa6ee63d20ad76bcc15f595adfc72949991f06.
Original source: LeanPool/Odlyzko/DedekindZeta/FiniteFiberSeries.lean.
Port to Lean 4.35.0-rc2: local imports and namespace renamed; module visibility syntax removed.
The full upstream Apache-2.0 license is included in LICENSE.
-/

open NumberField

namespace DedekindZetaZeroFree.Odlyzko

theorem tsum_sigma_of_summable {β E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] [T3Space E]
    {γ : β → Type*} (w : (Σ b, γ b) → E)
    (hfiber : ∀ b, Summable (fun x : γ b ↦ w ⟨b, x⟩))
    (hw : Summable w) :
    (∑' x, w x) = ∑' b, ∑' x, w ⟨b, x⟩ :=
  Summable.tsum_sigma' hfiber hw

theorem hasSum_inversePower_eq_lSeries_fiberCard
    {α : Type*} (ν : α → ℕ) [∀ n, Finite {a : α // ν a = n}]
    (hν : ∀ a, ν a ≠ 0) {s : ℂ}
    (hsum : Summable (fun a ↦ ((ν a : ℂ) ^ (-s)))) :
    HasSum (fun a ↦ ((ν a : ℂ) ^ (-s)))
      (LSeries (fun n ↦ (Nat.card {a : α // ν a = n} : ℂ)) s) := by
  let e := Equiv.sigmaFiberEquiv ν
  apply e.hasSum_iff.mp
  have hsigma :
      Summable (fun x : Σ n, {a : α // ν a = n} ↦
        ((ν x.2.1 : ℂ) ^ (-s))) :=
    hsum.comp_injective e.injective
  have hfiber (n : ℕ) :
      Summable (fun a : {a : α // ν a = n} ↦
        ((ν a.1 : ℂ) ^ (-s))) :=
    Summable.of_finite
  have hfiberSum (n : ℕ) :
      (∑' a : {a : α // ν a = n}, ((ν a.1 : ℂ) ^ (-s))) =
        LSeries.term
          (fun n ↦ (Nat.card {a : α // ν a = n} : ℂ)) s n := by
    by_cases hn : n = 0
    · subst n
      have : IsEmpty {a : α // ν a = 0} :=
        ⟨fun a ↦ (hν a.1) a.2⟩
      simp
    · let : Fintype {a : α // ν a = n} := Fintype.ofFinite _
      rw [tsum_fintype, LSeries.term_of_ne_zero hn]
      simp_rw [show ∀ a : {a : α // ν a = n}, ν a.1 = n from fun a ↦ a.2]
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card,
        Finset.card_univ, Complex.cpow_neg, div_eq_mul_inv]
  have heq :
      (∑' x : Σ n, {a : α // ν a = n},
        ((ν x.2.1 : ℂ) ^ (-s))) =
        LSeries (fun n ↦ (Nat.card {a : α // ν a = n} : ℂ)) s := by
    calc
      _ = ∑' n, ∑' a : {a : α // ν a = n},
          ((ν a.1 : ℂ) ^ (-s)) :=
        tsum_sigma_of_summable
          (fun x : Σ n, {a : α // ν a = n} ↦
            ((ν x.2.1 : ℂ) ^ (-s))) hfiber hsigma
      _ = ∑' n, LSeries.term
          (fun n ↦ (Nat.card {a : α // ν a = n} : ℂ)) s n := by simp_all
      _ = LSeries (fun n ↦
          (Nat.card {a : α // ν a = n} : ℂ)) s := rfl
  exact heq ▸ hsigma.hasSum

theorem summable_inversePower_of_lSeriesSummable_fiberCard
    {α : Type*} (ν : α → ℕ) [∀ n, Finite {a : α // ν a = n}]
    (hν : ∀ a, ν a ≠ 0) {s : ℂ}
    (hsum :
      LSeriesSummable
        (fun n ↦ (Nat.card {a : α // ν a = n} : ℂ)) s) :
    Summable (fun a ↦ ((ν a : ℂ) ^ (-s))) := by
  rw [← summable_norm_iff]
  let e := Equiv.sigmaFiberEquiv ν
  apply e.summable_iff.mp
  change Summable (fun x : Σ n, {a : α // ν a = n} ↦
    ‖((ν x.2.1 : ℂ) ^ (-s))‖)
  apply (summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).mpr
  constructor
  · intro n
    exact Summable.of_finite
  · have houter :
        (fun n ↦
          ∑' a : {a : α // ν a = n},
            ‖((ν a.1 : ℂ) ^ (-s))‖) =
        (fun n ↦
          ‖LSeries.term
            (fun n ↦ (Nat.card {a : α // ν a = n} : ℂ)) s n‖) := by
      funext n
      by_cases hn : n = 0
      · subst n
        have : IsEmpty {a : α // ν a = 0} :=
          ⟨fun a ↦ (hν a.1) a.2⟩
        simp
      · let : Fintype {a : α // ν a = n} := Fintype.ofFinite _
        rw [tsum_fintype, LSeries.term_of_ne_zero hn]
        simp_rw [show ∀ a : {a : α // ν a = n}, ν a.1 = n from
          fun a ↦ a.2]
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card,
          Finset.card_univ, norm_div, Complex.norm_natCast,
          Complex.cpow_neg, norm_inv, div_eq_mul_inv]
    rw [houter]
    exact hsum.norm

end DedekindZetaZeroFree.Odlyzko
end

/- Upstream module DedekindZetaZeroFree.LFunctions.Dedekind.LocalFactor -/
section

/-
Copyright (c) 2026 Imperial College London. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FLT Project
-/

/-
Vendored from https://github.com/LeanPool/lean-pool,
commit 68aa6ee63d20ad76bcc15f595adfc72949991f06.
Original source: LeanPool/Odlyzko/DedekindZeta/LocalFactor.lean.
Port to Lean 4.35.0-rc2: local imports and namespace renamed; module visibility syntax removed.
The full upstream Apache-2.0 license is included in LICENSE.
-/

open NumberField

namespace DedekindZetaZeroFree.Odlyzko

noncomputable def inverseNormPower (q : ℕ) (s : ℂ) : ℂ :=
  (q : ℂ) ^ (-s)

noncomputable def localFactor (q : ℕ) (s : ℂ) : ℂ :=
  (1 - inverseNormPower q s)⁻¹

lemma norm_inverseNormPower (q : ℕ) (hq : 0 < q) (s : ℂ) :
    ‖inverseNormPower q s‖ = (q : ℝ) ^ (-s.re) := by
  simp [inverseNormPower, Complex.norm_natCast_cpow_of_pos hq]

end DedekindZetaZeroFree.Odlyzko
end

/- Upstream module DedekindZetaZeroFree.LFunctions.Dedekind.PrimeIdealFactor -/
section

/-
Vendored from https://github.com/LeanPool/lean-pool,
commit 68aa6ee63d20ad76bcc15f595adfc72949991f06.
Original source: LeanPool/Odlyzko/DedekindZeta/PrimeIdealFactor.lean.
Port to Lean 4.35.0-rc2: local imports and namespace renamed; module visibility syntax removed.
The full upstream Apache-2.0 license is included in LICENSE.
-/

open Ideal IsDedekindDomain

open NumberField

namespace DedekindZetaZeroFree.Odlyzko

variable (K : Type*) [Field K] [NumberField K]

noncomputable def primeIdealNorm (P : HeightOneSpectrum (𝓞 K)) : ℕ :=
  absNorm P.asIdeal

lemma one_lt_primeIdealNorm (P : HeightOneSpectrum (𝓞 K)) :
    1 < primeIdealNorm K P := by
  apply Nat.one_lt_iff_ne_zero_and_ne_one.mpr
  constructor
  · simpa [primeIdealNorm, Ideal.absNorm_eq_zero_iff] using P.ne_bot
  · simpa [primeIdealNorm, Ideal.absNorm_eq_one_iff] using P.isPrime.ne_top

noncomputable def primeIdealFactor (P : HeightOneSpectrum (𝓞 K)) (s : ℂ) : ℂ :=
  localFactor (primeIdealNorm K P) s

end DedekindZetaZeroFree.Odlyzko
end

/- Upstream module DedekindZetaZeroFree.LFunctions.Dedekind.IdealNormCoefficients -/
section

/-
Vendored from https://github.com/LeanPool/lean-pool,
commit 68aa6ee63d20ad76bcc15f595adfc72949991f06.
Original source: LeanPool/Odlyzko/DedekindZeta/Coefficients.lean.
Port to Lean 4.35.0-rc2: local imports and namespace renamed; module visibility syntax removed.
The full upstream Apache-2.0 license is included in LICENSE.
-/

open Ideal

open NumberField

namespace DedekindZetaZeroFree.Odlyzko

variable (K : Type*) [Field K] [NumberField K]

noncomputable def idealNormCount (n : ℕ) : ℕ :=
  Nat.card {I : Ideal (𝓞 K) // absNorm I = n}

lemma dedekindZeta_eq_LSeries_idealNormCount (s : ℂ) :
    NumberField.dedekindZeta K s = LSeries (fun n ↦ (idealNormCount K n : ℂ)) s :=
  rfl

end DedekindZetaZeroFree.Odlyzko
end

/- Upstream module DedekindZetaZeroFree.LFunctions.Dedekind.DirichletSeriesConvergence -/
section

/-
Vendored from https://github.com/LeanPool/lean-pool,
commit 68aa6ee63d20ad76bcc15f595adfc72949991f06.
Original source: LeanPool/Odlyzko/DedekindZeta/Convergence.lean.
Port to Lean 4.35.0-rc2: local imports and namespace renamed; module visibility syntax removed.
The full upstream Apache-2.0 license is included in LICENSE.
-/

noncomputable section

open Filter Ideal Set Topology

open NumberField

namespace DedekindZetaZeroFree.Odlyzko

variable (K : Type*) [Field K] [NumberField K]

theorem tendsto_sum_idealNormCount_div :
    Tendsto
      (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, (idealNormCount K k : ℝ)) / n)
      atTop (𝓝 (NumberField.dedekindZeta_residue K)) := by
  rw [NumberField.dedekindZeta_residue_def]
  refine ((Ideal.tendsto_norm_le_div_atTop₀ K).comp
    tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
  simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
  congr 1
  norm_cast
  simp only [idealNormCount]
  rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // absNorm I = 0} by
      simp [Ideal.absNorm_eq_zero_iff],
    Finset.sum_Ioc_add_eq_sum_Icc n.zero_le,
    ← Finset.card_preimage_eq_sum_card_image_eq
      (fun k _ ↦ Ideal.finite_setOfPred_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

theorem lSeriesSummable_idealNormCount {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (idealNormCount K n : ℂ)) s := by
  refine LSeriesSummable_of_sum_norm_bigO_and_nonneg ?_
    (fun n ↦ by positivity) zero_le_one hs
  exact Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow
    (by simpa using tendsto_sum_idealNormCount_div K)

theorem hasSum_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    HasSum (LSeries.term (fun n ↦ (idealNormCount K n : ℂ)) s)
      (NumberField.dedekindZeta K s) := by
  rw [dedekindZeta_eq_LSeries_idealNormCount]
  exact (lSeriesSummable_idealNormCount K hs).LSeriesHasSum

end DedekindZetaZeroFree.Odlyzko

end
end

/- Upstream module DedekindZetaZeroFree.LFunctions.Dedekind.PrimeIdealSummability -/
section

/-
Vendored from https://github.com/LeanPool/lean-pool,
commit 68aa6ee63d20ad76bcc15f595adfc72949991f06.
Original source: LeanPool/Odlyzko/DedekindZeta/PrimeIdealSummability.lean.
Port to Lean 4.35.0-rc2: local imports and namespace renamed; module visibility syntax removed.
The full upstream Apache-2.0 license is included in LICENSE.
-/

noncomputable section

open Ideal IsDedekindDomain

open NumberField

namespace DedekindZetaZeroFree.Odlyzko

variable (K : Type*) [Field K] [NumberField K]

theorem summable_ideal_absNorm_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun I : Ideal (𝓞 K) ↦ (absNorm I : ℝ) ^ (-σ)) := by
  let e := Equiv.sigmaFiberEquiv (absNorm : Ideal (𝓞 K) → ℕ)
  rw [← e.summable_iff]
  apply (summable_sigma_of_nonneg (fun x ↦
    Real.rpow_nonneg (Nat.cast_nonneg (absNorm (e x))) _)).2
  constructor
  · intro n
    let : Fintype {I : Ideal (𝓞 K) // absNorm I = n} :=
      (Ideal.finite_setOfPred_absNorm_eq n).fintype
    exact Summable.of_finite
  · have hseries :=
      (lSeriesSummable_idealNormCount K (s := (σ : ℂ)) (by simpa using hσ)).norm
    convert hseries using 1
    ext n
    simp only [e, Equiv.sigmaFiberEquiv_apply, LSeries.norm_term_eq]
    split_ifs with hn
    · subst n
      have hzero :
          (fun y : {I : Ideal (𝓞 K) // absNorm I = 0} ↦
            (absNorm (y : Ideal (𝓞 K)) : ℝ) ^ (-σ)) = 0 := by
        funext y
        rw [y.2]
        simp [ne_of_gt (zero_lt_one.trans hσ)]
      rw [hzero]
      change (∑' _ : {I : Ideal (𝓞 K) // absNorm I = 0}, (0 : ℝ)) = 0
      simp
    · have hconst :
          (fun y : {I : Ideal (𝓞 K) // absNorm I = n} ↦
            (absNorm (y : Ideal (𝓞 K)) : ℝ) ^ (-σ)) =
            fun _ ↦ (n : ℝ) ^ (-σ) := by grind
      rw [hconst, tsum_const]
      simp only [idealNormCount, nsmul_eq_mul, norm_natCast]
      rw [Real.rpow_neg (Nat.cast_nonneg n)]
      simp [div_eq_mul_inv]

end DedekindZetaZeroFree.Odlyzko

end
end

/- Upstream module DedekindZetaZeroFree.LFunctions.Dedekind.IdealNormSeries -/
section

/-
Vendored from https://github.com/LeanPool/lean-pool,
commit 68aa6ee63d20ad76bcc15f595adfc72949991f06.
Original source: LeanPool/Odlyzko/DedekindZeta/IdealSeries.lean.
Port to Lean 4.35.0-rc2: local imports and namespace renamed; module visibility syntax removed.
The full upstream Apache-2.0 license is included in LICENSE.
-/

noncomputable section

section

open Complex Nat

open NumberField

namespace DedekindZetaZeroFree.Odlyzko

variable (K : Type*) [Field K] [NumberField K]

noncomputable def dedekindZetaSummand (s : ℂ) (n : ℕ) : ℂ :=
  LSeries.term (fun m ↦ (idealNormCount K m : ℂ)) s n

@[simp] lemma dedekindZetaSummand_zero (s : ℂ) :
    dedekindZetaSummand K s 0 = 0 := by
  simp [dedekindZetaSummand]

end DedekindZetaZeroFree.Odlyzko

end

section

open Ideal IsDedekindDomain

open NumberField

namespace DedekindZetaZeroFree.Odlyzko

variable (K : Type*) [Field K] [NumberField K]

noncomputable def idealInverseNormPower (s : ℂ) (I : Ideal (𝓞 K)) : ℂ :=
  if I = 0 then 0 else ((absNorm I : ℂ) ^ (-s))

lemma idealInverseNormPower_zero (s : ℂ) :
    idealInverseNormPower K s 0 = 0 := by
  simp [idealInverseNormPower]

lemma idealInverseNormPower_of_ne_zero (s : ℂ) {I : Ideal (𝓞 K)}
    (hI : I ≠ 0) :
    idealInverseNormPower K s I = ((absNorm I : ℂ) ^ (-s)) := by
  unfold idealInverseNormPower
  simp_all

theorem summable_norm_idealInverseNormPower {s : ℂ} (hs : 1 < s.re) :
    Summable (fun I : Ideal (𝓞 K) ↦ ‖idealInverseNormPower K s I‖) := by
  apply (summable_ideal_absNorm_rpow K hs).congr
  intro I
  by_cases hI : I = 0
  · subst I
    simp [idealInverseNormPower, ne_of_gt (zero_lt_one.trans hs)]
  · rw [idealInverseNormPower_of_ne_zero K s hI,
      show ((absNorm I : ℂ) ^ (-s)) =
        inverseNormPower (absNorm I) s by rfl,
      norm_inverseNormPower]
    exact Nat.pos_of_ne_zero (by
      simpa [Ideal.absNorm_eq_zero_iff] using hI)

theorem summable_idealInverseNormPower {s : ℂ} (hs : 1 < s.re) :
    Summable (idealInverseNormPower K s) :=
  (summable_norm_idealInverseNormPower K hs).of_norm

lemma hasSum_idealInverseNormPower_fiber (s : ℂ) (n : ℕ) :
    HasSum
      (fun I : {I : Ideal (𝓞 K) // absNorm I = n} ↦
        idealInverseNormPower K s I)
      (dedekindZetaSummand K s n) := by
  let : Fintype {I : Ideal (𝓞 K) // absNorm I = n} :=
    (Ideal.finite_setOfPred_absNorm_eq n).fintype
  have hf := hasSum_fintype
    (fun I : {I : Ideal (𝓞 K) // absNorm I = n} ↦
      idealInverseNormPower K s I)
  convert hf using 1
  by_cases hn : n = 0
  · subst n
    rw [dedekindZetaSummand_zero]
    symm
    apply Finset.sum_eq_zero
    intro I _
    rw [show (I : Ideal (𝓞 K)) = 0 from
      Ideal.absNorm_eq_zero_iff.mp I.2,
      idealInverseNormPower_zero]
  · simp only [dedekindZetaSummand, LSeries.term_of_ne_zero hn,
      idealNormCount]
    have hconst :
        (fun I : {I : Ideal (𝓞 K) // absNorm I = n} ↦
          idealInverseNormPower K s I) =
        fun _ ↦ inverseNormPower n s := by
      funext I
      rw [idealInverseNormPower_of_ne_zero K s]
      · rw [I.2]
        rfl
      · grind
    rw [hconst, Finset.sum_const, nsmul_eq_mul, inverseNormPower,
      Complex.cpow_neg, div_eq_mul_inv]
    simp

private lemma summable_idealInverseNormPower_fiber (s : ℂ) (n : ℕ) :
    Summable
      (fun I : {I : Ideal (𝓞 K) // absNorm I = n} ↦
        idealInverseNormPower K s I) := by
  let : Fintype {I : Ideal (𝓞 K) // absNorm I = n} :=
    (Ideal.finite_setOfPred_absNorm_eq n).fintype
  exact Summable.of_finite

theorem hasSum_idealInverseNormPower {s : ℂ} (hs : 1 < s.re) :
    HasSum (idealInverseNormPower K s) (NumberField.dedekindZeta K s) := by
  let e := Equiv.sigmaFiberEquiv (absNorm : Ideal (𝓞 K) → ℕ)
  apply e.hasSum_iff.mp
  have hsum :
      Summable (fun x : Σ n, {I : Ideal (𝓞 K) // absNorm I = n} ↦
        idealInverseNormPower K s x.2) :=
    (summable_idealInverseNormPower K hs).comp_injective e.injective
  have heq :
      (∑' x : Σ n, {I : Ideal (𝓞 K) // absNorm I = n},
        idealInverseNormPower K s x.2) =
        NumberField.dedekindZeta K s := by
    calc
      _ = ∑' n, ∑' I : {I : Ideal (𝓞 K) // absNorm I = n},
          idealInverseNormPower K s I :=
        tsum_sigma_of_summable
          (fun x : Σ n, {I : Ideal (𝓞 K) // absNorm I = n} ↦
            idealInverseNormPower K s x.2)
          (summable_idealInverseNormPower_fiber K s)
          hsum
      _ = ∑' n, dedekindZetaSummand K s n := by
        apply tsum_congr
        intro n
        exact (hasSum_idealInverseNormPower_fiber K s n).tsum_eq
      _ = NumberField.dedekindZeta K s :=
        (hasSum_dedekindZeta K hs).tsum_eq
  exact heq ▸ hsum.hasSum

theorem hasSum_nonzeroIdeal_inverseNormPower {s : ℂ} (hs : 1 < s.re) :
    HasSum
      (fun I : NonzeroIdeal K ↦
        ((absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s)))
      (NumberField.dedekindZeta K s) := by
  have h := hasSum_idealInverseNormPower K hs
  let f := fun I : NonzeroIdeal K ↦
    ((absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s))
  have hext :
      idealInverseNormPower K s =
        Function.extend (Subtype.val : NonzeroIdeal K → Ideal (𝓞 K)) f 0 := by
    funext I
    by_cases hI : I = 0
    · subst I
      rw [idealInverseNormPower_zero]
      simp
    · rw [idealInverseNormPower_of_ne_zero K s hI]
      let J : NonzeroIdeal K := ⟨I, hI⟩
      simpa [f, J] using
        (Subtype.val_injective.extend_apply f 0 J).symm
  rw [hext] at h
  exact (hasSum_extend_zero Subtype.val_injective).1 h

end DedekindZetaZeroFree.Odlyzko

end

end
end

/- Upstream module DedekindZetaZeroFree.LFunctions.Dedekind.PrimeIdealEulerProduct -/
section

/-
Vendored from https://github.com/LeanPool/lean-pool,
commit 68aa6ee63d20ad76bcc15f595adfc72949991f06.
Original source: LeanPool/Odlyzko/DedekindZeta/PrimeIdealEulerProduct.lean.
Port to Lean 4.35.0-rc2: local imports and namespace renamed; module visibility syntax removed.
The full upstream Apache-2.0 license is included in LICENSE.
-/

noncomputable section

open NumberField

namespace DedekindZetaZeroFree.Odlyzko

variable {α β E : Type*}

noncomputable def extendByZero [AddCommMonoid E] (e : α → β) (f : α → E) (b : β) : E :=
  Function.extend e f 0 b

lemma extendByZero_apply [AddCommMonoid E] (e : α → β) (he : Function.Injective e)
    (f : α → E) (a : α) :
    extendByZero e f (e a) = f a := by
  exact he.extend_apply f 0 a

lemma extendByZero_eq_zero_of_not_mem_range [AddCommMonoid E] (e : α → β) (f : α → E)
    {b : β} (hb : b ∉ Set.range e) :
    extendByZero e f b = 0 := by
  exact Function.extend_apply' (f := e) f 0 b hb

theorem hasSum_extendByZero [AddCommMonoid E] [TopologicalSpace E]
    (e : α → β) (he : Function.Injective e)
    {f : α → E} {a : E} (hf : HasSum f a) :
    HasSum (extendByZero e f) a := by
  unfold extendByZero
  simp_all

theorem summable_extendByZero [AddCommMonoid E] [TopologicalSpace E]
    (e : α → β) (he : Function.Injective e)
    {f : α → E} (hf : Summable f) :
    Summable (extendByZero e f) := by
  unfold extendByZero
  simp_all

end DedekindZetaZeroFree.Odlyzko

section

open Complex Ideal IsDedekindDomain

open NumberField

namespace DedekindZetaZeroFree.Odlyzko

variable (K : Type*) [Field K] [NumberField K]

theorem absNorm_idealOfPrimeFactors
    (m : Multiset (HeightOneSpectrum (𝓞 K))) :
    absNorm (idealOfPrimeFactors K m : Ideal (𝓞 K)) =
      (m.map (primeIdealNorm K)).prod := by
  rw [idealOfPrimeFactors_coe, map_multiset_prod]
  rw [Multiset.map_map]
  rfl

theorem inverseNormPower_idealOfPrimeFactors
    (m : Multiset (HeightOneSpectrum (𝓞 K))) (s : ℂ) :
    ((absNorm (idealOfPrimeFactors K m : Ideal (𝓞 K)) : ℂ) ^ (-s)) =
      (m.map (fun P ↦ inverseNormPower (primeIdealNorm K P) s)).prod := by
  rw [absNorm_idealOfPrimeFactors]
  induction m using Multiset.induction_on with
  | empty => simp
  | cons P m ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      rw [Nat.cast_mul]
      rw [show
        ((primeIdealNorm K P : ℂ) *
            ((m.map (primeIdealNorm K)).prod : ℂ)) ^ (-s) =
          (primeIdealNorm K P : ℂ) ^ (-s) *
            ((m.map (primeIdealNorm K)).prod : ℂ) ^ (-s) by
        simpa only [ofReal_natCast] using mul_cpow_ofReal_nonneg
          (Nat.cast_nonneg (primeIdealNorm K P))
          (Nat.cast_nonneg (m.map (primeIdealNorm K)).prod) (-s)]
      rw [ih]
      rfl

theorem inverseNormPower_nonzeroIdealEquivPrimeFactors
    (I : NonzeroIdeal K) (s : ℂ) :
    ((absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s)) =
      ((nonzeroIdealEquivPrimeFactors K I).map
        (fun P ↦ inverseNormPower (primeIdealNorm K P) s)).prod := by
  rw [← inverseNormPower_idealOfPrimeFactors]
  congr 2
  exact congr_arg absNorm
    (congr_arg Subtype.val
      ((nonzeroIdealEquivPrimeFactors K).left_inv I).symm)

end DedekindZetaZeroFree.Odlyzko

end

open NumberField

namespace DedekindZetaZeroFree.Odlyzko

variable {M : Type*} [CommMonoidWithZero M]

noncomputable def primeValueHom (a : ℕ → M) : ℕ →*₀ M where
  toFun n :=
    if n = 0 then 0 else
      n.factorization.prod fun p e ↦ a p ^ e
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    simp only [hm, hn, mul_ne_zero hm hn, ↓reduceIte]
    rw [Nat.factorization_mul hm hn]
    exact Finsupp.prod_add_index'
      (f := m.factorization) (g := n.factorization)
      (h := fun p e ↦ a p ^ e)
      (fun p ↦ pow_zero (a p))
      (fun p e₁ e₂ ↦ pow_add (a p) e₁ e₂)

@[simp] theorem primeValueHom_one (a : ℕ → M) :
    primeValueHom a 1 = 1 :=
  map_one _

@[simp] theorem primeValueHom_apply_of_prime (a : ℕ → M) {p : ℕ}
    (hp : p.Prime) :
    primeValueHom a p = a p := by
  rw [primeValueHom]
  simp [hp.ne_zero, hp.factorization]

@[simp] theorem primeValueHom_apply_prime_subtype (a : ℕ → M)
    (p : Nat.Primes) :
    primeValueHom a p = a p :=
  primeValueHom_apply_of_prime a p.prop

theorem primeValueHom_multiset_prod_of_prime (a : ℕ → M)
    {m : Multiset ℕ} (hm : ∀ p ∈ m, p.Prime) :
    primeValueHom a m.prod = (m.map a).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons p m ih =>
      simp_all

end DedekindZetaZeroFree.Odlyzko

section

open Ideal IsDedekindDomain

open NumberField

namespace DedekindZetaZeroFree.Odlyzko

variable (K : Type*) [Field K] [NumberField K]

noncomputable instance countableIdealRingOfIntegers :
    Countable (Ideal (𝓞 K)) := by
  let (n : ℕ) : Fintype {I : Ideal (𝓞 K) // absNorm I = n} :=
    (Ideal.finite_setOfPred_absNorm_eq n).fintype
  exact Countable.of_equiv
    ((n : ℕ) × {I : Ideal (𝓞 K) // absNorm I = n})
    (Equiv.sigmaFiberEquiv (absNorm : Ideal (𝓞 K) → ℕ))

noncomputable instance countableHeightOneSpectrum :
    Countable (HeightOneSpectrum (𝓞 K)) :=
  HeightOneSpectrum.asIdeal_injective.countable

noncomputable instance encodableHeightOneSpectrum :
    Encodable (HeightOneSpectrum (𝓞 K)) :=
  Encodable.ofCountable _

noncomputable def primeIdealCode (P : HeightOneSpectrum (𝓞 K)) : ℕ :=
  Nat.nth Nat.Prime (Encodable.encode P)

lemma prime_primeIdealCode (P : HeightOneSpectrum (𝓞 K)) :
    Nat.Prime (primeIdealCode K P) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

lemma primeIdealCode_injective :
    Function.Injective (primeIdealCode K) :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective.comp
    Encodable.encode_injective

noncomputable def primeIdealCodeEmbedding :
    HeightOneSpectrum (𝓞 K) ↪ Nat.Primes where
  toFun P := ⟨primeIdealCode K P, prime_primeIdealCode K P⟩
  inj' := fun _ _ h ↦ primeIdealCode_injective K (Subtype.ext_iff.mp h)

end DedekindZetaZeroFree.Odlyzko

end

section

open Ideal IsDedekindDomain UniqueFactorizationMonoid

open NumberField

namespace DedekindZetaZeroFree.Odlyzko

variable (K : Type*) [Field K] [NumberField K]

noncomputable def idealPrimeCode (I : NonzeroIdeal K) : ℕ :=
  ((idealPrimeFactors K I).map (primeIdealCode K)).prod

lemma prime_mem_idealPrimeCode_factors (I : NonzeroIdeal K) :
    ∀ p ∈ (idealPrimeFactors K I).map (primeIdealCode K), p.Prime := by
  intro p hp
  obtain ⟨P, -, rfl⟩ := Multiset.mem_map.mp hp
  exact prime_primeIdealCode K P

lemma normalizedFactors_idealPrimeCode (I : NonzeroIdeal K) :
    normalizedFactors (idealPrimeCode K I) =
      (idealPrimeFactors K I).map (primeIdealCode K) := by
  apply normalizedFactors_prod_of_prime
  intro p hp
  exact Nat.prime_iff.mp (prime_mem_idealPrimeCode_factors K I p hp)

lemma idealPrimeCode_injective :
    Function.Injective (idealPrimeCode K) := by
  intro I J h
  apply (nonzeroIdealEquivPrimeFactors K).injective
  change idealPrimeFactors K I = idealPrimeFactors K J
  apply Multiset.map_injective (primeIdealCode_injective K)
  rw [← normalizedFactors_idealPrimeCode K I,
    ← normalizedFactors_idealPrimeCode K J, h]

end DedekindZetaZeroFree.Odlyzko

end

section

open Ideal IsDedekindDomain

open NumberField

namespace DedekindZetaZeroFree.Odlyzko

variable (K : Type*) [Field K] [NumberField K]

noncomputable def primeIdealAtCode (p : ℕ) :
    Option (HeightOneSpectrum (𝓞 K)) := by
  classical
  exact if h : ∃ P, primeIdealCode K P = p then some (Classical.choose h) else none

lemma primeIdealAtCode_eq_some_iff {p : ℕ} {P : HeightOneSpectrum (𝓞 K)} :
    primeIdealAtCode K p = some P ↔ primeIdealCode K P = p := by
  classical
  constructor
  · intro h
    unfold primeIdealAtCode at h
    split at h
    · grind
    · simp at h
  · intro h
    unfold primeIdealAtCode
    rw [dif_pos (show ∃ Q, primeIdealCode K Q = p from ⟨P, h⟩)]
    congr
    exact primeIdealCode_injective K
      ((Classical.choose_spec (show ∃ Q, primeIdealCode K Q = p from ⟨P, h⟩)).trans h.symm)

@[simp] lemma primeIdealAtCode_primeIdealCode
    (P : HeightOneSpectrum (𝓞 K)) :
    primeIdealAtCode K (primeIdealCode K P) = some P :=
  primeIdealAtCode_eq_some_iff K |>.2 rfl

noncomputable def encodedPrimeIdealWeight (s : ℂ) (p : ℕ) : ℂ :=
  (primeIdealAtCode K p).elim 0 fun P ↦
    inverseNormPower (primeIdealNorm K P) s

@[simp] lemma encodedPrimeIdealWeight_primeIdealCode
    (s : ℂ) (P : HeightOneSpectrum (𝓞 K)) :
    encodedPrimeIdealWeight K s (primeIdealCode K P) =
      inverseNormPower (primeIdealNorm K P) s := by
  simp [encodedPrimeIdealWeight]

private lemma inverseNormPower_primeIdeal_ne_zero
    (s : ℂ) (P : HeightOneSpectrum (𝓞 K)) :
    inverseNormPower (primeIdealNorm K P) s ≠ 0 := by
  rw [inverseNormPower, Complex.cpow_ne_zero_iff]
  left
  exact_mod_cast (Nat.zero_lt_of_lt (one_lt_primeIdealNorm K P)).ne'

lemma encodedPrimeIdealWeight_ne_zero_iff (s : ℂ) (p : ℕ) :
    encodedPrimeIdealWeight K s p ≠ 0 ↔
      ∃ P, primeIdealCode K P = p := by
  constructor
  · intro hw
    cases h : primeIdealAtCode K p with
    | none => simp [encodedPrimeIdealWeight, h] at hw
    | some P => exact ⟨P, (primeIdealAtCode_eq_some_iff K).1 h⟩
  · rintro ⟨P, hP⟩
    rw [encodedPrimeIdealWeight,
      (primeIdealAtCode_eq_some_iff K).2 hP]
    exact inverseNormPower_primeIdeal_ne_zero K s P

noncomputable def encodedIdealSummand (s : ℂ) : ℕ →*₀ ℂ :=
  primeValueHom (encodedPrimeIdealWeight K s)

lemma encodedIdealSummand_idealPrimeCode
    (s : ℂ) (I : NonzeroIdeal K) :
    encodedIdealSummand K s (idealPrimeCode K I) =
      ((absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s)) := by
  rw [encodedIdealSummand, idealPrimeCode,
    primeValueHom_multiset_prod_of_prime
      (encodedPrimeIdealWeight K s)
      (prime_mem_idealPrimeCode_factors K I)]
  rw [inverseNormPower_nonzeroIdealEquivPrimeFactors]
  change
    (((idealPrimeFactors K I).map (primeIdealCode K)).map
      (encodedPrimeIdealWeight K s)).prod =
      ((idealPrimeFactors K I).map
        (fun P ↦ inverseNormPower (primeIdealNorm K P) s)).prod
  simp

lemma exists_idealPrimeCode_eq_of_primeFactors {n : ℕ} (hn : n ≠ 0)
    (hcodes : ∀ p ∈ (n.primeFactorsList : Multiset ℕ),
      ∃ P, primeIdealCode K P = p) :
    ∃ I : NonzeroIdeal K, idealPrimeCode K I = n := by
  classical
  let m : Multiset (HeightOneSpectrum (𝓞 K)) :=
    Multiset.pmap
      (fun p hp ↦ Classical.choose (hcodes p hp))
      (n.primeFactorsList : Multiset ℕ)
      (fun p hp ↦ hp)
  have hmap :
      m.map (primeIdealCode K) = (n.primeFactorsList : Multiset ℕ) := by

    change (Multiset.pmap (fun p hp ↦ Classical.choose (hcodes p hp))
        (n.primeFactorsList : Multiset ℕ) (fun p hp ↦ hp)).map (primeIdealCode K) =
      (n.primeFactorsList : Multiset ℕ)
    rw [Multiset.map_pmap]
    calc
      Multiset.pmap
          (fun p hp ↦ primeIdealCode K (Classical.choose (hcodes p hp)))
          (n.primeFactorsList : Multiset ℕ) (fun p hp ↦ hp) =
          Multiset.pmap (fun p (_ : p ∈ (n.primeFactorsList : Multiset ℕ)) ↦ p)
            (n.primeFactorsList : Multiset ℕ) (fun p hp ↦ hp) := by grind
      _ = Multiset.map id (n.primeFactorsList : Multiset ℕ) :=
        Multiset.pmap_eq_map _ _ _ _
      _ = (n.primeFactorsList : Multiset ℕ) := Multiset.map_id _
  refine ⟨idealOfPrimeFactors K m, ?_⟩
  rw [idealPrimeCode, idealPrimeFactors_idealOfPrimeFactors, hmap,
    Multiset.prod_coe, Nat.prod_primeFactorsList hn]

lemma exists_idealPrimeCode_eq_of_encodedIdealSummand_ne_zero
    (s : ℂ) {n : ℕ} (hn : encodedIdealSummand K s n ≠ 0) :
    ∃ I : NonzeroIdeal K, idealPrimeCode K I = n := by
  have hn0 : n ≠ 0 := by grind
  apply exists_idealPrimeCode_eq_of_primeFactors K hn0
  intro p hp
  apply (encodedPrimeIdealWeight_ne_zero_iff K s p).1
  have hpsupp : p ∈ n.factorization.support := by simp_all
  have hprod : n.factorization.prod
      (fun q e ↦ encodedPrimeIdealWeight K s q ^ e) ≠ 0 := by
    simpa [encodedIdealSummand, primeValueHom, hn0] using hn
  have := (Finsupp.prod_ne_zero_iff.mp hprod p hpsupp)
  exact (pow_ne_zero_iff (Finsupp.mem_support_iff.mp hpsupp)).mp this

theorem encodedIdealSummand_ne_zero_iff (s : ℂ) (n : ℕ) :
    encodedIdealSummand K s n ≠ 0 ↔
      ∃ I : NonzeroIdeal K, idealPrimeCode K I = n := by
  constructor
  · exact exists_idealPrimeCode_eq_of_encodedIdealSummand_ne_zero K s
  · rintro ⟨I, rfl⟩
    rw [encodedIdealSummand_idealPrimeCode]
    apply Complex.cpow_ne_zero_iff.mpr
    left
    exact_mod_cast (show absNorm (I : Ideal (𝓞 K)) ≠ 0 by
      simpa [Ideal.absNorm_eq_zero_iff] using I.2)

end DedekindZetaZeroFree.Odlyzko

end

section

open Ideal IsDedekindDomain

open NumberField

namespace DedekindZetaZeroFree.Odlyzko

variable (K : Type*) [Field K] [NumberField K]

theorem summable_nonzeroIdeal_norm_inverseNormPower {s : ℂ} (hs : 1 < s.re) :
    Summable (fun I : NonzeroIdeal K ↦
      ‖((absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s))‖) := by
  have hreal :
      Summable (fun I : NonzeroIdeal K ↦
        (absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-s.re)) := by
    change Summable
      ((fun I : Ideal (𝓞 K) ↦ (absNorm I : ℝ) ^ (-s.re)) ∘
        Subtype.val)
    exact (summable_ideal_absNorm_rpow K hs).comp_injective
      Subtype.val_injective
  apply hreal.congr
  intro I
  rw [show ((absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s)) =
      inverseNormPower (absNorm (I : Ideal (𝓞 K))) s by rfl,
    norm_inverseNormPower]
  exact Nat.pos_of_ne_zero (by
    simpa [Ideal.absNorm_eq_zero_iff] using I.2)

lemma norm_encodedIdealSummand_eq_extendByZero (s : ℂ) :
    (fun n ↦ ‖encodedIdealSummand K s n‖) =
      extendByZero (idealPrimeCode K)
        (fun I : NonzeroIdeal K ↦
          ‖((absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s))‖) := by
  funext n
  by_cases hn : encodedIdealSummand K s n = 0
  · rw [hn, norm_zero]
    symm
    apply extendByZero_eq_zero_of_not_mem_range
      (idealPrimeCode K) _
    intro hrange
    obtain ⟨I, hI⟩ := hrange
    apply (encodedIdealSummand_ne_zero_iff K s n).2 ⟨I, hI⟩
    simp_all
  · obtain ⟨I, hI⟩ :=
      (encodedIdealSummand_ne_zero_iff K s n).1 hn
    subst n
    rw [extendByZero_apply (idealPrimeCode K)
      (idealPrimeCode_injective K),
      encodedIdealSummand_idealPrimeCode]

theorem summable_norm_encodedIdealSummand {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n ↦ ‖encodedIdealSummand K s n‖) := by
  rw [norm_encodedIdealSummand_eq_extendByZero]
  exact summable_extendByZero
    (idealPrimeCode K) (idealPrimeCode_injective K)
    (summable_nonzeroIdeal_norm_inverseNormPower K hs)

end DedekindZetaZeroFree.Odlyzko

end

section

open Ideal IsDedekindDomain

open NumberField

namespace DedekindZetaZeroFree.Odlyzko

variable (K : Type*) [Field K] [NumberField K]

lemma encodedIdealSummand_eq_extendByZero (s : ℂ) :
    (encodedIdealSummand K s : ℕ → ℂ) =
      extendByZero (idealPrimeCode K)
        (fun I : NonzeroIdeal K ↦
          ((absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s))) := by
  funext n
  by_cases hn : encodedIdealSummand K s n = 0
  · rw [hn]
    symm
    apply extendByZero_eq_zero_of_not_mem_range
      (idealPrimeCode K) _
    intro hrange
    obtain ⟨I, hI⟩ := hrange
    exact ((encodedIdealSummand_ne_zero_iff K s n).2 ⟨I, hI⟩) hn
  · obtain ⟨I, hI⟩ :=
      (encodedIdealSummand_ne_zero_iff K s n).1 hn
    subst n
    rw [extendByZero_apply (idealPrimeCode K)
      (idealPrimeCode_injective K),
      encodedIdealSummand_idealPrimeCode]

theorem hasSum_encodedIdealSummand {s : ℂ} (hs : 1 < s.re) :
    HasSum (encodedIdealSummand K s) (NumberField.dedekindZeta K s) := by
  rw [encodedIdealSummand_eq_extendByZero]
  exact hasSum_extendByZero
    (idealPrimeCode K) (idealPrimeCode_injective K)
    (hasSum_nonzeroIdeal_inverseNormPower K hs)

noncomputable def encodedIdealFactor (s : ℂ) (p : Nat.Primes) : ℂ :=
  (1 - encodedIdealSummand K s p)⁻¹

lemma encodedIdealFactor_primeIdealCode (s : ℂ)
    (P : HeightOneSpectrum (𝓞 K)) :
    encodedIdealFactor K s (primeIdealCodeEmbedding K P) =
      primeIdealFactor K P s := by
  rw [encodedIdealFactor, encodedIdealSummand,
    show ((primeIdealCodeEmbedding K P : Nat.Primes) : ℕ) =
      primeIdealCode K P by rfl]
  rw [primeValueHom_apply_of_prime _
      (prime_primeIdealCode K P),
    encodedPrimeIdealWeight_primeIdealCode]
  rfl

lemma encodedIdealFactor_eq_one_of_not_mem_range (s : ℂ)
    (p : Nat.Primes)
    (hp : p ∉ Set.range (primeIdealCodeEmbedding K)) :
    encodedIdealFactor K s p = 1 := by
  have hnone : primeIdealAtCode K p = none := by
    cases h : primeIdealAtCode K p with
    | none => simp
    | some P =>
        exfalso
        apply hp
        refine ⟨P, Subtype.ext ?_⟩
        exact (primeIdealAtCode_eq_some_iff K).1 h
  rw [encodedIdealFactor, encodedIdealSummand,
    primeValueHom_apply_prime_subtype, encodedPrimeIdealWeight, hnone]
  simp

theorem dedekindZeta_primeIdeal_eulerProduct_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd
      (fun P : HeightOneSpectrum (𝓞 K) ↦ primeIdealFactor K P s)
      (NumberField.dedekindZeta K s) := by
  have hEuler :
      HasProd (encodedIdealFactor K s)
        (∑' n, encodedIdealSummand K s n) := by
    exact EulerProduct.eulerProduct_completely_multiplicative_hasProd
      (summable_norm_encodedIdealSummand K hs)
  rw [(hasSum_encodedIdealSummand K hs).tsum_eq] at hEuler
  have hcodes :
      HasProd
        (encodedIdealFactor K s ∘ primeIdealCodeEmbedding K)
        (NumberField.dedekindZeta K s) :=
    ((primeIdealCodeEmbedding K).injective.hasProd_iff
      (encodedIdealFactor_eq_one_of_not_mem_range K s)).2 hEuler
  exact hcodes.congr_fun fun P ↦
    (encodedIdealFactor_primeIdealCode K s P).symm

end DedekindZetaZeroFree.Odlyzko

end

end
end

/- Upstream module DedekindZetaZeroFree.LFunctions.Dedekind.GammaFactors -/
section

namespace DedekindZetaZeroFree.AbelianQuotient

noncomputable section

def zetaGammaFactor (K : Type) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  (((|NumberField.discr K| : ℤ) : ℂ) ^ (s / 2)) *
    Complex.Gammaℝ s ^ NumberField.InfinitePlace.nrRealPlaces K *
    Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces K

def zetaGammaReciprocal (K : Type) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  (((|NumberField.discr K| : ℤ) : ℂ) ^ (-s / 2)) *
    (Complex.Gammaℝ s)⁻¹ ^ NumberField.InfinitePlace.nrRealPlaces K *
    (Complex.Gammaℂ s)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K

end

end DedekindZetaZeroFree.AbelianQuotient
end

/- Upstream module DedekindZetaZeroFree.LFunctions.Dedekind.ReciprocalGammaFactor -/
section

namespace DedekindZetaZeroFree.AbelianQuotient

open Complex

theorem zetaGammaReciprocal_differentiable (K : Type) [Field K] [NumberField K] :
    Differentiable ℂ (zetaGammaReciprocal K) := by
  have hc : ((|NumberField.discr K| : ℤ) : ℂ) ≠ 0 := by
    simp [NumberField.discr_ne_zero K]
  unfold zetaGammaReciprocal
  refine Differentiable.mul (Differentiable.mul ?_ ?_) ?_
  · exact (differentiable_id.neg.div_const 2).const_cpow (Or.inl hc)
  · exact (Complex.differentiable_Gammaℝ_inv.pow _)
  · exact (Complex.differentiable_Gammaℂ_inv.pow _)

theorem zetaGammaReciprocal_zero (K : Type) [Field K] [NumberField K] :
    zetaGammaReciprocal K 0 = 0 := by
  have hsum := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank (K := K)
  have hrank : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hGℝ : Complex.Gammaℝ 0 = 0 := by
    rw [Complex.Gammaℝ_eq_zero_iff]; exact ⟨0, by simp⟩
  have hGℂ : Complex.Gammaℂ 0 = 0 := by
    rw [Complex.Gammaℂ_def, (Complex.Gamma_eq_zero_iff 0).mpr ⟨0, by simp⟩, mul_zero]
  unfold zetaGammaReciprocal
  simp only [neg_zero, zero_div, cpow_zero, one_mul, hGℝ, hGℂ, inv_zero]
  rcases eq_or_ne (NumberField.InfinitePlace.nrRealPlaces K) 0 with h1 | h1
  · have h2 : NumberField.InfinitePlace.nrComplexPlaces K ≠ 0 := by
      rw [h1] at hsum; omega
    rw [h1]
    simp only [pow_zero, one_mul]
    exact zero_pow h2
  · rw [zero_pow h1, zero_mul]

theorem zetaGammaReciprocal_mul_factor (K : Type) [Field K] [NumberField K]
    (s : ℂ) (hs : 1 < s.re) :
    zetaGammaReciprocal K s * zetaGammaFactor K s = 1 := by
  have hs0 : 0 < s.re := lt_trans zero_lt_one hs
  have hc : ((|NumberField.discr K| : ℤ) : ℂ) ≠ 0 := by
    simp [NumberField.discr_ne_zero K]
  have hGℝ : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs0
  have hGℂ : Complex.Gammaℂ s ≠ 0 := by
    rw [Complex.Gammaℂ_def]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (cpow_ne_zero_iff.mpr (Or.inl (by norm_num))))
      (Complex.Gamma_ne_zero_of_re_pos hs0)
  have hc1 : ((|NumberField.discr K| : ℤ) : ℂ) ^ (-s / 2) *
      ((|NumberField.discr K| : ℤ) : ℂ) ^ (s / 2) = 1 := by
    rw [← cpow_add _ _ hc, show -s / 2 + s / 2 = 0 by ring, cpow_zero]
  have hℝ : (Complex.Gammaℝ s)⁻¹ ^ NumberField.InfinitePlace.nrRealPlaces K *
      Complex.Gammaℝ s ^ NumberField.InfinitePlace.nrRealPlaces K = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hGℝ, one_pow]
  have hℂ : (Complex.Gammaℂ s)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K *
      Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces K = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hGℂ, one_pow]
  unfold zetaGammaReciprocal zetaGammaFactor
  calc (((|NumberField.discr K| : ℤ) : ℂ) ^ (-s / 2) *
        (Complex.Gammaℝ s)⁻¹ ^ NumberField.InfinitePlace.nrRealPlaces K *
        (Complex.Gammaℂ s)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K) *
      (((|NumberField.discr K| : ℤ) : ℂ) ^ (s / 2) *
        Complex.Gammaℝ s ^ NumberField.InfinitePlace.nrRealPlaces K *
        Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces K)
      = (((|NumberField.discr K| : ℤ) : ℂ) ^ (-s / 2) *
          ((|NumberField.discr K| : ℤ) : ℂ) ^ (s / 2)) *
        ((Complex.Gammaℝ s)⁻¹ ^ NumberField.InfinitePlace.nrRealPlaces K *
          Complex.Gammaℝ s ^ NumberField.InfinitePlace.nrRealPlaces K) *
        ((Complex.Gammaℂ s)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K *
          Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces K) := by ring
    _ = 1 := by rw [hc1, hℝ, hℂ]; ring

end DedekindZetaZeroFree.AbelianQuotient
end

/- Upstream module DedekindZetaZeroFree.Analysis.EntireDivisionAtZero -/
section

namespace DedekindZetaZeroFree.AbelianQuotient

theorem entire_division_at_zero (q : ℂ → ℂ) (hq : Differentiable ℂ q) (hq0 : q 0 = 0) :
    ∃ u : ℂ → ℂ, Differentiable ℂ u ∧ ∀ s : ℂ, q s = s * u s := by
  refine ⟨dslope q 0, ?_, ?_⟩
  · rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope (s := Set.univ) (c := 0) Filter.univ_mem).mpr
      hq.differentiableOn
  · intro s
    have h := sub_smul_dslope_of_zero hq0 s
    simpa using h.symm

end DedekindZetaZeroFree.AbelianQuotient
end

/- Upstream module DedekindZetaZeroFree.Arithmetic.Units.FundamentalDomainIntegration -/
section

/-
Mechanical port of `LeanPool/Odlyzko/CompletedZeta/UnitFundamentalDomain.lean`
from https://github.com/LeanPool/lean-pool at exact revision
`68aa6ee63d20ad76bcc15f595adfc72949991f06` (Lean 4.35.0-rc3, ported to rc2).
Original copyright and author attribution are retained above. Released under
Apache 2.0; the full license is in the repository root `LICENSE`.
The only source changes are imports, module visibility syntax, and namespace.
-/

noncomputable section

open Finset MeasureTheory Module NumberField NumberField.InfinitePlace
  NumberField.Units Set dirichletUnitTheorem

namespace DedekindZetaZeroFree.Theta

open mixedEmbedding mixedEmbedding.fundamentalCone

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in

abbrev unitFundamentalParamSet (K : Type*) [Field K] [NumberField K] :
    Set (realSpace K) :=
  Set.univ.pi fun w ↦ if w = w₀ then Set.univ else Set.Ico 0 1

theorem measurableSet_unitFundamentalParamSet :
    MeasurableSet (unitFundamentalParamSet K) := by
  classical
  refine MeasurableSet.univ_pi fun _ ↦ ?_
  split_ifs
  · simp
  · simp

theorem mem_unitFundamentalParamSet_iff
    (x : realSpace K) :
    x ∈ unitFundamentalParamSet K ↔
      ∀ w, w ≠ w₀ → x w ∈ Set.Ico 0 1 := by simp

open scoped Classical in
open scoped Classical in
open scoped Classical in

def unitFloor (x : realSpace K) : InfinitePlace K → ℤ :=
  fun w ↦ if w = w₀ then 0 else ⌊x w⌋

open scoped Classical in

def unitCoordinateShift
    (z : {w : InfinitePlace K // w ≠ w₀} → ℤ) : realSpace K :=
  fun w ↦ if hw : w = w₀ then 0 else z ⟨w, hw⟩

open scoped Classical in

def fundamentalUnitForShift
    (z : {w : InfinitePlace K // w ≠ w₀} → ℤ) : (𝓞 K)ˣ :=
  ∏ i, fundSystem K (equivFinRank.symm i) ^ z i

theorem expMapBasis_add_unitCoordinateShift
    (x : realSpace K) (z : {w : InfinitePlace K // w ≠ w₀} → ℤ) :
    expMapBasis (x + unitCoordinateShift z) =
      (fun w ↦ w (fundamentalUnitForShift z)) * expMapBasis x := by
  classical
  ext w
  rw [expMapBasis_apply', expMapBasis_apply']
  simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  have hradial :
      (x + unitCoordinateShift z) w₀ = x w₀ := by
    simp [unitCoordinateShift]
  have hcoord (i : {w : InfinitePlace K // w ≠ w₀}) :
      (x + unitCoordinateShift z) i = x i + (z i : ℝ) := by
    simp [unitCoordinateShift, i.prop]
  have hrpow (i : {w : InfinitePlace K // w ≠ w₀}) :
      w (fundSystem K (equivFinRank.symm i)) ^
          (x i + (z i : ℝ)) =
        w (fundSystem K (equivFinRank.symm i)) ^ x i *
          w (fundSystem K (equivFinRank.symm i)) ^ z i := by
    rw [Real.rpow_add_intCast]
    simp
  rw [hradial]
  simp_rw [hcoord, hrpow]
  rw [Finset.prod_mul_distrib]
  have hunit :
      w (fundamentalUnitForShift z) =
        ∏ i, w (fundSystem K (equivFinRank.symm i)) ^ z i := by
    rw [fundamentalUnitForShift, Units.coe_prod, map_prod, map_prod]
    apply Finset.prod_congr rfl
    intro i _
    cases z i <;> simp [zpow_negSucc, map_inv₀]
  grind

open scoped Classical in
open scoped Classical in

def unitFundamentalTranslate
    (z : {w : InfinitePlace K // w ≠ w₀} → ℤ) : Set (realSpace K) :=
  (fun x ↦ x - unitCoordinateShift z) ⁻¹' unitFundamentalParamSet K

theorem measurableSet_unitFundamentalTranslate
    (z : {w : InfinitePlace K // w ≠ w₀} → ℤ) :
    MeasurableSet (unitFundamentalTranslate z) :=
  (measurable_id.sub_const _)
    measurableSet_unitFundamentalParamSet

theorem mem_unitFundamentalTranslate_iff
    (x : realSpace K) (z : {w : InfinitePlace K // w ≠ w₀} → ℤ) :
    x ∈ unitFundamentalTranslate z ↔
      (fun i : {w : InfinitePlace K // w ≠ w₀} ↦ unitFloor x i) = z := by
  rw [unitFundamentalTranslate, Set.mem_preimage,
    mem_unitFundamentalParamSet_iff]
  constructor
  · intro hx
    funext i
    have hi := hx i i.prop
    have hi' : x i - (z i : ℝ) ∈ Set.Ico 0 1 := by
      simpa [unitCoordinateShift, i.prop] using hi
    have hfloor :
        ⌊x i - (z i : ℝ)⌋ = 0 :=
      Int.floor_eq_zero_iff.mpr hi'
    simp only [Int.floor_sub_intCast] at hfloor
    simpa [unitFloor, i.prop] using sub_eq_zero.mp hfloor
  · intro hz w hw
    have hfloor := congr_fun hz ⟨w, hw⟩
    have hfloor' : ⌊x w⌋ = z ⟨w, hw⟩ := by
      simpa [unitFloor, hw] using hfloor
    have hshift :
        unitCoordinateShift z w = (z ⟨w, hw⟩ : ℝ) := by
      simp [unitCoordinateShift, hw]
    simp only [Pi.sub_apply, hshift]
    rw [← hfloor']
    simpa only [Int.fract] using
      (show Int.fract (x w) ∈ Set.Ico (0 : ℝ) 1 from
        ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩)

theorem pairwise_disjoint_unitFundamentalTranslate :
    Pairwise fun (z z' : {w : InfinitePlace K // w ≠ w₀} → ℤ) ↦
      Disjoint (unitFundamentalTranslate z) (unitFundamentalTranslate z') := by
  intro z z' hne
  rw [Set.disjoint_left]
  intro x hx hx'
  have hz := (mem_unitFundamentalTranslate_iff x z).mp hx
  have hz' := (mem_unitFundamentalTranslate_iff x z').mp hx'
  simp_all

theorem iUnion_unitFundamentalTranslate :
    ⋃ z : {w : InfinitePlace K // w ≠ w₀} → ℤ,
      unitFundamentalTranslate z = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨fun i ↦ unitFloor x i,
    (mem_unitFundamentalTranslate_iff _ _).mpr rfl⟩

theorem unitFundamentalTranslate_eq_image
    (z : {w : InfinitePlace K // w ≠ w₀} → ℤ) :
    unitFundamentalTranslate z =
      (fun x ↦ x + unitCoordinateShift z) '' unitFundamentalParamSet K := by
  ext x
  constructor
  · intro hx
    refine ⟨x - unitCoordinateShift z, hx, ?_⟩
    simp
  · rintro ⟨y, hy, rfl⟩
    simpa [unitFundamentalTranslate] using hy

theorem setIntegral_unitFundamentalTranslate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : realSpace K → E)
    (z : {w : InfinitePlace K // w ≠ w₀} → ℤ) :
    (∫ x in unitFundamentalTranslate z, f x) =
      ∫ x in unitFundamentalParamSet K,
        f (x + unitCoordinateShift z) := by
  rw [unitFundamentalTranslate_eq_image]
  let e : realSpace K ≃ᵐ realSpace K :=
    MeasurableEquiv.addRight (unitCoordinateShift z)
  have he : MeasurePreserving e volume volume :=
    ⟨e.measurable, by
      simpa [e] using
        (map_add_right_eq_self volume (unitCoordinateShift z))⟩
  exact he.setIntegral_image_emb e.measurableEmbedding f
    (unitFundamentalParamSet K)

theorem integral_eq_tsum_setIntegral_unitFundamentalTranslate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : realSpace K → E) (hf : Integrable f) :
    (∫ x, f x) =
      ∑' z : {w : InfinitePlace K // w ≠ w₀} → ℤ,
        ∫ x in unitFundamentalTranslate z, f x := by
  calc
    (∫ x, f x) =
        ∫ x in ⋃ z : {w : InfinitePlace K // w ≠ w₀} → ℤ,
          unitFundamentalTranslate z, f x := by
      rw [iUnion_unitFundamentalTranslate, setIntegral_univ]
    _ = _ := integral_iUnion measurableSet_unitFundamentalTranslate
      pairwise_disjoint_unitFundamentalTranslate (by
        rw [iUnion_unitFundamentalTranslate]
        simp_all)

theorem integral_eq_tsum_setIntegral_add_unitCoordinateShift
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : realSpace K → E) (hf : Integrable f) :
    (∫ x, f x) =
      ∑' z : {w : InfinitePlace K // w ≠ w₀} → ℤ,
        ∫ x in unitFundamentalParamSet K,
          f (x + unitCoordinateShift z) := by
  rw [integral_eq_tsum_setIntegral_unitFundamentalTranslate f hf]
  congr 1
  funext z
  exact setIntegral_unitFundamentalTranslate f z

open scoped Classical in
theorem setIntegral_expMapBasis_image
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set (realSpace K)} (hs : MeasurableSet s)
    (f : realSpace K → E) :
    (∫ q in expMapBasis '' s, f q) =
      ∫ x in s,
        (Real.exp (x w₀ * Module.finrank ℚ K) *
          (∏ w : {w : InfinitePlace K // IsComplex w},
            expMapBasis x w.1)⁻¹ *
          2⁻¹ ^ nrComplexPlaces K * Module.finrank ℚ K * regulator K) •
            f (expMapBasis x) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (fun x _ ↦ (hasFDerivAt_expMapBasis K x).hasFDerivWithinAt)
    (injective_expMapBasis K).injOn]
  apply setIntegral_congr_fun hs
  intro x _
  change |(fderiv_expMapBasis K x).det| • f (expMapBasis x) = _
  rw [abs_det_fderiv_expMapBasis]

open scoped Classical in
theorem integrableOn_expMapBasis_image_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set (realSpace K)} (hs : MeasurableSet s)
    (f : realSpace K → E) :
    IntegrableOn f (expMapBasis '' s) ↔
      IntegrableOn
        (fun x ↦
          (Real.exp (x w₀ * Module.finrank ℚ K) *
            (∏ w : {w : InfinitePlace K // IsComplex w},
              expMapBasis x w.1)⁻¹ *
            2⁻¹ ^ nrComplexPlaces K * Module.finrank ℚ K * regulator K) •
              f (expMapBasis x))
        s := by
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs
    (fun x _ ↦ (hasFDerivAt_expMapBasis K x).hasFDerivWithinAt)
    (injective_expMapBasis K).injOn]
  apply integrableOn_congr_fun _ hs
  intro x _
  dsimp only
  rw [abs_det_fderiv_expMapBasis]

end DedekindZetaZeroFree.Theta

end
end

/- Upstream module DedekindZetaZeroFree.HarmonicAnalysis.Poisson.GaussianLattice -/
section

/-
Vendored from https://github.com/LeanPool/lean-pool,
commit 68aa6ee63d20ad76bcc15f595adfc72949991f06.
Original source: LeanPool/Odlyzko/Theta/PoissonSummation.lean (1,335 lines).
Port to Lean 4.35.0-rc2: namespace and local imports renamed;
upstream module visibility syntax removed. Original proofs retained.
The full upstream Apache-2.0 license is included in the repository root LICENSE.
-/

noncomputable section

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable {ι : Type*}

def torusQuotientMap (x : ι → ℝ) : UnitAddTorus ι :=
  fun i ↦ (x i : UnitAddCircle)

theorem isOpenQuotientMap_torusQuotientMap :
    IsOpenQuotientMap (torusQuotientMap : (ι → ℝ) → UnitAddTorus ι) := by
  change IsOpenQuotientMap
    (Pi.map fun _ : ι ↦ ((↑) : ℝ → UnitAddCircle))
  exact IsOpenQuotientMap.piMap fun _ ↦
    QuotientAddGroup.isOpenQuotientMap_mk

theorem surjective_torusQuotientMap :
    Function.Surjective
      (torusQuotientMap : (ι → ℝ) → UnitAddTorus ι) :=
  isOpenQuotientMap_torusQuotientMap.surjective

theorem exists_intPi_add_of_torusQuotientMap_eq
    {x y : ι → ℝ} (h : torusQuotientMap x = torusQuotientMap y) :
    ∃ n : ι → ℤ, y = x + fun i ↦ (n i : ℝ) := by
  classical
  have hi (i : ι) :
      ∃ n : ℤ, y i = x i + (n : ℝ) := by
    have hz : ((y i - x i : ℝ) : UnitAddCircle) = 0 := by
      change (y i : UnitAddCircle) - (x i : UnitAddCircle) = 0
      rw [sub_eq_zero]
      exact (congrFun h i).symm
    obtain ⟨n, hn⟩ :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
    grind
  choose n hn using hi
  exact ⟨n, funext hn⟩

theorem torusQuotientMap_add_intPi
    (x : ι → ℝ) (n : ι → ℤ) :
    torusQuotientMap (x + fun i ↦ (n i : ℝ)) =
      torusQuotientMap x := by
  ext i
  simp [torusQuotientMap]

noncomputable def intPeriodization (f : (ι → ℝ) → ℂ) (x : ι → ℝ) : ℂ :=
  ∑' n : ι → ℤ, f (x + fun i ↦ (n i : ℝ))

theorem intPeriodization_add_intPi
    (f : (ι → ℝ) → ℂ) (x : ι → ℝ) (k : ι → ℤ) :
    intPeriodization f (x + fun i ↦ (k i : ℝ)) =
      intPeriodization f x := by
  unfold intPeriodization
  calc
    (∑' n : ι → ℤ,
        f ((x + fun i ↦ (k i : ℝ)) + fun i ↦ (n i : ℝ))) =
        ∑' n : ι → ℤ,
          f (x + fun i ↦ ((k + n) i : ℝ)) := by
      apply tsum_congr
      intro n
      congr 1
      funext i
      simp [add_assoc]
    _ = ∑' n : ι → ℤ, f (x + fun i ↦ (n i : ℝ)) :=
      Equiv.tsum_eq (Equiv.addLeft k)
        (fun n : ι → ℤ ↦ f (x + fun i ↦ (n i : ℝ)))

theorem intPeriodization_eq_of_torusQuotientMap_eq
    (f : (ι → ℝ) → ℂ) {x y : ι → ℝ}
    (h : torusQuotientMap x = torusQuotientMap y) :
    intPeriodization f x = intPeriodization f y := by
  obtain ⟨n, rfl⟩ := exists_intPi_add_of_torusQuotientMap_eq h
  exact (intPeriodization_add_intPi f x n).symm

noncomputable def torusLift {A : Type*} (f : (ι → ℝ) → A) :
    UnitAddTorus ι → A :=
  fun x ↦ f (Function.surjInv surjective_torusQuotientMap x)

theorem torusLift_comp_torusQuotientMap {A : Type*}
    (f : (ι → ℝ) → A)
    (hf : ∀ x y, torusQuotientMap x = torusQuotientMap y → f x = f y) :
    torusLift f ∘ torusQuotientMap = f := by
  funext x
  apply hf
  exact Function.rightInverse_surjInv
    surjective_torusQuotientMap (torusQuotientMap x)

theorem continuous_torusLift {A : Type*} [TopologicalSpace A]
    (f : (ι → ℝ) → A) (hfc : Continuous f)
    (hf : ∀ x y, torusQuotientMap x = torusQuotientMap y → f x = f y) :
    Continuous (torusLift f) := by
  apply isOpenQuotientMap_torusQuotientMap.continuous_comp_iff.mp
  simpa [torusLift_comp_torusQuotientMap f hf] using hfc

noncomputable def torusContinuousMap {A : Type*} [TopologicalSpace A]
    (f : (ι → ℝ) → A) (hfc : Continuous f)
    (hf : ∀ x y, torusQuotientMap x = torusQuotientMap y → f x = f y) :
    C(UnitAddTorus ι, A) :=
  ⟨torusLift f, continuous_torusLift f hfc hf⟩

@[simp]
theorem torusContinuousMap_comp_torusQuotientMap
    {A : Type*} [TopologicalSpace A]
    (f : (ι → ℝ) → A) (hfc : Continuous f)
    (hf : ∀ x y, torusQuotientMap x = torusQuotientMap y → f x = f y)
    (x : ι → ℝ) :
    torusContinuousMap f hfc hf (torusQuotientMap x) = f x :=
  congrFun (torusLift_comp_torusQuotientMap f hf) x

noncomputable def torusPeriodization
    (f : (ι → ℝ) → ℂ) (hf : Continuous (intPeriodization f)) :
    C(UnitAddTorus ι, ℂ) :=
  torusContinuousMap (intPeriodization f) hf
    (fun _x _y h ↦ intPeriodization_eq_of_torusQuotientMap_eq f h)

@[simp]
theorem torusPeriodization_apply_quotient
    (f : (ι → ℝ) → ℂ) (hf : Continuous (intPeriodization f))
    (x : ι → ℝ) :
    torusPeriodization f hf (torusQuotientMap x) =
      intPeriodization f x :=
  torusContinuousMap_comp_torusQuotientMap _ _ _ x

end DedekindZetaZeroFree.AbelianQuotient.Theta

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable {ι : Type*} [Fintype ι]

theorem mFourier_torusQuotientMap
    (n : ι → ℤ) (x : ι → ℝ) :
    UnitAddTorus.mFourier n (torusQuotientMap x) =
      Complex.exp (2 * Real.pi * Complex.I *
        ∑ i, (n i : ℂ) * (x i : ℂ)) := by
  simp only [UnitAddTorus.mFourier, torusQuotientMap,
    ContinuousMap.coe_mk, fourier_coe_apply]
  rw [← Complex.exp_sum]
  push_cast
  rw [Finset.mul_sum]
  ring_nf

theorem mFourier_neg_torusQuotientMap
    (n : ι → ℤ) (x : ι → ℝ) :
    UnitAddTorus.mFourier (-n) (torusQuotientMap x) =
      Complex.exp (-2 * Real.pi * Complex.I *
        ∑ i, (n i : ℂ) * (x i : ℂ)) := by
  rw [mFourier_torusQuotientMap]
  simp

@[simp]
theorem norm_mFourier_torusQuotientMap
    (n : ι → ℤ) (x : ι → ℝ) :
    ‖UnitAddTorus.mFourier n (torusQuotientMap x)‖ = 1 := by
  simp only [UnitAddTorus.mFourier, torusQuotientMap,
    ContinuousMap.coe_mk, norm_prod, fourier_coe_apply]
  apply Finset.prod_eq_one
  intro i _
  rw [Complex.norm_exp]
  simp

end DedekindZetaZeroFree.AbelianQuotient.Theta

section

open Module Submodule
open scoped RealInnerProductSpace

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable {E : Type*} [NormedAddCommGroup E]

theorem innerBilin_nondegenerate [InnerProductSpace ℝ E] :
    (innerₗ E).Nondegenerate := by
  constructor
  · intro x hx
    exact inner_self_eq_zero.mp (hx x)
  · intro x hx
    exact inner_self_eq_zero.mp (hx x)

noncomputable def dualRealBasis [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type*} [Finite ι] [DecidableEq ι] (b : Basis ι ℤ L) :
    Basis ι ℝ E :=
  LinearMap.BilinForm.dualBasis (innerₗ E) innerBilin_nondegenerate
    (b.ofZLatticeBasis ℝ L)

theorem inner_dualRealBasis_apply [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type*} [Finite ι] [DecidableEq ι] (b : Basis ι ℤ L)
    (i : ι) (x : E) :
    inner ℝ (dualRealBasis L b i) x =
      (b.ofZLatticeBasis ℝ L).repr x i := by
  change (innerₗ E) (dualRealBasis L b i) x = _
  simp [dualRealBasis, LinearMap.BilinForm.dualBasis,
    Basis.coe_dualBasis]

noncomputable def dualLattice [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) : Submodule ℤ E :=
  LinearMap.BilinForm.dualSubmodule (innerₗ E) L

theorem mem_dualLattice_iff [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) (y : E) :
    y ∈ dualLattice L ↔ ∀ x : L, ∃ n : ℤ, inner ℝ y (x : E) = n := by
  constructor
  · intro hy x
    obtain ⟨n, hn⟩ := Submodule.mem_one.mp (hy x x.2)
    exact ⟨n, hn.symm⟩
  · intro hy x hx
    obtain ⟨n, hn⟩ := hy ⟨x, hx⟩
    simp_all

theorem span_range_dualRealBasis [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type*} [Finite ι] [DecidableEq ι] (b : Basis ι ℤ L) :
    span ℤ (Set.range (dualRealBasis L b)) = dualLattice L := by
  unfold dualLattice dualRealBasis
  calc
    span ℤ (Set.range (LinearMap.BilinForm.dualBasis (innerₗ E)
      innerBilin_nondegenerate (b.ofZLatticeBasis ℝ L))) =
        LinearMap.BilinForm.dualSubmodule (innerₗ E)
          (span ℤ (Set.range (b.ofZLatticeBasis ℝ L))) :=
      (LinearMap.BilinForm.dualSubmodule_span_of_basis
        (innerₗ E) innerBilin_nondegenerate (b.ofZLatticeBasis ℝ L)).symm
    _ = LinearMap.BilinForm.dualSubmodule (innerₗ E) L := by
      rw [b.ofZLatticeBasis_span ℝ]

instance dualLattice.instDiscreteTopology [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    DiscreteTopology (dualLattice L) := by
  classical
  rw [← span_range_dualRealBasis L (Free.chooseBasis ℤ L)]
  infer_instance

noncomputable def dualLatticeBasis [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type*} [Finite ι] [DecidableEq ι] (b : Basis ι ℤ L) :
    Basis ι ℤ (dualLattice L) :=
  ((dualRealBasis L b).restrictScalars ℤ).map
    (LinearEquiv.ofEq _ _ (span_range_dualRealBasis L b))

@[simp]
theorem dualLatticeBasis_apply_coe [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type*} [Finite ι] [DecidableEq ι] (b : Basis ι ℤ L)
    (i : ι) :
    ((dualLatticeBasis L b i : dualLattice L) : E) =
      dualRealBasis L b i := by
  rw [dualLatticeBasis, Basis.map_apply]
  simp

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Filter Asymptotics
open scoped Topology

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable {E : Type*} [NormedAddCommGroup E]

noncomputable def latticeGaussian (a : ℝ) (x : E) : ℂ :=
  Complex.exp (-(a : ℂ) * (‖x‖ : ℂ) ^ 2)

theorem norm_latticeGaussian (a : ℝ) (x : E) :
    ‖latticeGaussian a x‖ = Real.exp (-a * ‖x‖ ^ 2) := by
  have hvalue :
      latticeGaussian a x =
        ((Real.exp (-a * ‖x‖ ^ 2) : ℝ) : ℂ) := by
    unfold latticeGaussian
    simp
  rw [hvalue, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

theorem norm_latticeGaussian_add_le
    {a : ℝ} (ha : 0 ≤ a) (y z : E) :
    ‖latticeGaussian a (y + z)‖ ≤
      Real.exp (a * ‖y‖ ^ 2) * ‖latticeGaussian (a / 2) z‖ := by
  rw [norm_latticeGaussian, norm_latticeGaussian, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have htri : ‖z‖ ≤ ‖y + z‖ + ‖y‖ := by
    calc
      ‖z‖ = ‖(y + z) - y‖ := by simp
      _ ≤ ‖y + z‖ + ‖y‖ := norm_sub_le _ _
  have hsquare :
      ‖z‖ ^ 2 ≤ 2 * ‖y + z‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    nlinarith [sq_nonneg (‖y + z‖ - ‖y‖),
      norm_nonneg z, norm_nonneg (y + z), norm_nonneg y]
  nlinarith

theorem summable_latticeGaussian [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] {a : ℝ} (ha : 0 < a) :
    Summable (fun x : L ↦ latticeGaussian a (x : E)) := by
  let r : ℝ := -(Module.finrank ℤ L + 1)
  have hr : r < -(Module.finrank ℤ L : ℝ) := by grind
  have hclosed : IsClosed (L : Set E) :=
    by
      change IsClosed (L.toAddSubgroup : Set E)
      exact AddSubgroup.isClosed_of_discrete
  have htend :
      Tendsto (norm ∘ ((↑) : L → E)) cofinite atTop :=
    tendsto_norm_comp_cofinite_atTop_of_isClosedEmbedding
      hclosed.isClosedEmbedding_subtypeVal
  have hdecay :=
    (rexp_neg_quadratic_isLittleO_rpow_atTop
      (a := -a) (b := 0) (by grind) r).isBigO.comp_tendsto htend
  have hreal :
      Summable (fun x : L ↦ Real.exp (-a * ‖(x : E)‖ ^ 2)) := by
    obtain ⟨c, hc, hbound⟩ := hdecay.exists_pos
    apply ((ZLattice.summable_norm_rpow L r hr).mul_left c).of_norm_bounded_eventually
    filter_upwards [hbound.bound] with x hx
    simpa [Function.comp_apply, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hx
  apply hreal.of_norm_bounded
  intro x
  rw [norm_latticeGaussian]

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Module

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable {E : Type*} [NormedAddCommGroup E]

noncomputable def latticeTheta
    (L : Submodule ℤ E) (a : ℝ) : ℂ :=
  ∑' x : L, latticeGaussian a (x : E)

theorem latticeTheta_map_linearIsometryEquiv [NormedSpace ℝ E]
    (L : Submodule ℤ E) (e : E ≃ₗᵢ[ℝ] E) (a : ℝ) :
    latticeTheta
        (L.map (e.toLinearEquiv.restrictScalars ℤ).toLinearMap) a =
      latticeTheta L a := by
  let eZ : E ≃ₗ[ℤ] E := e.toLinearEquiv.restrictScalars ℤ
  let eL :
      L ≃ₗ[ℤ] L.map eZ.toLinearMap :=
    Submodule.equivMapOfInjective eZ.toLinearMap eZ.injective L
  rw [latticeTheta, latticeTheta, ← eL.toEquiv.tsum_eq]
  apply tsum_congr
  intro x
  unfold latticeGaussian
  rw [show ((eL.toEquiv x : L.map eZ.toLinearMap) : E) = e x by rfl,
    e.norm_map]

theorem summable_latticeTheta [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] {a : ℝ} (ha : 0 < a) :
    Summable (fun x : L ↦ latticeGaussian a (x : E)) :=
  summable_latticeGaussian L ha

noncomputable def dualLatticeTheta [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) (a : ℝ) : ℂ :=
  latticeTheta (dualLattice L) a

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Module
open scoped RealInnerProductSpace

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable {E : Type*} [NormedAddCommGroup E] {ι : Type*} [Fintype ι]

noncomputable def latticePoint (L : Submodule ℤ E) (b : Basis ι ℤ L) (n : ι → ℤ) : E :=
  (b.equivFun.symm n : L)

noncomputable def dualLatticePoint [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] [DecidableEq ι]
    (b : Basis ι ℤ L) (n : ι → ℤ) : E :=
  ((dualLatticeBasis L b).equivFun.symm n : dualLattice L)

theorem inner_dualLatticePoint_ofZLatticeBasis_equivFun_symm
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] [DecidableEq ι]
    (b : Basis ι ℤ L) (n : ι → ℤ) (x : ι → ℝ) :
    inner ℝ (dualLatticePoint L b n)
        ((b.ofZLatticeBasis ℝ L).equivFun.symm x) =
      ∑ i, (n i : ℝ) * x i := by
  rw [dualLatticePoint, Basis.equivFun_symm_apply]
  have hn :
      ((↑(∑ i, n i • dualLatticeBasis L b i) :
          dualLattice L) : E) =
        ∑ i, (n i : ℝ) • dualRealBasis L b i := by
    change (dualLattice L).subtype
      (∑ i, n i • dualLatticeBasis L b i) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul]
    have hd :
        (dualLattice L).subtype (dualLatticeBasis L b i) =
          dualRealBasis L b i :=
      dualLatticeBasis_apply_coe L b i
    rw [hd]
    exact (Int.cast_smul_eq_zsmul ℝ (n i)
      (dualRealBasis L b i)).symm
  rw [hn, sum_inner]
  have hrepr (i : ι) :
      (b.ofZLatticeBasis ℝ L).repr
          ((b.ofZLatticeBasis ℝ L).equivFun.symm x) i = x i := by
    change (b.ofZLatticeBasis ℝ L).equivFun
      ((b.ofZLatticeBasis ℝ L).equivFun.symm x) i = x i
    rw [LinearEquiv.apply_symm_apply]
  simp_rw [real_inner_smul_left,
    inner_dualRealBasis_apply, hrepr]

theorem latticeTheta_eq_tsum_coordinates
    (L : Submodule ℤ E) (b : Basis ι ℤ L) (a : ℝ) :
    latticeTheta L a =
      ∑' n : ι → ℤ, latticeGaussian a (latticePoint L b n) := by
  symm
  simpa [latticeTheta, latticePoint] using
    (Equiv.tsum_eq b.equivFun.toEquiv.symm
      (fun x : L ↦ latticeGaussian a (x : E)))

theorem dualLatticeTheta_eq_tsum_coordinates
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] [DecidableEq ι]
    (b : Basis ι ℤ L) (a : ℝ) :
    dualLatticeTheta L a =
      ∑' n : ι → ℤ, latticeGaussian a (dualLatticePoint L b n) := by
  symm
  simpa [dualLatticeTheta, latticeTheta, dualLatticePoint] using
    (Equiv.tsum_eq (dualLatticeBasis L b).equivFun.toEquiv.symm
      (fun x : dualLattice L ↦ latticeGaussian a (x : E)))

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Module

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable {E : Type*} [NormedAddCommGroup E] {ι : Type*} [Fintype ι]

noncomputable def coordinateGaussian [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) (a : ℝ) (x : ι → ℝ) : ℂ :=
  latticeGaussian a ((b.ofZLatticeBasis ℝ L).equivFun.symm x)

noncomputable def coordinateBasisMap [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) :
    C(ι → ℝ, E) :=
  let e := LinearEquiv.toContinuousLinearEquiv
    (b.ofZLatticeBasis ℝ L).equivFun.symm
  ⟨e, e.continuous⟩

theorem continuous_coordinateGaussian [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) (a : ℝ) :
    Continuous (coordinateGaussian L b a) := by
  classical
  unfold coordinateGaussian latticeGaussian
  have hlin : Continuous fun x : ι → ℝ ↦
      (b.ofZLatticeBasis ℝ L).equivFun.symm x :=
    (LinearEquiv.toContinuousLinearEquiv
      (b.ofZLatticeBasis ℝ L).equivFun.symm).continuous
  fun_prop

theorem ofZLatticeBasis_equivFun_symm_intCast
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) (n : ι → ℤ) :
    (b.ofZLatticeBasis ℝ L).equivFun.symm (fun i ↦ (n i : ℝ)) =
      latticePoint L b n := by
  rw [Basis.equivFun_symm_apply, latticePoint,
    Basis.equivFun_symm_apply]
  have hcoe :
      ((↑(∑ i, n i • b i) : L) : E) =
        ∑ i, n i • (b i : E) := by simp
  rw [hcoe]
  apply Finset.sum_congr rfl
  intro i _
  rw [Basis.ofZLatticeBasis_apply]
  exact Int.cast_smul_eq_zsmul ℝ (n i) (b i : E)

noncomputable def coordinateGaussianTranslate
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) (a : ℝ) (n : ι → ℤ) :
    C(ι → ℝ, ℂ) :=
  ⟨fun x ↦ coordinateGaussian L b a
      (x + fun i ↦ (n i : ℝ)),
    (continuous_coordinateGaussian L b a).comp
      (continuous_id.add (continuous_pi fun _ ↦ continuous_const))⟩

theorem summable_norm_latticeGaussian_latticePoint
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L]
    (b : Basis ι ℤ L) {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ι → ℤ ↦
      ‖latticeGaussian a (latticePoint L b n)‖) := by
  have hs := (Equiv.summable_iff
    (e := b.equivFun.toEquiv.symm)).mpr
      (summable_latticeGaussian L ha).norm
  simpa [Function.comp_def, latticePoint] using hs

theorem norm_coordinateGaussianTranslate_apply_le
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) {a : ℝ} (ha : 0 < a)
    (x : ι → ℝ) (n : ι → ℤ) :
    ‖coordinateGaussianTranslate L b a n x‖ ≤
      Real.exp (a * ‖coordinateBasisMap L b x‖ ^ 2) *
        ‖latticeGaussian (a / 2) (latticePoint L b n)‖ := by
  classical
  change ‖coordinateGaussian L b a
      (x + fun i ↦ (n i : ℝ))‖ ≤ _
  have hsplit :
      (b.ofZLatticeBasis ℝ L).equivFun.symm
          (x + fun i ↦ (n i : ℝ)) =
        coordinateBasisMap L b x + latticePoint L b n := by
    rw [map_add, ofZLatticeBasis_equivFun_symm_intCast]
    rfl
  rw [coordinateGaussian, hsplit]
  exact norm_latticeGaussian_add_le ha.le _ _

theorem norm_restrict_coordinateGaussianTranslate_le
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) {a : ℝ} (ha : 0 < a)
    (K : TopologicalSpace.Compacts (ι → ℝ)) (n : ι → ℤ) :
    ‖(coordinateGaussianTranslate L b a n).restrict K‖ ≤
      Real.exp (a * ‖(coordinateBasisMap L b).restrict K‖ ^ 2) *
        ‖latticeGaussian (a / 2) (latticePoint L b n)‖ := by
  classical
  apply (ContinuousMap.norm_le _ (mul_nonneg (Real.exp_pos _).le
    (norm_nonneg _))).2
  intro x
  refine (norm_coordinateGaussianTranslate_apply_le
    L b ha x n).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ ha.le
  have hx := ContinuousMap.norm_coe_le_norm
    ((coordinateBasisMap L b).restrict K) x
  change ‖coordinateBasisMap L b (x : ι → ℝ)‖ ≤
    ‖(coordinateBasisMap L b).restrict K‖ at hx
  nlinarith [norm_nonneg (coordinateBasisMap L b x),
    norm_nonneg ((coordinateBasisMap L b).restrict K)]

theorem summable_norm_restrict_coordinateGaussianTranslate
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) {a : ℝ} (ha : 0 < a)
    (K : TopologicalSpace.Compacts (ι → ℝ)) :
    Summable (fun n : ι → ℤ ↦
      ‖(coordinateGaussianTranslate L b a n).restrict K‖) := by
  classical
  let C := Real.exp
    (a * ‖(coordinateBasisMap L b).restrict K‖ ^ 2)
  have hbase := summable_norm_latticeGaussian_latticePoint
    L b (half_pos ha)
  apply (hbase.mul_left C).of_norm_bounded
  intro n
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact norm_restrict_coordinateGaussianTranslate_le L b ha K n

private theorem summable_coordinateGaussianTranslate
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) {a : ℝ} (ha : 0 < a) :
    Summable (coordinateGaussianTranslate L b a) := by
  classical
  apply ContinuousMap.summable_of_locally_summable_norm
  intro K
  exact summable_norm_restrict_coordinateGaussianTranslate L b ha K

theorem continuous_intPeriodization_coordinateGaussian
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) {a : ℝ} (ha : 0 < a) :
    Continuous (intPeriodization (coordinateGaussian L b a)) := by
  classical
  let F := coordinateGaussianTranslate L b a
  have hF : Summable F :=
    summable_coordinateGaussianTranslate L b ha
  have hcontinuous : Continuous fun x : ι → ℝ ↦ (∑' n, F n) x :=
    (∑' n, F n).continuous
  have heval (x : ι → ℝ) :
      (∑' n, F n) x =
        intPeriodization (coordinateGaussian L b a) x := by
    calc
      (∑' n, F n) x = ∑' n, (F n) x :=
        (ContinuousMap.tsum_apply hF x).symm
      _ = intPeriodization (coordinateGaussian L b a) x := rfl
  simp_all

noncomputable def gaussianTorusPeriodization
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) (a : ℝ) (ha : 0 < a) :
    C(UnitAddTorus ι, ℂ) :=
  torusPeriodization (coordinateGaussian L b a)
    (continuous_intPeriodization_coordinateGaussian L b ha)

theorem gaussianTorusPeriodization_zero
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) {a : ℝ} (ha : 0 < a) :
    gaussianTorusPeriodization L b a ha 0 = latticeTheta L a := by
  classical
  rw [show (0 : UnitAddTorus ι) =
      torusQuotientMap (0 : ι → ℝ) by rfl]
  rw [gaussianTorusPeriodization,
    torusPeriodization_apply_quotient]
  unfold intPeriodization coordinateGaussian
  simp_rw [zero_add,
    ofZLatticeBasis_equivFun_symm_intCast]
  exact (latticeTheta_eq_tsum_coordinates L b a).symm

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Module Submodule MeasureTheory Set

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def coordinateIntLattice : Submodule ℤ (ι → ℝ) :=
  span ℤ (Set.range (Pi.basisFun ℝ ι))

noncomputable def coordinateIntBasis :
    Basis ι ℤ (coordinateIntLattice (ι := ι)) :=
  (Pi.basisFun ℝ ι).restrictScalars ℤ

noncomputable def coordinateIntPoint (n : ι → ℤ) :
    coordinateIntLattice (ι := ι) :=
  (coordinateIntBasis (ι := ι)).equivFun.symm n

omit [DecidableEq ι] in
@[simp]
theorem coordinateIntPoint_apply (n : ι → ℤ) (i : ι) :
    (coordinateIntPoint n : ι → ℝ) i = n i := by
  classical
  rw [coordinateIntPoint, Basis.equivFun_symm_apply]
  change (coordinateIntLattice (ι := ι)).subtype
    (∑ j, n j • coordinateIntBasis j) i = _
  rw [map_sum]
  simp_rw [map_zsmul]
  rw [Finset.sum_apply]
  have hb (j : ι) :
      (coordinateIntLattice (ι := ι)).subtype
        (coordinateIntBasis j) =
          Pi.basisFun ℝ ι j :=
    Basis.restrictScalars_apply ℤ (Pi.basisFun ℝ ι) j
  simp_rw [hb]
  simp only [Pi.basisFun_apply, Pi.smul_apply, zsmul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · simp_all
  · simp

omit [DecidableEq ι] in
theorem pi_Ioc_ae_eq_pi_Ico :
    ({x : ι → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) 1} : Set (ι → ℝ)) =ᵐ[volume]
      {x : ι → ℝ | ∀ i, x i ∈ Ico (0 : ℝ) 1} := by
  have hioc :
      ({x : ι → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) 1} : Set (ι → ℝ)) =
        Set.pi Set.univ fun _ : ι ↦ Ioc (0 : ℝ) 1 := by grind
  have hico :
      ({x : ι → ℝ | ∀ i, x i ∈ Ico (0 : ℝ) 1} : Set (ι → ℝ)) =
        Set.pi Set.univ fun _ : ι ↦ Ico (0 : ℝ) 1 := by
    ext
    simp
  rw [hioc, hico, MeasureTheory.volume_pi]
  exact (Measure.pi_Ioc_ae_eq_pi_Icc.trans
    Measure.pi_Ico_ae_eq_pi_Icc.symm)

omit [DecidableEq ι] in
theorem integral_eq_tsum_integral_pi_Ico
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (f : (ι → ℝ) → A) (hf : Integrable f) :
    ∫ x, f x =
      ∑' n : ι → ℤ,
        ∫ x in {x : ι → ℝ | ∀ i, x i ∈ Ico 0 1},
          f ((fun i ↦ (n i : ℝ)) + x) := by
  classical
  let : VAddInvariantMeasure
      (span ℤ (Set.range (Pi.basisFun ℝ ι))) (ι → ℝ) volume :=
    ⟨fun c s _ ↦ measure_preimage_add volume (c : ι → ℝ) s⟩
  have hfund :=
    (ZSpan.isAddFundamentalDomain
      (Pi.basisFun ℝ ι) volume).integral_eq_tsum'' f hf
  rw [ZSpan.fundamentalDomain_pi_basisFun] at hfund
  have hset :
      (Set.pi Set.univ fun _ : ι ↦ Ico (0 : ℝ) 1) =
        {x : ι → ℝ | ∀ i, x i ∈ Ico 0 1} := by grind
  rw [hset] at hfund
  have hvadd
      (z : span ℤ (Set.range (Pi.basisFun ℝ ι)))
      (x : ι → ℝ) :
      z +ᵥ x = (z : ι → ℝ) + x := rfl
  simp_rw [hvadd] at hfund
  calc
    ∫ x, f x =
        ∑' z : coordinateIntLattice (ι := ι),
          ∫ x in {x : ι → ℝ | ∀ i, x i ∈ Ico 0 1},
            f ((z : ι → ℝ) + x) := by
      simpa [coordinateIntLattice] using hfund
    _ = ∑' n : ι → ℤ,
          ∫ x in {x : ι → ℝ | ∀ i, x i ∈ Ico 0 1},
            f ((coordinateIntPoint n : ι → ℝ) + x) := by
      exact (Equiv.tsum_eq
        (coordinateIntBasis (ι := ι)).equivFun.toEquiv.symm _).symm
    _ = _ := by
      apply tsum_congr
      intro n
      congr 1
      funext x
      congr 2
      funext i
      simp

omit [DecidableEq ι] in
theorem integral_eq_tsum_integral_pi_Ioc
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (f : (ι → ℝ) → A) (hf : Integrable f) :
    ∫ x, f x =
      ∑' n : ι → ℤ,
        ∫ x in {x : ι → ℝ | ∀ i, x i ∈ Ioc 0 1},
          f ((fun i ↦ (n i : ℝ)) + x) := by
  classical
  rw [integral_eq_tsum_integral_pi_Ico f hf]
  apply tsum_congr
  intro n
  exact setIntegral_congr_set pi_Ioc_ae_eq_pi_Ico.symm

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Module MeasureTheory Set

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable {E : Type*} [NormedAddCommGroup E] {ι : Type*} [Fintype ι]

noncomputable def coordinateFourierCharacter
    (n : ι → ℤ) (x : ι → ℝ) : ℂ :=
  UnitAddTorus.mFourier (-n) (torusQuotientMap x)

private theorem continuous_coordinateFourierCharacter (n : ι → ℤ) :
    Continuous (coordinateFourierCharacter n) := by
  unfold coordinateFourierCharacter
  exact (UnitAddTorus.mFourier (-n)).continuous.comp
    (continuous_pi fun i ↦
      continuous_quotient_mk'.comp (continuous_apply i))

theorem measurableSet_pi_Ioc {κ : Type*} [Finite κ] :
    MeasurableSet {x : κ → ℝ | ∀ i, x i ∈ Ioc 0 1} := by
  let := Fintype.ofFinite κ
  rw [ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  have hi : Measurable (fun x : κ → ℝ ↦ x i) := measurable_pi_apply i
  exact measurableSet_Ioc.preimage hi

@[simp]
theorem norm_coordinateFourierCharacter
    (n : ι → ℤ) (x : ι → ℝ) :
    ‖coordinateFourierCharacter n x‖ = 1 :=
  norm_mFourier_torusQuotientMap (-n) x

noncomputable def coordinateFourierGaussian
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) (a : ℝ) (n : ι → ℤ) (x : ι → ℝ) : ℂ :=
  coordinateFourierCharacter n x * coordinateGaussian L b a x

noncomputable def coordinateFourierGaussianTranslate
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) (a : ℝ) (n k : ι → ℤ)
    (x : ι → ℝ) : ℂ :=
  coordinateFourierCharacter n x * coordinateGaussianTranslate L b a k x

theorem continuous_coordinateFourierGaussianTranslate
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) (a : ℝ) (n k : ι → ℤ) :
    Continuous (coordinateFourierGaussianTranslate L b a n k) := by
  classical
  exact (continuous_coordinateFourierCharacter n).mul
    (coordinateGaussianTranslate L b a k).continuous

private theorem coordinateFourierCharacter_add_intPi
    (n k : ι → ℤ) (x : ι → ℝ) :
    coordinateFourierCharacter n ((fun i ↦ (k i : ℝ)) + x) =
      coordinateFourierCharacter n x := by
  unfold coordinateFourierCharacter
  congr 1
  rw [add_comm]
  exact torusQuotientMap_add_intPi x k

theorem coordinateFourierGaussian_add_intPi
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) (a : ℝ) (n k : ι → ℤ) (x : ι → ℝ) :
    coordinateFourierGaussian L b a n
        ((fun i ↦ (k i : ℝ)) + x) =
      coordinateFourierGaussianTranslate L b a n k x := by
  classical
  rw [coordinateFourierGaussian,
    coordinateFourierGaussianTranslate,
    coordinateFourierCharacter_add_intPi]
  congr 1
  exact congrArg (coordinateGaussian L b a) (add_comm _ _)

theorem summable_integral_norm_coordinateFourierGaussianTranslate
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) {a : ℝ} (ha : 0 < a) (n : ι → ℤ) :
    Summable (fun k : ι → ℤ ↦
      ∫ x in {x : ι → ℝ | ∀ i, x i ∈ Ioc 0 1},
        ‖coordinateFourierGaussianTranslate L b a n k x‖) := by
  classical
  let S : Set (ι → ℝ) := {x | ∀ i, x i ∈ Ioc 0 1}
  let K : TopologicalSpace.Compacts (ι → ℝ) :=
    ⟨Icc (0 : ι → ℝ) 1, isCompact_Icc⟩
  have hSK : S ⊆ K := by
    intro x hx
    exact ⟨fun i ↦ (hx i).1.le, fun i ↦ (hx i).2⟩
  have hS : MeasurableSet S := by
    dsimp [S]
    exact measurableSet_pi_Ioc
  have hKsum :=
    summable_norm_restrict_coordinateGaussianTranslate L b ha K
  have hmeasure : volume S < (⊤ : ENNReal) :=
    lt_of_le_of_lt (measure_mono hSK) K.2.measure_lt_top
  have hbound (k : ι → ℤ) :
      ∫ x in S,
          ‖coordinateFourierGaussianTranslate L b a n k x‖ ≤
        volume.real S *
          ‖(coordinateGaussianTranslate L b a k).restrict K‖ := by
    have hInt :
        IntegrableOn
          (fun x ↦ ‖coordinateFourierGaussianTranslate L b a n k x‖)
          S := by
      exact ((continuous_coordinateFourierGaussianTranslate
        L b a n k).norm.integrableOn_Icc).mono_set hSK
    have hConst :
        IntegrableOn (fun _ : ι → ℝ ↦
          ‖(coordinateGaussianTranslate L b a k).restrict K‖) S :=
      integrableOn_const (ne_of_lt hmeasure)
    calc
      ∫ x in S,
          ‖coordinateFourierGaussianTranslate L b a n k x‖ ≤
          ∫ _x in S,
            ‖(coordinateGaussianTranslate L b a k).restrict K‖ := by
        apply integral_mono_ae hInt hConst
        filter_upwards [ae_restrict_mem hS] with x hx
        rw [coordinateFourierGaussianTranslate, norm_mul,
          norm_coordinateFourierCharacter, one_mul]
        exact ContinuousMap.norm_coe_le_norm
          ((coordinateGaussianTranslate L b a k).restrict K) ⟨x, hSK hx⟩
      _ = volume.real S *
          ‖(coordinateGaussianTranslate L b a k).restrict K‖ := by simp
  apply Summable.of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hbound
  exact hKsum.mul_left (volume.real S)

theorem integral_tsum_coordinateFourierGaussianTranslate
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) {a : ℝ} (ha : 0 < a) (n : ι → ℤ) :
    ∫ x in {x : ι → ℝ | ∀ i, x i ∈ Ioc 0 1},
        ∑' k : ι → ℤ,
          coordinateFourierGaussianTranslate L b a n k x =
      ∑' k : ι → ℤ,
        ∫ x in {x : ι → ℝ | ∀ i, x i ∈ Ioc 0 1},
          coordinateFourierGaussianTranslate L b a n k x := by
  classical
  symm
  apply integral_tsum_of_summable_integral_norm
  · intro k
    let S : Set (ι → ℝ) := {x | ∀ i, x i ∈ Ioc 0 1}
    let K : Set (ι → ℝ) := Icc 0 1
    have hSK : S ⊆ K := fun x hx ↦
      ⟨fun i ↦ (hx i).1.le, fun i ↦ (hx i).2⟩
    exact ((continuous_coordinateFourierGaussianTranslate
      L b a n k).integrableOn_Icc).mono_set hSK
  · exact summable_integral_norm_coordinateFourierGaussianTranslate
      L b ha n

theorem mFourierCoeff_gaussianTorusPeriodization
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) {a : ℝ} (ha : 0 < a) (n : ι → ℤ)
    (hint : Integrable (coordinateFourierGaussian L b a n)) :
    UnitAddTorus.mFourierCoeff
        (gaussianTorusPeriodization L b a ha) n =
      ∫ x, coordinateFourierGaussian L b a n x := by
  classical
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ n 0]
  simp only [Pi.zero_apply, zero_add]
  have hpoint (x : ι → ℝ) :
      UnitAddTorus.mFourier (-n) (torusQuotientMap x) •
          gaussianTorusPeriodization L b a ha
            (torusQuotientMap x) =
        ∑' k : ι → ℤ,
          coordinateFourierGaussianTranslate L b a n k x := by
    rw [gaussianTorusPeriodization,
      torusPeriodization_apply_quotient]
    unfold intPeriodization coordinateFourierGaussianTranslate
      coordinateFourierCharacter
    rw [smul_eq_mul, tsum_mul_left]
    rfl
  change
    (∫ x in {x : ι → ℝ | ∀ i, x i ∈ Ioc 0 1},
      UnitAddTorus.mFourier (-n) (torusQuotientMap x) •
        gaussianTorusPeriodization L b a ha (torusQuotientMap x)) =
      ∫ x, coordinateFourierGaussian L b a n x
  simp_rw [hpoint]
  rw [integral_tsum_coordinateFourierGaussianTranslate L b ha n]
  rw [integral_eq_tsum_integral_pi_Ioc
    (coordinateFourierGaussian L b a n) hint]
  apply tsum_congr
  intro k
  apply setIntegral_congr_fun measurableSet_pi_Ioc
  intro x hx
  exact (coordinateFourierGaussian_add_intPi L b a n k x).symm

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Module MeasureTheory

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem map_ofZLatticeBasis_equivFun_symm_volume
    (b : Basis ι ℤ L) :
    Measure.map (b.ofZLatticeBasis ℝ L).equivFun.symm volume =
      (b.ofZLatticeBasis ℝ L).addHaar := by
  classical
  let e : (ι → ℝ) ≃L[ℝ] E :=
    LinearEquiv.toContinuousLinearEquiv
      (b.ofZLatticeBasis ℝ L).equivFun.symm
  have hcoord : (Pi.basisFun ℝ ι).addHaar =
      (volume : Measure (ι → ℝ)) := by
    rw [Basis.addHaar_def, Basis.parallelepiped_basisFun,
      addHaarMeasure_eq_volume_pi]
  rw [← hcoord]
  change Measure.map e (Pi.basisFun ℝ ι).addHaar =
    (b.ofZLatticeBasis ℝ L).addHaar
  rw [Basis.map_addHaar (Pi.basisFun ℝ ι) e]
  congr 1
  ext i
  simp [e]

omit [DecidableEq ι] in
theorem covolume_eq_volumeReal_parallelepiped
    (b : Basis ι ℤ L) :
    ZLattice.covolume L =
      volume.real
        ((b.ofZLatticeBasis ℝ L).parallelepiped : Set E) := by
  classical
  rw [ZLattice.covolume_eq_det_mul_measureReal L volume b
    (b.ofZLatticeBasis ℝ L)]
  have hfun :
      ((fun x : L ↦ (x : E)) ∘ b) =
        (b.ofZLatticeBasis ℝ L : ι → E) := by
    funext i
    simp
  rw [hfun, Basis.det_self, abs_one, one_mul]
  exact measureReal_congr
    (ZSpan.fundamentalDomain_ae_parallelepiped
      (b.ofZLatticeBasis ℝ L) volume)

omit [DecidableEq ι] in
theorem volume_parallelepiped_ofZLatticeBasis
    (b : Basis ι ℤ L) :
    volume ((b.ofZLatticeBasis ℝ L).parallelepiped : Set E) =
      ENNReal.ofReal (ZLattice.covolume L) := by
  classical
  have hfinite :
      volume ((b.ofZLatticeBasis ℝ L).parallelepiped : Set E) < ⊤ :=
    (b.ofZLatticeBasis ℝ L).parallelepiped.isCompact.measure_lt_top
  rw [covolume_eq_volumeReal_parallelepiped L b]
  exact (ENNReal.ofReal_toReal hfinite.ne).symm

omit [DecidableEq ι] in
theorem addHaar_ofZLatticeBasis_eq_inv_covolume_smul_volume
    (b : Basis ι ℤ L) :
    (b.ofZLatticeBasis ℝ L).addHaar =
      (Real.toNNReal (ZLattice.covolume L))⁻¹ • volume := by
  classical
  rw [Basis.addHaar_eq_iff]
  rw [Measure.smul_apply,
    volume_parallelepiped_ofZLatticeBasis L b]
  have hc : Real.toNNReal (ZLattice.covolume L) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]
    exact not_le_of_gt (ZLattice.covolume_pos L)
  change
    (↑((Real.toNNReal (ZLattice.covolume L))⁻¹) : ENNReal) *
        ENNReal.ofReal (ZLattice.covolume L) = 1
  rw [ENNReal.coe_inv hc, ENNReal.ofNNReal_toNNReal]
  exact ENNReal.inv_mul_cancel
    (ENNReal.ofReal_ne_zero_iff.mpr (ZLattice.covolume_pos L))
    ENNReal.ofReal_ne_top

omit [DecidableEq ι] in
theorem integral_comp_ofZLatticeBasis_equivFun_symm
    (b : Basis ι ℤ L) (f : E → ℂ) :
    (∫ x : ι → ℝ,
        f ((b.ofZLatticeBasis ℝ L).equivFun.symm x)) =
      (Real.toNNReal (ZLattice.covolume L))⁻¹ •
        ∫ y : E, f y := by
  classical
  let e : (ι → ℝ) ≃ᵐ E :=
    (LinearEquiv.toContinuousLinearEquiv
      (b.ofZLatticeBasis ℝ L).equivFun.symm).toHomeomorph.toMeasurableEquiv
  change (∫ x : ι → ℝ, f (e x)) = _
  rw [← integral_map_equiv (μ := volume) e f]
  change (∫ y : E, f y ∂Measure.map
    (b.ofZLatticeBasis ℝ L).equivFun.symm volume) = _
  rw [map_ofZLatticeBasis_equivFun_symm_volume L b,
    addHaar_ofZLatticeBasis_eq_inv_covolume_smul_volume L b,
    integral_smul_nnreal_measure]

omit [DecidableEq ι] in
theorem integrable_comp_ofZLatticeBasis_equivFun_symm
    (b : Basis ι ℤ L) {f : E → ℂ} (hf : Integrable f) :
    Integrable
      (fun x : ι → ℝ ↦
        f ((b.ofZLatticeBasis ℝ L).equivFun.symm x)) := by
  classical
  let e : (ι → ℝ) ≃ᵐ E :=
    (LinearEquiv.toContinuousLinearEquiv
      (b.ofZLatticeBasis ℝ L).equivFun.symm).toHomeomorph.toMeasurableEquiv
  change Integrable (f ∘ e)
  rw [← integrable_map_equiv e f]
  change Integrable f (Measure.map
    (b.ofZLatticeBasis ℝ L).equivFun.symm volume)
  rw [
    map_ofZLatticeBasis_equivFun_symm_volume L b,
    addHaar_ofZLatticeBasis_eq_inv_covolume_smul_volume L b]
  exact hf.smul_measure_nnreal

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Module MeasureTheory
open scoped RealInnerProductSpace

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable {E : Type*} [NormedAddCommGroup E] {ι : Type*} [Fintype ι]

noncomputable def ambientFourierGaussian [InnerProductSpace ℝ E]
    (a : ℝ) (w y : E) : ℂ :=
  Complex.exp
    (-(a : ℂ) * (‖y‖ : ℂ) ^ 2 +
      (-2 * (Real.pi : ℂ) * Complex.I) * (inner ℝ w y : ℂ))

theorem integrable_ambientFourierGaussian
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {a : ℝ} (ha : 0 < a) (w : E) :
    Integrable (ambientFourierGaussian a w) := by
  have h :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (b := (a : ℂ)) (by simp_all) (-2 * (Real.pi : ℂ) * Complex.I) w
  convert h using 1 with y
  unfold ambientFourierGaussian
  simp

theorem coordinateFourierGaussian_eq_ambient
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] [DecidableEq ι]
    (b : Basis ι ℤ L) (a : ℝ) (n : ι → ℤ) (x : ι → ℝ) :
    coordinateFourierGaussian L b a n x =
      ambientFourierGaussian a (dualLatticePoint L b n)
        ((b.ofZLatticeBasis ℝ L).equivFun.symm x) := by
  rw [coordinateFourierGaussian, coordinateFourierCharacter,
    mFourier_neg_torusQuotientMap]
  unfold coordinateGaussian latticeGaussian ambientFourierGaussian
  rw [← Complex.exp_add]
  rw [inner_dualLatticePoint_ofZLatticeBasis_equivFun_symm L b n x]
  push_cast
  ring_nf

theorem integrable_coordinateFourierGaussian
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) {a : ℝ} (ha : 0 < a) (n : ι → ℤ) :
    Integrable (coordinateFourierGaussian L b a n) := by
  classical
  have h := integrable_comp_ofZLatticeBasis_equivFun_symm L b
    (integrable_ambientFourierGaussian
      (E := E) ha (dualLatticePoint L b n))
  apply h.congr
  filter_upwards with x
  exact (coordinateFourierGaussian_eq_ambient L b a n x).symm

theorem integral_ambientFourierGaussian
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {a : ℝ} (ha : 0 < a) (w : E) :
    (∫ y : E, ambientFourierGaussian a w y) =
      ((Real.pi : ℂ) / a) ^
          (Module.finrank ℝ E / 2 : ℂ) *
        Complex.exp
          (-(Real.pi : ℂ) ^ 2 * (‖w‖ : ℂ) ^ 2 / a) := by
  rw [← fourier_gaussian_innerProductSpace (b := (a : ℂ))
    (by simp_all) w]
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with y
  unfold ambientFourierGaussian
  rw [smul_eq_mul, ← Complex.exp_add]
  push_cast
  rw [real_inner_comm y w]
  ring_nf

theorem mFourierCoeff_gaussianTorusPeriodization_eq
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] [DecidableEq ι]
    (b : Basis ι ℤ L) {a : ℝ} (ha : 0 < a) (n : ι → ℤ) :
    UnitAddTorus.mFourierCoeff
        (gaussianTorusPeriodization L b a ha) n =
      (Real.toNNReal (ZLattice.covolume L))⁻¹ •
        (((Real.pi : ℂ) / a) ^
            (Module.finrank ℝ E / 2 : ℂ) *
          Complex.exp
            (-(Real.pi : ℂ) ^ 2 *
              (‖dualLatticePoint L b n‖ : ℂ) ^ 2 / a)) := by
  rw [mFourierCoeff_gaussianTorusPeriodization L b ha n
    (integrable_coordinateFourierGaussian L b ha n)]
  simp_rw [coordinateFourierGaussian_eq_ambient L b a n]
  rw [integral_comp_ofZLatticeBasis_equivFun_symm L b,
    integral_ambientFourierGaussian ha]

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Module MeasureTheory

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable {E : Type*} [NormedAddCommGroup E] {ι : Type*}

theorem exp_fourierGaussian_eq_latticeGaussian
    {a : ℝ} (_ha : 0 < a) (w : E) :
    Complex.exp
        (-(Real.pi : ℂ) ^ 2 * (‖w‖ : ℂ) ^ 2 / a) =
      latticeGaussian (Real.pi ^ 2 / a) w := by
  unfold latticeGaussian
  push_cast
  grind

theorem summable_mFourierCoeff_gaussianTorusPeriodization
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] [Fintype ι]
    (b : Basis ι ℤ L) {a : ℝ} (ha : 0 < a) :
    Summable
      (UnitAddTorus.mFourierCoeff
        (gaussianTorusPeriodization L b a ha)) := by
  classical
  have hp : 0 < Real.pi ^ 2 / a := div_pos (sq_pos_of_pos Real.pi_pos) ha
  have hdual :
      Summable (fun n : ι → ℤ ↦
        latticeGaussian (Real.pi ^ 2 / a)
          (dualLatticePoint L b n)) := by
    have hs := (Equiv.summable_iff
      (e := (dualLatticeBasis L b).equivFun.toEquiv.symm)).mpr
        (summable_latticeGaussian (dualLattice L) hp)
    simpa [Function.comp_def, dualLatticePoint] using hs
  let C : ℂ :=
    (Real.toNNReal (ZLattice.covolume L))⁻¹ •
      (((Real.pi : ℂ) / a) ^
        (Module.finrank ℝ E / 2 : ℂ))
  have hscaled : Summable (fun n : ι → ℤ ↦
      C * latticeGaussian (Real.pi ^ 2 / a)
        (dualLatticePoint L b n)) :=
    hdual.mul_left C
  apply hscaled.congr
  intro n
  rw [mFourierCoeff_gaussianTorusPeriodization_eq L b ha n,
    exp_fourierGaussian_eq_latticeGaussian ha]
  dsimp [C]
  simp

theorem latticeGaussian_poissonSummation_of_basis
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] [Finite ι]
    (b : Basis ι ℤ L) {a : ℝ} (ha : 0 < a) :
    latticeTheta L a =
      (Real.toNNReal (ZLattice.covolume L))⁻¹ •
        (((Real.pi : ℂ) / a) ^
            (Module.finrank ℝ E / 2 : ℂ) *
          dualLatticeTheta L (Real.pi ^ 2 / a)) := by
  classical
  let := Fintype.ofFinite ι
  have hsummable :=
    summable_mFourierCoeff_gaussianTorusPeriodization L b ha
  have hseries :=
    UnitAddTorus.hasSum_mFourier_series_apply_of_summable
      hsummable (0 : UnitAddTorus ι)
  have hsum :
      (∑' n : ι → ℤ,
          UnitAddTorus.mFourierCoeff
            (gaussianTorusPeriodization L b a ha) n) =
        gaussianTorusPeriodization L b a ha 0 := by
    rw [← hseries.tsum_eq]
    apply tsum_congr
    intro n
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk,
      Pi.zero_apply, fourier_eval_zero, Finset.prod_const_one,
      smul_eq_mul, mul_one]
  rw [← gaussianTorusPeriodization_zero L b ha, ← hsum]
  simp_rw [mFourierCoeff_gaussianTorusPeriodization_eq L b ha,
    exp_fourierGaussian_eq_latticeGaussian ha]
  have hp : 0 < Real.pi ^ 2 / a := div_pos (sq_pos_of_pos Real.pi_pos) ha
  have hdual :
      Summable (fun n : ι → ℤ ↦
        latticeGaussian (Real.pi ^ 2 / a)
          (dualLatticePoint L b n)) := by
    have hs := (Equiv.summable_iff
      (e := (dualLatticeBasis L b).equivFun.toEquiv.symm)).mpr
        (summable_latticeGaussian (dualLattice L) hp)
    simpa [Function.comp_def, dualLatticePoint] using hs
  have hinner := hdual.mul_left
    (((Real.pi : ℂ) / a) ^
      (Module.finrank ℝ E / 2 : ℂ))
  let c : NNReal :=
    (Real.toNNReal (ZLattice.covolume L volume))⁻¹
  change
    (∑' n : ι → ℤ,
      c • (((Real.pi : ℂ) / a) ^
        (Module.finrank ℝ E / 2 : ℂ) *
        latticeGaussian (Real.pi ^ 2 / a)
          (dualLatticePoint L b n))) =
      c • (((Real.pi : ℂ) / a) ^
        (Module.finrank ℝ E / 2 : ℂ) *
        dualLatticeTheta L (Real.pi ^ 2 / a))
  rw [hinner.tsum_const_smul c]
  rw [tsum_mul_left]
  rw [← dualLatticeTheta_eq_tsum_coordinates L b]

theorem latticeGaussian_poissonSummation
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {a : ℝ} (ha : 0 < a) :
    latticeTheta L a =
      (Real.toNNReal (ZLattice.covolume L))⁻¹ •
        (((Real.pi : ℂ) / a) ^
            (Module.finrank ℝ E / 2 : ℂ) *
          dualLatticeTheta L (Real.pi ^ 2 / a)) := by
  let b := Free.chooseBasis ℤ L
  exact latticeGaussian_poissonSummation_of_basis L b ha

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

end
end

/- Upstream module DedekindZetaZeroFree.Arithmetic.Ideals.TraceDualIdeal -/
section

/-
Mechanical port of `LeanPool/Odlyzko/Theta/TraceDualIdeal.lean` from
https://github.com/LeanPool/lean-pool at commit
`68aa6ee63d20ad76bcc15f595adfc72949991f06` (Lean 4.35.0-rc3), adapted to rc2.
The original copyright and Apache-2.0 license are retained above; the full
license is included in the repository root `LICENSE`.
Only the namespace, imports and module-visibility syntax have been changed.
-/

noncomputable section

open scoped nonZeroDivisors

open NumberField

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K : Type*) [Field K] [NumberField K]

noncomputable def traceDualIdealUnit
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  Units.mk0
    (FractionalIdeal.dual ℤ ℚ
      (I : FractionalIdeal (𝓞 K)⁰ K))
    (FractionalIdeal.dual_ne_zero ℤ ℚ (Units.ne_zero I))

@[simp]
theorem coe_traceDualIdealUnit
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (traceDualIdealUnit K I : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ
        (I : FractionalIdeal (𝓞 K)⁰ K) :=
  rfl

@[simp]
theorem traceDualIdealUnit_traceDualIdealUnit
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    traceDualIdealUnit K (traceDualIdealUnit K I) = I := by
  ext
  simp

theorem coe_traceDualIdealUnit_eq_dual_one_mul_inv
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (traceDualIdealUnit K I : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ
          (1 : FractionalIdeal (𝓞 K)⁰ K) *
        (I : FractionalIdeal (𝓞 K)⁰ K)⁻¹ := by
  rw [coe_traceDualIdealUnit,
    FractionalIdeal.dual_eq_mul_inv]

theorem absNorm_traceDualIdealUnit
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    FractionalIdeal.absNorm
        (traceDualIdealUnit K I :
          FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.absNorm
          (FractionalIdeal.dual ℤ ℚ
            (1 : FractionalIdeal (𝓞 K)⁰ K)) *
        (FractionalIdeal.absNorm
          (I : FractionalIdeal (𝓞 K)⁰ K))⁻¹ := by
  rw [coe_traceDualIdealUnit_eq_dual_one_mul_inv,
    map_mul, map_inv₀]

theorem absNorm_traceDual_one :
    FractionalIdeal.absNorm
        (FractionalIdeal.dual ℤ ℚ
          (1 : FractionalIdeal (𝓞 K)⁰ K)) =
      ((|(discr K : ℤ)| : ℚ))⁻¹ := by
  have hdifferent :=
    congrArg FractionalIdeal.absNorm
      (coeIdeal_differentIdeal ℤ ℚ K (𝓞 K))
  rw [map_inv₀, FractionalIdeal.coeIdeal_absNorm,
    NumberField.absNorm_differentIdeal K] at hdifferent
  simp_all

end DedekindZetaZeroFree.AbelianQuotient.Theta

end
end

/- Upstream module DedekindZetaZeroFree.Adeles.Lattices.TraceIdealDuality -/
section

/-
Mechanical port of `LeanPool/Odlyzko/Theta/TraceDualLattice.lean` from
https://github.com/LeanPool/lean-pool at exact commit
`68aa6ee63d20ad76bcc15f595adfc72949991f06` (Lean 4.35.0-rc3), adapted to rc2.
The original copyright and Apache-2.0 license are retained above; the full
license is included in the repository root `LICENSE`.
Changes: local imports, namespace, removal of module-visibility syntax.
-/

noncomputable section

section

open Complex NumberField NumberField.InfinitePlace
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K : Type*) [Field K] [NumberField K]

open Classical in

noncomputable def euclideanIdealLattice
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    Submodule ℤ (mixedEmbedding.euclidean.mixedSpace K) :=
  ZLattice.comap ℝ (mixedEmbedding.idealLattice K I)
    (mixedEmbedding.euclidean.toMixed K).toLinearMap

open Classical in
instance (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    DiscreteTopology (euclideanIdealLattice K I) := by
  unfold euclideanIdealLattice
  infer_instance

open Classical in
instance (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    IsZLattice ℝ (euclideanIdealLattice K I) := by
  unfold euclideanIdealLattice
  infer_instance

open Classical in
theorem covolume_euclideanIdealLattice
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ZLattice.covolume (euclideanIdealLattice K I) =
      FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) *
        (2⁻¹) ^ nrComplexPlaces K * √|discr K| := by
  rw [euclideanIdealLattice,
    ZLattice.covolume_comap (mixedEmbedding.idealLattice K I)
      MeasureTheory.volume MeasureTheory.volume
      (mixedEmbedding.euclidean.volumePreserving_toMixed K),
    mixedEmbedding.covolume_idealLattice]

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Complex NumberField NumberField.InfinitePlace
open scoped ComplexConjugate

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K : Type*) [Field K] [NumberField K]

open Classical in

noncomputable def mixedTracePairing
    (x y : mixedEmbedding.mixedSpace K) : ℝ :=
  (∑ w : {w : InfinitePlace K // IsReal w}, x.1 w * y.1 w) +
    ∑ w : {w : InfinitePlace K // IsComplex w},
      2 * (x.2 w * y.2 w).re

open Classical in
private theorem sum_embeddings_eq_sum_places (z : K) :
    (∑ φ : K →+* ℂ, φ z) =
      (∑ w : {w : InfinitePlace K // IsReal w},
          ((embedding_of_isReal w.2 z : ℝ) : ℂ)) +
        ∑ w : {w : InfinitePlace K // IsComplex w},
          (w.1.embedding z + conj (w.1.embedding z)) := by
  have hfiber (w : InfinitePlace K) :
      ∑ φ ∈ (Finset.univ.filter fun φ : K →+* ℂ ↦
        InfinitePlace.mk φ = w), φ z =
        if hw : IsReal w then
          w.embedding z
        else
          w.embedding z + conj (w.embedding z) := by
    have hmk (φ : K →+* ℂ) :
        InfinitePlace.mk φ = w ↔
          φ = w.embedding ∨
            ComplexEmbedding.conjugate φ = w.embedding := by
      constructor
      · intro h
        apply mk_eq_iff.mp
        simp_all
      · intro h
        exact (mk_eq_iff.mpr h).trans (mk_embedding w)
    by_cases hw : IsReal w
    · have hconj :
          ComplexEmbedding.conjugate w.embedding = w.embedding :=
        ComplexEmbedding.isReal_iff.mp (isReal_iff.mp hw)
      have hfilter :
          Finset.univ.filter (fun φ : K →+* ℂ ↦
            InfinitePlace.mk φ = w) =
            {w.embedding} := by
        ext φ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        rw [hmk]
        constructor
        · rintro (h | h)
          · simp_all
          · have hc := congrArg ComplexEmbedding.conjugate h
            simpa [hconj] using hc
        · simp_all
      simp_all
    · have hne :
          ComplexEmbedding.conjugate w.embedding ≠ w.embedding := by
        rwa [Ne, ← ComplexEmbedding.isReal_iff, ← isReal_iff]
      have hfilter :
          Finset.univ.filter (fun φ : K →+* ℂ ↦
            InfinitePlace.mk φ = w) =
            {w.embedding, ComplexEmbedding.conjugate w.embedding} := by
        ext φ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        rw [hmk]
        constructor
        · rintro (rfl | h)
          · simp
          · right
            have hc := congrArg ComplexEmbedding.conjugate h
            simpa using hc
        · rintro (rfl | rfl) <;> simp
      simp [hfilter, hne.symm, hw,
        ComplexEmbedding.conjugate_coe_eq]
  rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk
    (fun φ : K →+* ℂ ↦ φ z)]
  simp_rw [hfiber]
  rw [← Fintype.sum_subtype_add_sum_subtype
    (p := fun w : InfinitePlace K ↦ IsReal w)]
  apply congrArg₂
  · apply Finset.sum_congr rfl
    simp_all
  · rw [Fintype.sum_equiv
      (Equiv.subtypeEquivRight
        (fun w : InfinitePlace K ↦ not_isReal_iff_isComplex))]
    simp_all

open Classical in
theorem mixedTracePairing_mixedEmbedding (x y : K) :
    mixedTracePairing K (mixedEmbedding K x) (mixedEmbedding K y) =
      Algebra.trace ℚ K (x * y) := by
  have hemb :
      (∑ σ : K →ₐ[ℚ] ℂ, σ (x * y)) =
        ∑ φ : K →+* ℂ, φ (x * y) := by
    rw [Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ)]
    simp
  have htrace :
      ((Algebra.trace ℚ K (x * y) : ℚ) : ℂ) =
        (∑ w : {w : InfinitePlace K // IsReal w},
            ((embedding_of_isReal w.2 (x * y) : ℝ) : ℂ)) +
          ∑ w : {w : InfinitePlace K // IsComplex w},
            (w.1.embedding (x * y) +
              conj (w.1.embedding (x * y))) := by
    rw [← sum_embeddings_eq_sum_places K (x * y), ← hemb]
    exact trace_eq_sum_embeddings
      (K := ℚ) (L := K) (E := ℂ) (x := x * y)
  have hre :
      Algebra.trace ℚ K (x * y) =
        (∑ w : {w : InfinitePlace K // IsReal w},
            embedding_of_isReal w.2 (x * y)) +
          ∑ w : {w : InfinitePlace K // IsComplex w},
            (w.1.embedding (x * y) +
              conj (w.1.embedding (x * y))).re := by
    simpa only [Complex.add_re, Complex.re_sum, Complex.ofReal_re,
      Complex.ratCast_re] using congrArg Complex.re htrace
  have hreal (w : {w : InfinitePlace K // IsReal w}) :
      embedding_of_isReal w.2 (x * y) =
        embedding_of_isReal w.2 x * embedding_of_isReal w.2 y := by simp
  have hcomplex (w : {w : InfinitePlace K // IsComplex w}) :
      (w.1.embedding (x * y) + conj (w.1.embedding (x * y))).re =
        2 * (w.1.embedding x * w.1.embedding y).re := by
    rw [map_mul]
    simp only [Complex.add_re, Complex.conj_re]
    ring
  simp_rw [hreal, hcomplex] at hre
  simpa only [mixedTracePairing, mixedEmbedding.mixedEmbedding_apply_isReal,
    mixedEmbedding.mixedEmbedding_apply_isComplex] using hre.symm

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Complex NumberField NumberField.InfinitePlace
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K : Type*) [Field K] [NumberField K]

open Classical in

noncomputable def divideBySqrtTwo : ℂ ≃L[ℝ] ℂ :=
    ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℂ)
      (Units.mk0 (Real.sqrt 2)⁻¹
        (inv_ne_zero (ne_of_gt (Real.sqrt_pos.2 (by norm_num)))))

open Classical in
@[simp]
theorem divideBySqrtTwo_symm_apply (z : ℂ) :
    divideBySqrtTwo.symm z = Real.sqrt 2 • z := by
  apply divideBySqrtTwo.injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change z = ((Real.sqrt 2)⁻¹ : ℝ) • (Real.sqrt 2 • z)
  simp

open Classical in

noncomputable def unscaleComplexCoordinates :
    ({w : InfinitePlace K // IsComplex w} → ℂ) ≃L[ℝ]
      ({w : InfinitePlace K // IsComplex w} → ℂ) :=
  ContinuousLinearEquiv.piCongrRight fun _ ↦ divideBySqrtTwo

open Classical in

noncomputable def traceToMixed :
    mixedEmbedding.euclidean.mixedSpace K ≃L[ℝ]
      mixedEmbedding.mixedSpace K :=
  (mixedEmbedding.euclidean.toMixed K).trans
    ((ContinuousLinearEquiv.refl ℝ
      ({w : InfinitePlace K // IsReal w} → ℝ)).prodCongr
        (unscaleComplexCoordinates K))

open Classical in

noncomputable def traceEmbedding (x : K) :
    mixedEmbedding.euclidean.mixedSpace K :=
  (traceToMixed K).symm (mixedEmbedding K x)

open Classical in

noncomputable def traceIdealLattice
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    Submodule ℤ (mixedEmbedding.euclidean.mixedSpace K) :=
  ZLattice.comap ℝ (mixedEmbedding.idealLattice K I)
    (traceToMixed K).toLinearMap

open Classical in
instance (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    DiscreteTopology (traceIdealLattice K I) := by
  unfold traceIdealLattice
  infer_instance

open Classical in
instance (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    IsZLattice ℝ (traceIdealLattice K I) := by
  unfold traceIdealLattice
  infer_instance

open Classical in
theorem traceEmbedding_mem_traceIdealLattice
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {x : K} :
    traceEmbedding K x ∈ traceIdealLattice K I ↔
      x ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := by
  change
    traceToMixed K (traceEmbedding K x) ∈
        mixedEmbedding.idealLattice K I ↔ _
  rw [traceEmbedding, ContinuousLinearEquiv.apply_symm_apply,
    mixedEmbedding.mem_idealLattice]
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact (mixedEmbedding_injective K hxy).symm ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

open Classical in
theorem exists_traceEmbedding_eq_of_mem_traceIdealLattice
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    {v : mixedEmbedding.euclidean.mixedSpace K}
    (hv : v ∈ traceIdealLattice K I) :
    ∃ x ∈ (I : FractionalIdeal (𝓞 K)⁰ K),
      traceEmbedding K x = v := by
  change traceToMixed K v ∈ mixedEmbedding.idealLattice K I at hv
  rw [mixedEmbedding.mem_idealLattice] at hv
  obtain ⟨x, hx, hvx⟩ := hv
  refine ⟨x, hx, ?_⟩
  apply (traceToMixed K).injective
  rw [traceEmbedding, ContinuousLinearEquiv.apply_symm_apply]
  simp_all

open Classical in

noncomputable def traceConjugation :
    mixedEmbedding.euclidean.mixedSpace K ≃ₗᵢ[ℝ]
      mixedEmbedding.euclidean.mixedSpace K :=
  LinearIsometryEquiv.withLpProdCongr 2
    (LinearIsometryEquiv.refl ℝ
      (EuclideanSpace ℝ {w : InfinitePlace K // IsReal w}))
    (LinearIsometryEquiv.piLpCongrRight 2 fun _ ↦ Complex.conjLIE)

open Classical in
@[simp]
theorem traceConjugation_involutive
    (x : mixedEmbedding.euclidean.mixedSpace K) :
    traceConjugation K (traceConjugation K x) = x := by

  apply WithLp.ofLp_injective
  apply Prod.ext
  · rfl
  · apply WithLp.ofLp_injective
    funext w
    simp [traceConjugation]

open Classical in
theorem inner_traceEmbedding_traceConjugation (x y : K) :
    inner ℝ (traceEmbedding K x)
        (traceConjugation K (traceEmbedding K y)) =
      Algebra.trace ℚ K (x * y) := by
  rw [← mixedTracePairing_mixedEmbedding K x y]
  suffices
    (∑ w : {w : InfinitePlace K // IsReal w},
        embedding_of_isReal w.2 y * embedding_of_isReal w.2 x) +
      ((∑ w : {w : InfinitePlace K // IsComplex w},
          Real.sqrt 2 * (w.1.embedding y).re *
            (Real.sqrt 2 * (w.1.embedding x).re)) -
        ∑ w : {w : InfinitePlace K // IsComplex w},
          Real.sqrt 2 * (w.1.embedding y).im *
            (Real.sqrt 2 * (w.1.embedding x).im)) =
      (∑ w : {w : InfinitePlace K // IsReal w},
          embedding_of_isReal w.2 x * embedding_of_isReal w.2 y) +
        ∑ w : {w : InfinitePlace K // IsComplex w},
          2 * ((w.1.embedding x).re * (w.1.embedding y).re -
            (w.1.embedding x).im * (w.1.embedding y).im) by

    simpa [traceEmbedding, traceToMixed, unscaleComplexCoordinates,
      mixedEmbedding.euclidean.toMixed, traceConjugation, mixedTracePairing,
      WithLp.prod_inner_apply, PiLp.inner_apply,
      LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply,
      ContinuousLinearEquiv.prodCongr_symm, ContinuousLinearEquiv.prodCongr_apply,
      ContinuousLinearEquiv.piCongrRight_symm_apply,
      mixedEmbedding.mixedEmbedding_apply_isReal,
      mixedEmbedding.mixedEmbedding_apply_isComplex]
  have hmul (a b : ℝ) :
      Real.sqrt 2 * a * (Real.sqrt 2 * b) = 2 * (a * b) := by grind
  simp_rw [hmul, mul_sub, Finset.sum_sub_distrib]
  grind

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Complex Module NumberField NumberField.InfinitePlace Submodule
open scoped nonZeroDivisors RealInnerProductSpace

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K : Type*) [Field K] [NumberField K]

open Classical in

noncomputable def traceIdealRealBasis
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    Basis (Free.ChooseBasisIndex ℤ I) ℝ
      (mixedEmbedding.euclidean.mixedSpace K) :=
  (mixedEmbedding.fractionalIdealLatticeBasis K I).map
    (traceToMixed K).symm.toLinearEquiv

open Classical in
@[simp]
theorem traceIdealRealBasis_apply
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (i : Free.ChooseBasisIndex ℤ I) :
    traceIdealRealBasis K I i =
      traceEmbedding K (basisOfFractionalIdeal K I i) := by
  rw [traceIdealRealBasis, Basis.map_apply,
    mixedEmbedding.fractionalIdealLatticeBasis_apply]
  rfl

open Classical in
theorem span_traceIdealRealBasis
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    span ℤ (Set.range (traceIdealRealBasis K I)) =
      traceIdealLattice K I := by
  rw [traceIdealLattice]
  let eZ :
      mixedEmbedding.euclidean.mixedSpace K ≃ₗ[ℤ]
        mixedEmbedding.mixedSpace K :=
    (traceToMixed K).toLinearEquiv.restrictScalars ℤ
  have hrange :
      Set.range (traceIdealRealBasis K I) =
        eZ.symm '' Set.range
          (mixedEmbedding.fractionalIdealLatticeBasis K I) := by
    ext x
    simp [eZ, traceIdealRealBasis]
  calc
    span ℤ (Set.range (traceIdealRealBasis K I)) =
        (span ℤ
          (Set.range (mixedEmbedding.fractionalIdealLatticeBasis K I))).map
            eZ.symm.toLinearMap := by simp_all
    _ = (mixedEmbedding.idealLattice K I).map
          eZ.symm.toLinearMap := by
      rw [mixedEmbedding.span_idealLatticeBasis]
    _ = ZLattice.comap ℝ (mixedEmbedding.idealLattice K I)
          (traceToMixed K).toLinearMap := by
      change (mixedEmbedding.idealLattice K I).map eZ.symm.toLinearMap =
        (mixedEmbedding.idealLattice K I).comap eZ.toLinearMap
      exact Submodule.map_equiv_eq_comap_symm eZ.symm _

open Classical in
theorem innerDualBasis_traceIdealRealBasis_apply
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (i : Free.ChooseBasisIndex ℤ I) :
    LinearMap.BilinForm.dualBasis
        (innerₗ (mixedEmbedding.euclidean.mixedSpace K))
        innerBilin_nondegenerate (traceIdealRealBasis K I) i =
      traceConjugation K
        (traceEmbedding K
          ((basisOfFractionalIdeal K I).traceDual i)) := by
  have h :
      LinearMap.BilinForm.dualBasis
          (innerₗ (mixedEmbedding.euclidean.mixedSpace K))
          innerBilin_nondegenerate (traceIdealRealBasis K I) =
        fun i ↦ traceConjugation K
          (traceEmbedding K
            ((basisOfFractionalIdeal K I).traceDual i)) := by
    rw [LinearMap.BilinForm.dualBasis_eq_iff]
    intro a b
    rw [traceIdealRealBasis_apply]
    change inner ℝ
      (traceConjugation K
        (traceEmbedding K
          ((basisOfFractionalIdeal K I).traceDual a)))
      (traceEmbedding K (basisOfFractionalIdeal K I b)) = _
    rw [real_inner_comm,
      inner_traceEmbedding_traceConjugation K]
    rw [Module.Basis.trace_mul_traceDual]
    split_ifs <;> norm_num
  exact congrFun h i

open Classical in
theorem span_traceDual_basisOfFractionalIdeal
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    span ℤ (Set.range
        (basisOfFractionalIdeal K I).traceDual) =
      ((traceDualIdealUnit K I :
          FractionalIdeal (𝓞 K)⁰ K) :
        Submodule (𝓞 K) K).restrictScalars ℤ := by
  rw [coe_traceDualIdealUnit,
    FractionalIdeal.coe_dual (A := ℤ) (K := ℚ)
      (Units.ne_zero I)]
  symm
  apply Submodule.traceDual_span_of_basis ℤ
  ext x
  exact (mem_span_basisOfFractionalIdeal K).symm

open Classical in

noncomputable def traceEmbeddingIntLinearMap :
    K →ₗ[ℤ] mixedEmbedding.euclidean.mixedSpace K :=
  ((traceToMixed K).symm.toLinearEquiv.toLinearMap.restrictScalars ℤ).comp
    (mixedEmbedding K).toIntAlgHom.toLinearMap

open Classical in
@[simp]
theorem traceEmbeddingIntLinearMap_apply (x : K) :
    traceEmbeddingIntLinearMap K x = traceEmbedding K x :=
  rfl

open Classical in

noncomputable def conjugateTraceIdealLattice
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    Submodule ℤ (mixedEmbedding.euclidean.mixedSpace K) :=
  (traceIdealLattice K I).map
    ((traceConjugation K).toLinearEquiv.restrictScalars ℤ).toLinearMap

open Classical in
theorem map_traceEmbeddingIntLinearMap_fractionalIdeal
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ((I : Submodule (𝓞 K) K).restrictScalars ℤ).map
        (traceEmbeddingIntLinearMap K) =
      traceIdealLattice K I := by
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (traceEmbedding_mem_traceIdealLattice K I).2 hx
  · intro hv
    obtain ⟨x, hx, hxv⟩ :=
      exists_traceEmbedding_eq_of_mem_traceIdealLattice K I hv
    exact ⟨x, hx, by simpa using hxv⟩

open Classical in
theorem span_conjugate_traceDual_basisOfFractionalIdeal
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    span ℤ (Set.range fun i : Free.ChooseBasisIndex ℤ I ↦
        traceConjugation K
          (traceEmbedding K
            ((basisOfFractionalIdeal K I).traceDual i))) =
      conjugateTraceIdealLattice K (traceDualIdealUnit K I) := by
  let cZ :
      mixedEmbedding.euclidean.mixedSpace K ≃ₗ[ℤ]
      mixedEmbedding.euclidean.mixedSpace K :=
    (traceConjugation K).toLinearEquiv.restrictScalars ℤ
  have hrange :
      Set.range (fun i : Free.ChooseBasisIndex ℤ I ↦
        traceConjugation K
          (traceEmbedding K
            ((basisOfFractionalIdeal K I).traceDual i))) =
        (cZ.toLinearMap.comp (traceEmbeddingIntLinearMap K)) ''
          Set.range (basisOfFractionalIdeal K I).traceDual := by
    ext x
    simp [cZ]
  calc
    span ℤ (Set.range fun i : Free.ChooseBasisIndex ℤ I ↦
        traceConjugation K
          (traceEmbedding K
            ((basisOfFractionalIdeal K I).traceDual i))) =
        (span ℤ (Set.range
          (basisOfFractionalIdeal K I).traceDual)).map
            (cZ.toLinearMap.comp (traceEmbeddingIntLinearMap K)) := by
      rw [hrange, Submodule.map_span]
    _ = (((traceDualIdealUnit K I :
          FractionalIdeal (𝓞 K)⁰ K) :
        Submodule (𝓞 K) K).restrictScalars ℤ).map
            (cZ.toLinearMap.comp (traceEmbeddingIntLinearMap K)) := by
      rw [span_traceDual_basisOfFractionalIdeal]
    _ = conjugateTraceIdealLattice K (traceDualIdealUnit K I) := by
      rw [Submodule.map_comp, map_traceEmbeddingIntLinearMap_fractionalIdeal]
      rfl

open Classical in
theorem dualLattice_traceIdealLattice
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    dualLattice (traceIdealLattice K I) =
      conjugateTraceIdealLattice K (traceDualIdealUnit K I) := by
  rw [dualLattice, ← span_traceIdealRealBasis K I]
  rw [LinearMap.BilinForm.dualSubmodule_span_of_basis
    (innerₗ (mixedEmbedding.euclidean.mixedSpace K))
    innerBilin_nondegenerate (traceIdealRealBasis K I)]
  rw [show Set.range
      (LinearMap.BilinForm.dualBasis
        (innerₗ (mixedEmbedding.euclidean.mixedSpace K))
        innerBilin_nondegenerate (traceIdealRealBasis K I)) =
      Set.range (fun i : Free.ChooseBasisIndex ℤ I ↦
        traceConjugation K
          (traceEmbedding K
            ((basisOfFractionalIdeal K I).traceDual i))) by
    congr 1
    funext i
    exact innerDualBasis_traceIdealRealBasis_apply K I i]
  exact span_conjugate_traceDual_basisOfFractionalIdeal K I

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

end
end

/- Upstream module DedekindZetaZeroFree.Theta.Profiles.FractionalIdealShapeLattice -/
section

/-
Extracted from `LeanPool/Odlyzko/CompletedZeta/FractionalShapeTheta.lean`,
https://github.com/LeanPool/lean-pool, pinned commit
`68aa6ee63d20ad76bcc15f595adfc72949991f06` (Lean 4.35.0-rc3), ported to rc2.
The original copyright and Apache-2.0 license are retained above, and the full
license is included in the repository root `LICENSE`.
-/

noncomputable section

section

open Complex Module NumberField NumberField.InfinitePlace
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K : Type*) [Field K] [NumberField K]

open Classical in

noncomputable def traceToEuclidean :
    mixedEmbedding.euclidean.mixedSpace K ≃L[ℝ]
      mixedEmbedding.euclidean.mixedSpace K :=
  (traceToMixed K).trans (mixedEmbedding.euclidean.toMixed K).symm

open Classical in
theorem traceIdealLattice_eq_comap_euclideanIdealLattice
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    traceIdealLattice K I =
      ZLattice.comap ℝ (euclideanIdealLattice K I)
        (traceToEuclidean K).toLinearMap := by
  rfl

open Classical in
private theorem divideBySqrtTwo_toLinearMap :
    (divideBySqrtTwo : ℂ ≃L[ℝ] ℂ).toLinearMap =
      (Real.sqrt 2)⁻¹ • LinearMap.id := by
  rfl

open Classical in
private theorem det_divideBySqrtTwo :
    LinearMap.det (divideBySqrtTwo : ℂ ≃L[ℝ] ℂ).toLinearMap = 2⁻¹ := by
  rw [divideBySqrtTwo_toLinearMap, LinearMap.det_smul]
  simp

omit [NumberField K] in
open Classical in
private theorem unscaleComplexCoordinates_toLinearMap :
    (unscaleComplexCoordinates K).toLinearMap =
      LinearMap.pi (fun w ↦
        (divideBySqrtTwo : ℂ ≃L[ℝ] ℂ).toLinearMap.comp
          (LinearMap.proj w)) := by
  apply LinearMap.ext
  intro z
  funext w
  simp [unscaleComplexCoordinates]

open Classical in
private theorem det_unscaleComplexCoordinates :
    LinearMap.det (unscaleComplexCoordinates K).toLinearMap =
      (2⁻¹) ^ nrComplexPlaces K := by
  rw [unscaleComplexCoordinates_toLinearMap, LinearMap.det_pi]
  simp [det_divideBySqrtTwo]

open Classical in
private theorem det_traceToEuclidean :
    LinearMap.det (traceToEuclidean K).toLinearMap =
      (2⁻¹) ^ nrComplexPlaces K := by
  let u :=
    (ContinuousLinearEquiv.refl ℝ
      ({w : InfinitePlace K // IsReal w} → ℝ)).prodCongr
        (unscaleComplexCoordinates K)
  have hmap :
      (traceToEuclidean K).toLinearMap =
        (mixedEmbedding.euclidean.toMixed K).symm.toLinearMap.comp
          (u.toLinearMap.comp
            (mixedEmbedding.euclidean.toMixed K).toLinearMap) := by
    rfl
  rw [hmap]
  rw [show LinearMap.det
      ((mixedEmbedding.euclidean.toMixed K).symm.toLinearMap.comp
        (u.toLinearMap.comp
          (mixedEmbedding.euclidean.toMixed K).toLinearMap)) =
      LinearMap.det u.toLinearMap by
        exact LinearMap.det_conj u.toLinearMap
          (mixedEmbedding.euclidean.toMixed K).symm.toLinearEquiv]
  change LinearMap.det
      (LinearMap.prodMap
        (LinearMap.id (R := ℝ)
          (M := {w : InfinitePlace K // IsReal w} → ℝ))
        (unscaleComplexCoordinates K).toLinearMap) = _
  rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul,
    det_unscaleComplexCoordinates]

open Classical in
theorem covolume_comap_continuousLinearEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (μ : MeasureTheory.Measure E) [MeasureTheory.Measure.IsAddHaarMeasure μ]
    (e : E ≃L[ℝ] E) :
    ZLattice.covolume
        (ZLattice.comap ℝ L e.toLinearMap) μ =
      |LinearMap.det e.toLinearMap|⁻¹ *
        ZLattice.covolume L μ := by
  let b := Free.chooseBasis ℤ L
  have hfund :
      ZSpan.fundamentalDomain
          ((b.ofZLatticeComap ℝ L e.toLinearEquiv).ofZLatticeBasis
            ℝ (ZLattice.comap ℝ L e.toLinearMap)) =
        e ⁻¹'
          ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L) := by
    rw [← e.image_symm_eq_preimage, ← e.symm.coe_toLinearEquiv,
      ZSpan.map_fundamentalDomain]
    congr 1
    ext
    simp
  have hmeasure :
      μ (e ⁻¹' ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)) =
        ENNReal.ofReal |(LinearMap.det e.toLinearMap)⁻¹| *
          μ (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)) := by
    exact MeasureTheory.Measure.addHaar_preimage_linearMap
      μ (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero _
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _
      μ
      (ZLattice.isAddFundamentalDomain
        (b.ofZLatticeComap ℝ L e.toLinearEquiv)
        μ),
    ZLattice.covolume_eq_measure_fundamentalDomain L
      μ (ZLattice.isAddFundamentalDomain b μ),
    hfund, MeasureTheory.measureReal_def,
    MeasureTheory.measureReal_def,
    hmeasure,
    ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]
  simp

open Classical in
theorem covolume_traceIdealLattice
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ZLattice.covolume (traceIdealLattice K I) =
      FractionalIdeal.absNorm
          (I : FractionalIdeal (𝓞 K)⁰ K) *
        √|discr K| := by
  rw [traceIdealLattice_eq_comap_euclideanIdealLattice K I,
    covolume_comap_continuousLinearEquiv
      (euclideanIdealLattice K I) MeasureTheory.volume
      (traceToEuclidean K),
    det_traceToEuclidean,
    covolume_euclideanIdealLattice]
  have hpos : 0 < (2⁻¹ : ℝ) ^ nrComplexPlaces K := by positivity
  grind

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Complex NumberField NumberField.InfinitePlace
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

open mixedEmbedding

variable (K : Type*) [Field K] [NumberField K]

open Classical in

noncomputable def radialMixedSpaceUnit
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    (mixedSpace K)ˣ where
  val := mixedSpaceOfRealSpace q
  inv := mixedSpaceOfRealSpace fun w ↦ (q w)⁻¹
  val_inv := by
    rw [mixedSpaceOfRealSpace_apply, mixedSpaceOfRealSpace_apply]
    apply Prod.ext
    · funext w
      simp [hq w.1]
    · funext w
      simp_all
  inv_val := by
    rw [mixedSpaceOfRealSpace_apply, mixedSpaceOfRealSpace_apply]
    apply Prod.ext
    · funext w
      simp [hq w.1]
    · funext w
      simp_all

omit [NumberField K] in
open Classical in
@[simp]
theorem radialMixedSpaceUnit_val
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    (radialMixedSpaceUnit K q hq : mixedSpace K) =
      mixedSpaceOfRealSpace q :=
  rfl

open Classical in

noncomputable def traceRadialScale
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    mixedEmbedding.euclidean.mixedSpace K ≃L[ℝ]
      mixedEmbedding.euclidean.mixedSpace K :=
  ((traceToMixed K).toLinearEquiv.trans
      ((radialMixedSpaceUnit K q hq).mulLeftLinearEquiv ℝ (mixedSpace K))).trans
    (traceToMixed K).symm.toLinearEquiv |>.toContinuousLinearEquiv

open Classical in
theorem traceToMixed_traceRadialScale
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0)
    (v : mixedEmbedding.euclidean.mixedSpace K) :
    traceToMixed K (traceRadialScale K q hq v) =
      mixedSpaceOfRealSpace q * traceToMixed K v := by
  rw [traceRadialScale]
  simp

open Classical in
theorem inner_traceRadialScale
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0)
    (v z : mixedEmbedding.euclidean.mixedSpace K) :
    inner ℝ (traceRadialScale K q hq v) z =
      inner ℝ v (traceRadialScale K q hq z) := by
  suffices
    (∑ w : {w : InfinitePlace K // IsReal w},
        (WithLp.fst z).ofLp w * (q w.1 * (WithLp.fst v).ofLp w)) +
      ∑ w : {w : InfinitePlace K // IsComplex w},
        (((WithLp.snd z).ofLp w).re *
            (Real.sqrt 2 *
              (q w.1 * divideBySqrtTwo ((WithLp.snd v).ofLp w)).re) +
          ((WithLp.snd z).ofLp w).im *
            (Real.sqrt 2 *
              (q w.1 * divideBySqrtTwo ((WithLp.snd v).ofLp w)).im)) =
      (∑ w : {w : InfinitePlace K // IsReal w},
          q w.1 * (WithLp.fst z).ofLp w * (WithLp.fst v).ofLp w) +
        ∑ w : {w : InfinitePlace K // IsComplex w},
          (Real.sqrt 2 *
              (q w.1 * divideBySqrtTwo ((WithLp.snd z).ofLp w)).re *
              ((WithLp.snd v).ofLp w).re +
            Real.sqrt 2 *
              (q w.1 * divideBySqrtTwo ((WithLp.snd z).ofLp w)).im *
              ((WithLp.snd v).ofLp w).im) by
    simpa [traceRadialScale, traceToMixed, unscaleComplexCoordinates,
      mixedEmbedding.euclidean.toMixed, mixedSpaceOfRealSpace_apply,
      radialMixedSpaceUnit, WithLp.prod_inner_apply, PiLp.inner_apply,
      LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply,
      ContinuousLinearEquiv.prodCongr_symm, ContinuousLinearEquiv.prodCongr_apply,
      ContinuousLinearEquiv.piCongrRight_symm_apply]
  apply congrArg₂ (· + ·)
  · grind
  · apply Finset.sum_congr rfl
    intro w _
    simp [divideBySqrtTwo]
    ring

open Classical in
theorem traceRadialScale_symm_apply
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0)
    (v : mixedEmbedding.euclidean.mixedSpace K) :
    (traceRadialScale K q hq).symm v =
      traceRadialScale K (fun w ↦ (q w)⁻¹)
        (fun w ↦ inv_ne_zero (hq w)) v := by
  apply (traceToMixed K).injective
  rw [traceToMixed_traceRadialScale]
  have h := traceToMixed_traceRadialScale K q hq
    ((traceRadialScale K q hq).symm v)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  rw [mixedSpaceOfRealSpace_apply]
  apply Prod.ext
  · funext w
    have hw := congrFun (congrArg Prod.fst h) w
    change (traceToMixed K ((traceRadialScale K q hq).symm v)).1 w =
      (q w.1)⁻¹ * (traceToMixed K v).1 w
    change (traceToMixed K v).1 w =
      q w.1 * (traceToMixed K ((traceRadialScale K q hq).symm v)).1 w at hw
    rw [hw]
    simp_all
  · funext w
    have hw := congrFun (congrArg Prod.snd h) w
    change (traceToMixed K ((traceRadialScale K q hq).symm v)).2 w =
      ((↑((q w.1)⁻¹) : ℂ) * (traceToMixed K v).2 w)
    change (traceToMixed K v).2 w =
      (q w.1 : ℂ) *
        (traceToMixed K ((traceRadialScale K q hq).symm v)).2 w at hw
    rw [hw]
    simp_all

open Classical in
theorem traceConjugation_traceRadialScale
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0)
    (v : mixedEmbedding.euclidean.mixedSpace K) :
    traceConjugation K (traceRadialScale K q hq v) =
      traceRadialScale K q hq (traceConjugation K v) := by
  suffices
    (fun w ↦ (Real.sqrt 2 : ℂ) *
        ((q w.1 : ℂ) *
          starRingEnd ℂ (divideBySqrtTwo ((WithLp.snd v).ofLp w)))) =
      (ContinuousLinearEquiv.piCongrRight
        (fun _ ↦ divideBySqrtTwo)).symm
          ((fun w ↦ (q w.1 : ℂ)) *
            (ContinuousLinearEquiv.piCongrRight
              (fun _ ↦ divideBySqrtTwo))
                (fun w ↦ starRingEnd ℂ ((WithLp.snd v).ofLp w))) by
    simpa [traceConjugation, traceRadialScale, traceToMixed,
      unscaleComplexCoordinates, mixedEmbedding.euclidean.toMixed,
      mixedSpaceOfRealSpace_apply, radialMixedSpaceUnit,
      LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply,
      ContinuousLinearEquiv.prodCongr_symm, ContinuousLinearEquiv.prodCongr_apply,
      ContinuousLinearEquiv.piCongrRight_symm_apply]
  funext w
  rw [ContinuousLinearEquiv.piCongrRight_symm_apply,
    divideBySqrtTwo_symm_apply]
  simp [divideBySqrtTwo]

open Classical in

noncomputable def shapeIdealLattice
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    Submodule ℤ (mixedEmbedding.euclidean.mixedSpace K) :=
  ZLattice.comap ℝ (traceIdealLattice K I)
    (traceRadialScale K q hq).symm.toLinearMap

open Classical in
instance
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    DiscreteTopology (shapeIdealLattice K I q hq) := by
  unfold shapeIdealLattice
  infer_instance

open Classical in
instance
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    IsZLattice ℝ (shapeIdealLattice K I q hq) := by
  unfold shapeIdealLattice
  infer_instance

open Classical in

noncomputable def conjugateShapeIdealLattice
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    Submodule ℤ (mixedEmbedding.euclidean.mixedSpace K) :=
  (shapeIdealLattice K I q hq).map
    ((traceConjugation K).toLinearEquiv.restrictScalars ℤ).toLinearMap

open Classical in
theorem mem_conjugateShapeIdealLattice_iff
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0)
    (v : mixedEmbedding.euclidean.mixedSpace K) :
    v ∈ conjugateShapeIdealLattice K I q hq ↔
      traceConjugation K v ∈ shapeIdealLattice K I q hq := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro hv
    refine ⟨traceConjugation K v, hv, ?_⟩
    simp

open Classical in
theorem mem_conjugateTraceIdealLattice_iff
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (v : mixedEmbedding.euclidean.mixedSpace K) :
    v ∈ conjugateTraceIdealLattice K I ↔
      traceConjugation K v ∈ traceIdealLattice K I := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro hv
    refine ⟨traceConjugation K v, hv, ?_⟩
    simp

open Classical in
theorem mem_dualLattice_shapeIdealLattice_iff
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0)
    (v : mixedEmbedding.euclidean.mixedSpace K) :
    v ∈ dualLattice (shapeIdealLattice K I q hq) ↔
      traceRadialScale K q hq v ∈ dualLattice (traceIdealLattice K I) := by
  rw [mem_dualLattice_iff, mem_dualLattice_iff]
  constructor
  · intro hv x
    have hx :
        traceRadialScale K q hq (x : mixedEmbedding.euclidean.mixedSpace K) ∈
          shapeIdealLattice K I q hq := by
      change
        (traceRadialScale K q hq).symm
            (traceRadialScale K q hq
              (x : mixedEmbedding.euclidean.mixedSpace K)) ∈
          traceIdealLattice K I
      simp
    obtain ⟨n, hn⟩ := hv
      ⟨traceRadialScale K q hq
        (x : mixedEmbedding.euclidean.mixedSpace K), hx⟩
    exact ⟨n, (inner_traceRadialScale K q hq v x).trans hn⟩
  · intro hv z
    have hz :
        (traceRadialScale K q hq).symm
            (z : mixedEmbedding.euclidean.mixedSpace K) ∈
          traceIdealLattice K I :=
      z.prop
    obtain ⟨n, hn⟩ := hv
      ⟨(traceRadialScale K q hq).symm
        (z : mixedEmbedding.euclidean.mixedSpace K), hz⟩
    refine ⟨n, ?_⟩
    rw [inner_traceRadialScale K q hq,
      ContinuousLinearEquiv.apply_symm_apply] at hn
    simp_all

open Classical in
theorem dualLattice_shapeIdealLattice
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    dualLattice (shapeIdealLattice K I q hq) =
      conjugateShapeIdealLattice K (traceDualIdealUnit K I)
        (fun w ↦ (q w)⁻¹) (fun w ↦ inv_ne_zero (hq w)) := by
  ext v
  rw [mem_dualLattice_shapeIdealLattice_iff,
    dualLattice_traceIdealLattice,
    mem_conjugateTraceIdealLattice_iff,
    mem_conjugateShapeIdealLattice_iff]
  change
    traceConjugation K (traceRadialScale K q hq v) ∈
        traceIdealLattice K (traceDualIdealUnit K I) ↔
      (traceRadialScale K (fun w ↦ (q w)⁻¹)
        (fun w ↦ inv_ne_zero (hq w))).symm (traceConjugation K v) ∈
        traceIdealLattice K (traceDualIdealUnit K I)
  rw [traceRadialScale_symm_apply,
    traceConjugation_traceRadialScale]
  simp

open Classical in
theorem traceRadialScale_traceEmbedding_mem_shapeIdealLattice
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) (x : K) :
    traceRadialScale K q hq (traceEmbedding K x) ∈
        shapeIdealLattice K I q hq ↔
      x ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := by
  change
    (traceRadialScale K q hq).symm
        (traceRadialScale K q hq (traceEmbedding K x)) ∈
          traceIdealLattice K I ↔ _
  rw [ContinuousLinearEquiv.symm_apply_apply,
    traceEmbedding_mem_traceIdealLattice]

open Classical in
theorem dualLatticeTheta_shapeIdealLattice
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    dualLatticeTheta (shapeIdealLattice K I q hq) Real.pi =
      latticeTheta
        (shapeIdealLattice K (traceDualIdealUnit K I)
          (fun w ↦ (q w)⁻¹) (fun w ↦ inv_ne_zero (hq w))) Real.pi := by
  rw [dualLatticeTheta, dualLattice_shapeIdealLattice,
    conjugateShapeIdealLattice]
  exact latticeTheta_map_linearIsometryEquiv
    (shapeIdealLattice K (traceDualIdealUnit K I)
      (fun w ↦ (q w)⁻¹) (fun w ↦ inv_ne_zero (hq w)))
    (traceConjugation K) Real.pi

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Complex Module NumberField NumberField.InfinitePlace
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

open mixedEmbedding

variable (K : Type*) [Field K] [NumberField K]

omit [NumberField K] in
open Classical in
private theorem radialMixedSpaceUnit_toLinearMap
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    ((radialMixedSpaceUnit K q hq).mulLeftLinearEquiv ℝ
        (mixedSpace K)).toLinearMap =
      LinearMap.prodMap
        (LinearMap.pi (fun w ↦
          (q w.1 • LinearMap.id).comp (LinearMap.proj w)))
        (LinearMap.pi (fun w ↦
          (q w.1 • LinearMap.id).comp (LinearMap.proj w))) := by
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · funext w
    simp [radialMixedSpaceUnit, mixedSpaceOfRealSpace_apply]
  · funext w
    simp [radialMixedSpaceUnit, mixedSpaceOfRealSpace_apply]

open Classical in
theorem det_radialMixedSpaceUnit
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    LinearMap.det
        ((radialMixedSpaceUnit K q hq).mulLeftLinearEquiv ℝ
          (mixedSpace K)).toLinearMap =
      (∏ w : {w : InfinitePlace K // IsReal w}, q w.1) *
        ∏ w : {w : InfinitePlace K // IsComplex w}, (q w.1) ^ 2 := by
  rw [radialMixedSpaceUnit_toLinearMap,
    LinearMap.det_prodMap, LinearMap.det_pi, LinearMap.det_pi]
  simp [LinearMap.det_smul]

open Classical in
theorem det_traceRadialScale
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    LinearMap.det (traceRadialScale K q hq).toLinearMap =
      (∏ w : {w : InfinitePlace K // IsReal w}, q w.1) *
        ∏ w : {w : InfinitePlace K // IsComplex w}, (q w.1) ^ 2 := by
  let r :=
    ((radialMixedSpaceUnit K q hq).mulLeftLinearEquiv ℝ
      (mixedSpace K)).toLinearMap
  have hdet :
      LinearMap.det (traceRadialScale K q hq).toLinearMap =
        LinearMap.det r := by
    exact LinearMap.det_conj r (traceToMixed K).symm.toLinearEquiv
  rw [hdet]
  exact det_radialMixedSpaceUnit K q hq

open Classical in
theorem covolume_shapeIdealLattice
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    ZLattice.covolume (shapeIdealLattice K I q hq) =
      |(∏ w : {w : InfinitePlace K // IsReal w}, q w.1) *
        ∏ w : {w : InfinitePlace K // IsComplex w}, (q w.1) ^ 2| *
        (FractionalIdeal.absNorm
          (I : FractionalIdeal (𝓞 K)⁰ K) * √|discr K|) := by
  have hsymm :
      LinearMap.det (traceRadialScale K q hq).symm.toLinearMap =
        (LinearMap.det (traceRadialScale K q hq).toLinearMap)⁻¹ :=
    LinearEquiv.det_coe_symm (traceRadialScale K q hq).toLinearEquiv
  rw [shapeIdealLattice,
    covolume_comap_continuousLinearEquiv
      (traceIdealLattice K I) MeasureTheory.volume
      (traceRadialScale K q hq).symm,
    hsymm,
    det_traceRadialScale, abs_inv, inv_inv,
    covolume_traceIdealLattice]

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Complex NumberField NumberField.InfinitePlace
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K : Type*) [Field K] [NumberField K]

open Classical in

noncomputable def fractionalIdealElementShapeMap
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0)
    (x : ↥((I : FractionalIdeal (𝓞 K)⁰ K) :
      Submodule (𝓞 K) K)) :
    shapeIdealLattice K I q hq :=
  ⟨traceRadialScale K q hq (traceEmbedding K (x : K)),
    (traceRadialScale_traceEmbedding_mem_shapeIdealLattice
      K I q hq _).2 x.prop⟩

open Classical in
theorem fractionalIdealElementShapeMap_bijective
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    Function.Bijective (fractionalIdealElementShapeMap K I q hq) := by
  constructor
  · intro x y hxy
    have htrace :
        traceEmbedding K (x : K) = traceEmbedding K (y : K) :=
      (traceRadialScale K q hq).injective (congrArg Subtype.val hxy)
    apply Subtype.ext
    apply mixedEmbedding_injective K
    simpa [traceEmbedding] using congrArg (traceToMixed K) htrace
  · intro v
    have hv :
        (traceRadialScale K q hq).symm
            (v : mixedEmbedding.euclidean.mixedSpace K) ∈
          traceIdealLattice K I :=
      v.prop
    obtain ⟨x, hx, hxv⟩ :=
      exists_traceEmbedding_eq_of_mem_traceIdealLattice K I hv
    refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
    change traceRadialScale K q hq (traceEmbedding K x) = v
    simp_all

open Classical in

noncomputable def fractionalIdealElementShapeEquiv
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    ↥((I : FractionalIdeal (𝓞 K)⁰ K) :
      Submodule (𝓞 K) K) ≃ shapeIdealLattice K I q hq :=
  Equiv.ofBijective (fractionalIdealElementShapeMap K I q hq)
    (fractionalIdealElementShapeMap_bijective K I q hq)

open Classical in
@[simp]
theorem fractionalIdealElementShapeEquiv_coe
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0)
    (x : ↥((I : FractionalIdeal (𝓞 K)⁰ K) :
      Submodule (𝓞 K) K)) :
    ((fractionalIdealElementShapeEquiv K I q hq x :
        shapeIdealLattice K I q hq) :
      mixedEmbedding.euclidean.mixedSpace K) =
      traceRadialScale K q hq (traceEmbedding K (x : K)) :=
  rfl

open Classical in

noncomputable def fractionalShapeIdealTheta
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) : ℂ :=
  latticeTheta (shapeIdealLattice K I q hq) Real.pi

open Classical in
theorem fractionalShapeIdealTheta_poissonSummation
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    fractionalShapeIdealTheta K I q hq =
      (Real.toNNReal
        (ZLattice.covolume (shapeIdealLattice K I q hq)))⁻¹ •
        fractionalShapeIdealTheta K (traceDualIdealUnit K I)
          (fun w ↦ (q w)⁻¹) (fun w ↦ inv_ne_zero (hq w)) := by
  rw [fractionalShapeIdealTheta,
    latticeGaussian_poissonSummation
      (shapeIdealLattice K I q hq) Real.pi_pos]
  have hpi : ((Real.pi : ℂ) / Real.pi) = 1 := by simp
  have hparam : Real.pi ^ 2 / Real.pi = Real.pi := by grind
  rw [hpi, one_cpow, one_mul, hparam,
    dualLatticeTheta_shapeIdealLattice]
  rfl

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

end
end

/- Upstream module DedekindZetaZeroFree.Theta.Profiles.MixedTraceNorm -/
section

noncomputable section

open Classical NumberField NumberField.InfinitePlace NumberField.mixedEmbedding

namespace DedekindZetaZeroFree.AbelianQuotient.Theta.GaussianSchwartz

theorem mixed_norm_sq
    (K : Type*) [Field K] [NumberField K]
    (q : InfinitePlace K → ℝ) (hq : ∀ v, q v ≠ 0) (x : K) :
    ‖traceRadialScale K q hq (traceEmbedding K x)‖ ^ 2 =
      ∑ v : InfinitePlace K, (v.mult : ℝ) * (q v) ^ 2 * (v x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp [traceRadialScale, traceEmbedding, traceToMixed, unscaleComplexCoordinates,
    mixedEmbedding.euclidean.toMixed, mixedSpaceOfRealSpace_apply,
    radialMixedSpaceUnit, WithLp.prod_inner_apply, PiLp.inner_apply,
    LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply,
    ContinuousLinearEquiv.prodCongr_symm, ContinuousLinearEquiv.prodCongr_apply,
    ContinuousLinearEquiv.piCongrRight_symm_apply,
    mixedEmbedding.mixedEmbedding_apply_isReal,
    mixedEmbedding.mixedEmbedding_apply_isComplex]
  simp only [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    WithLp.fst, WithLp.snd, WithLp.ofLp_toLp, PiLp.toLp_apply,
    ContinuousLinearEquiv.piCongrRight_symm_apply, divideBySqrtTwo_symm_apply,
    Pi.mul_apply, mixedEmbedding.mixedEmbedding_apply_isReal,
    mixedEmbedding.mixedEmbedding_apply_isComplex, _root_.norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    norm_embedding_of_isReal, norm_embedding_eq]
  rw [sum_eq_sum_add_sum]
  simp
  have hreal (w : {w : InfinitePlace K // IsReal w}) :
      (embedding_of_isReal w.2 x) ^ 2 = (w.1 x) ^ 2 := by
    rw [← norm_embedding_of_isReal w.2 x, Real.norm_eq_abs, sq_abs]
  simp_rw [hreal, mul_pow, sq_abs, norm_embedding_eq, mul_assoc]

end DedekindZetaZeroFree.AbelianQuotient.Theta.GaussianSchwartz

end
end

/- Upstream module DedekindZetaZeroFree.HarmonicAnalysis.Schwartz.PolynomialGaussianAbsorption -/
section

namespace DedekindZetaZeroFree

end DedekindZetaZeroFree
end

/- Upstream module DedekindZetaZeroFree.HarmonicAnalysis.Schwartz.GaussianExistence -/
section

noncomputable section

open scoped ContDiff

namespace DedekindZetaZeroFree.AbelianQuotient.Theta.GaussianSchwartz

end DedekindZetaZeroFree.AbelianQuotient.Theta.GaussianSchwartz

end
end

/- Upstream module DedekindZetaZeroFree.Arithmetic.Ideals.UnitReindexing -/
section

noncomputable section

open Classical NumberField
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta.GaussianSchwartz

end DedekindZetaZeroFree.AbelianQuotient.Theta.GaussianSchwartz

end
end

/- Upstream module DedekindZetaZeroFree.Theta.Profiles.MixedGaussian -/
section

noncomputable section

open Classical NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open DedekindZetaZeroFree.Theta
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K : Type*) [Field K] [NumberField K]

open Classical in

def mixedGaussian (x : K) (q : InfinitePlace K → ℝ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) *
    ((∑ v : InfinitePlace K, (v.mult : ℝ) * (q v) ^ 2 * (v x) ^ 2 : ℝ) : ℂ))

theorem norm_sq_traceRadialScale_traceEmbedding
    (q : InfinitePlace K → ℝ) (hq : ∀ v, q v ≠ 0) (x : K) :
    ‖traceRadialScale K q hq (traceEmbedding K x)‖ ^ 2 =
      ∑ v : InfinitePlace K, (v.mult : ℝ) * (q v) ^ 2 * (v x) ^ 2 := by
  exact GaussianSchwartz.mixed_norm_sq K q hq x

theorem mixedGaussian_eq_latticeGaussian
    (x : K) (q : InfinitePlace K → ℝ) (hq : ∀ v, q v ≠ 0) :
    mixedGaussian K x q =
      latticeGaussian Real.pi (traceRadialScale K q hq (traceEmbedding K x)) := by
  simp only [mixedGaussian, latticeGaussian, ← Complex.ofReal_pow,
    norm_sq_traceRadialScale_traceEmbedding K q hq]

theorem mixedGaussian_mul_unit
    (u : (𝓞 K)ˣ) (x : K) (q : InfinitePlace K → ℝ) :
    mixedGaussian K ((algebraMap (𝓞 K) K (u : 𝓞 K)) * x) q =
      mixedGaussian K x
        (fun v ↦ v (algebraMap (𝓞 K) K (u : 𝓞 K)) * q v) := by
  unfold mixedGaussian
  congr 3
  apply Finset.sum_congr rfl
  intro v _
  rw [map_mul]
  ring

end DedekindZetaZeroFree.AbelianQuotient.Theta

end
end

/- Upstream module DedekindZetaZeroFree.Theta.Unfolding.MixedRadialJacobian -/
section

noncomputable section

open Classical NumberField NumberField.InfinitePlace NumberField.Units
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K : Type*) [Field K] [NumberField K]

def mixedMellinGaussian (x : K) (s : ℂ) (q : InfinitePlace K → ℝ) : ℂ :=
  ∏ v : InfinitePlace K,
    (q v : ℂ) ^ ((v.mult : ℂ) * s - 1) *
      Complex.exp (-(Real.pi : ℂ) * (v.mult : ℂ) *
        (q v : ℂ) ^ 2 * (v x : ℂ) ^ 2)

def mixedRadialJacobian (y : realSpace K) : ℝ :=
  Real.exp ((Module.finrank ℚ K : ℝ) * y Units.dirichletUnitTheorem.w₀) *
    (∏ v : {v : InfinitePlace K // IsComplex v}, expMapBasis y v.1)⁻¹ *
      (2 : ℝ)⁻¹ ^ nrComplexPlaces K * (Module.finrank ℚ K : ℝ) * regulator K

private theorem radialJacobian_eq_prod (y : realSpace K) :
    mixedRadialJacobian K y = (∏ v, expMapBasis y v) *
      ((2 : ℝ)⁻¹ ^ nrComplexPlaces K * (Module.finrank ℚ K : ℝ) * regulator K) := by
  have hp : Real.exp ((Module.finrank ℚ K : ℝ) * y dirichletUnitTheorem.w₀) =
      (∏ v, expMapBasis y v) *
        (∏ v : {v : InfinitePlace K // IsComplex v}, expMapBasis y v.1) := by
    rw [Real.exp_nat_mul, ← prod_expMapBasis_pow,
      prod_eq_prod_mul_prod, prod_eq_prod_mul_prod (fun v ↦ expMapBasis y v)]
    simp only [mult_isReal, mult_isComplex, pow_one, Finset.prod_pow]
    ring
  unfold mixedRadialJacobian
  rw [hp]
  have hn : (∏ v : {v : InfinitePlace K // IsComplex v}, expMapBasis y v.1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ ↦ (expMapBasis_pos y v.1).ne'
  field_simp
  <;> ring

private theorem weighted_log_sum (y : realSpace K) :
    ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (expMapBasis y v) =
      (Module.finrank ℚ K : ℝ) * y dirichletUnitTheorem.w₀ := by
  have h := congrArg Real.log (prod_expMapBasis_pow y)
  rw [Real.log_prod (fun v _ ↦ pow_ne_zero _ (expMapBasis_pos y v).ne'),
    Real.log_pow, Real.log_exp] at h
  simpa only [Real.log_pow] using h

theorem mixedRadialJacobian_mul_mixedMellinGaussian
    (y : realSpace K) (x : K) (s : ℂ) :
    (mixedRadialJacobian K y : ℂ) *
        mixedMellinGaussian K x s (expMapBasis y) =
      (((2 : ℝ)⁻¹ ^ nrComplexPlaces K *
          (Module.finrank ℚ K : ℝ) * regulator K : ℝ) : ℂ) *
        Complex.exp ((Module.finrank ℚ K : ℂ) * s *
          (y Units.dirichletUnitTheorem.w₀ : ℂ)) *
        mixedGaussian K x (expMapBasis y) := by
  have hp : (∏ v : InfinitePlace K, (expMapBasis y v : ℂ)) *
      (∏ v : InfinitePlace K, (expMapBasis y v : ℂ) ^ ((v.mult : ℂ) * s - 1)) =
      Complex.exp ((Module.finrank ℚ K : ℂ) * s *
        (y dirichletUnitTheorem.w₀ : ℂ)) := by
    rw [← Finset.prod_mul_distrib]
    have he : ∀ v : InfinitePlace K,
        (expMapBasis y v : ℂ) * (expMapBasis y v : ℂ) ^ ((v.mult : ℂ) * s - 1) =
        Complex.exp (((v.mult : ℂ) * (Real.log (expMapBasis y v) : ℂ)) * s) := by
      intro v
      have hn : (expMapBasis y v : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (expMapBasis_pos y v).ne'
      rw [Complex.cpow_sub _ _ hn, Complex.cpow_one, mul_div_cancel₀ _ hn,
        Complex.cpow_def_of_ne_zero hn, ← Complex.ofReal_log (expMapBasis_pos y v).le]
      congr 1
      ring
    simp_rw [he]
    rw [← Complex.exp_sum]
    rw [← Finset.sum_mul]
    have hs : (∑ v : InfinitePlace K,
        (v.mult : ℂ) * (Real.log (expMapBasis y v) : ℂ)) =
        (Module.finrank ℚ K : ℂ) * (y dirichletUnitTheorem.w₀ : ℂ) := by
      exact_mod_cast weighted_log_sum K y
    rw [hs]
    congr 1
    ring
  have hg : (∏ v : InfinitePlace K,
      Complex.exp (-(Real.pi : ℂ) * (v.mult : ℂ) *
        (expMapBasis y v : ℂ) ^ 2 * (v x : ℂ) ^ 2)) =
      mixedGaussian K x (expMapBasis y) := by
    rw [← Complex.exp_sum]
    unfold mixedGaussian
    congr 1
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    ring
  rw [radialJacobian_eq_prod, mixedMellinGaussian, Finset.prod_mul_distrib]
  push_cast
  rw [← mul_assoc, mul_right_comm (∏ v : InfinitePlace K, (expMapBasis y v : ℂ)),
    mul_assoc, hp, hg]
  ring

theorem norm_mixedMellinGaussian
    (x : K) (s : ℂ) (q : InfinitePlace K → ℝ) (hq : ∀ v, 0 < q v) :
    ‖mixedMellinGaussian K x s q‖ =
      ∏ v : InfinitePlace K,
        (q v) ^ ((v.mult : ℝ) * s.re - 1) *
          Real.exp (-Real.pi * (v.mult : ℝ) * (q v) ^ 2 * (v x) ^ 2) := by
  unfold mixedMellinGaussian
  rw [norm_prod]
  apply Finset.prod_congr rfl
  intro v hv
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hq v), Complex.norm_exp]
  congr 2 <;> simp [Complex.mul_re, ← Complex.ofReal_pow]

end DedekindZetaZeroFree.AbelianQuotient.Theta

end
end

/- Upstream module DedekindZetaZeroFree.HarmonicAnalysis.Schwartz.ArchimedeanGaussianMellin -/
section

/-
The two generic square-Gaussian computations below are adapted from LeanPool's
`Odlyzko/CompletedZeta/UnitAveragedGaussian.lean`, commit
`68aa6ee63d20ad76bcc15f595adfc72949991f06`, copyright (c) 2026 The FLT Project,
released under the Apache 2.0 license. See the project's vendored license.
-/

namespace DedekindZetaZeroFree.AbelianQuotient

open MeasureTheory

private theorem integrable_square_gaussian {s : ℂ} (hs : 0 < s.re)
    {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x : ℝ =>
      (x : ℂ) ^ (2 * s - 1) * Complex.exp (-((r * x ^ 2 : ℝ) : ℂ)))
      (Set.Ioi 0) := by
  have hbase : MellinConvergent (fun t : ℝ => Complex.exp (-(t : ℂ))) s := by
    rw [MellinConvergent]
    convert Complex.GammaIntegral_convergent hs using 1
    ext t
    simp [mul_comm]
  have hscaled : MellinConvergent
      (fun t : ℝ => Complex.exp (-((r * t : ℝ) : ℂ))) s := by
    simpa only [Complex.ofReal_mul] using
      (MellinConvergent.comp_mul_left (f :=
        fun t : ℝ => Complex.exp (-(t : ℂ))) (s := s) hr).2 hbase
  have hsquare : MellinConvergent
      (fun t : ℝ => Complex.exp (-((r * t ^ 2 : ℝ) : ℂ))) (2 * s) := by
    have h := (MellinConvergent.comp_rpow
      (f := fun t : ℝ => Complex.exp (-((r * t : ℝ) : ℂ)))
      (s := 2 * s) (a := 2) (by norm_num)).2
    simp_all
  simpa only [MellinConvergent, smul_eq_mul] using hsquare

private theorem integral_square_gaussian {s : ℂ} (hs : 0 < s.re)
    {r : ℝ} (hr : 0 < r) :
    (∫ x : ℝ in Set.Ioi 0,
      (x : ℂ) ^ (2 * s - 1) * Complex.exp (-((r * x ^ 2 : ℝ) : ℂ))) =
      (2 : ℂ)⁻¹ * (1 / r : ℂ) ^ s * Complex.Gamma s := by
  have hsq := mellin_comp_rpow
    (f := fun t : ℝ => Complex.exp (-(r * t))) (2 * s) 2
  rw [show (2 * s) / (2 : ℝ) = s by norm_num] at hsq
  have hgamma := Complex.integral_cpow_mul_exp_neg_mul_Ioi hs hr
  rw [mellin] at hsq
  rw [mellin] at hsq
  simp only [smul_eq_mul, Complex.real_smul] at hsq
  rw [hgamma] at hsq
  have htwo : |(2 : ℝ)| = 2 := abs_of_pos (by norm_num)
  simpa only [htwo, Complex.ofReal_inv, Complex.ofReal_ofNat,
    Complex.ofReal_pow, Complex.ofReal_mul, one_div, Real.rpow_two, mul_assoc] using hsq

private theorem inverse_cpow {r : ℝ} (hr : 0 < r) (s : ℂ) :
    (1 / r : ℂ) ^ s = (r : ℂ) ^ (-s) := by
  rw [one_div, Complex.inv_cpow _ _ (by
    rw [Complex.arg_ofReal_of_nonneg hr.le]
    exact Real.pi_ne_zero.symm), Complex.cpow_neg]

theorem integrableOn_gaussian_real_place_mellin (s : ℂ) (a : ℝ)
    (hs : 0 < s.re) (ha : 0 < a) :
    IntegrableOn (fun q : ℝ =>
      (q : ℂ) ^ (s - 1) * Complex.exp (-((Real.pi * a * q ^ 2 : ℝ) : ℂ)))
      (Set.Ioi 0) := by
  have hs' : 0 < (s / 2).re := by simpa using half_pos hs
  have htwo : (2 : ℂ) * (s / 2) = s := by ring
  simpa only [htwo] using integrable_square_gaussian hs' (mul_pos Real.pi_pos ha)

theorem gaussian_real_place_mellin (s : ℂ) (a : ℝ)
    (hs : 0 < s.re) (ha : 0 < a) :
    (∫ q : ℝ in Set.Ioi 0,
      (q : ℂ) ^ (s - 1) * Complex.exp (-((Real.pi * a * q ^ 2 : ℝ) : ℂ))) =
      (2 : ℂ)⁻¹ * (a : ℂ) ^ (-s / 2) * Complex.Gammaℝ s := by
  have hs' : 0 < (s / 2).re := by simpa using half_pos hs
  have h := integral_square_gaussian hs' (mul_pos Real.pi_pos ha)
  simp only [mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0)] at h
  rw [h, inverse_cpow (mul_pos Real.pi_pos ha), Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le ha.le, Complex.Gammaℝ]
  rw [neg_div]
  ring

theorem integrableOn_gaussian_complex_place_mellin (s : ℂ) (a : ℝ)
    (hs : 0 < s.re) (ha : 0 < a) :
    IntegrableOn (fun q : ℝ =>
      (q : ℂ) ^ (2 * s - 1) * Complex.exp (-((2 * Real.pi * a * q ^ 2 : ℝ) : ℂ)))
      (Set.Ioi 0) := by
  exact integrable_square_gaussian hs (mul_pos (mul_pos (by norm_num) Real.pi_pos) ha)

theorem gaussian_complex_place_mellin (s : ℂ) (a : ℝ)
    (hs : 0 < s.re) (ha : 0 < a) :
    (∫ q : ℝ in Set.Ioi 0,
      (q : ℂ) ^ (2 * s - 1) * Complex.exp (-((2 * Real.pi * a * q ^ 2 : ℝ) : ℂ))) =
      (4 : ℂ)⁻¹ * (a : ℂ) ^ (-s) * Complex.Gammaℂ s := by
  rw [integral_square_gaussian hs (mul_pos (mul_pos (by norm_num) Real.pi_pos) ha),
    inverse_cpow (mul_pos (mul_pos (by norm_num) Real.pi_pos) ha),
    Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) ha.le,
    Complex.Gammaℂ, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

end DedekindZetaZeroFree.AbelianQuotient
end

/- Upstream module DedekindZetaZeroFree.Nonvanishing.Mellin.ArchimedeanGaussianFactors -/
section

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

open MeasureTheory

private theorem square_cpow (a : ℝ) (ha : 0 < a) (z : ℂ) :
    ((a ^ 2 : ℝ) : ℂ) ^ z = (a : ℂ) ^ (2 * z) := by
  rw [pow_two, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ha.le ha.le,
    ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ha.ne')]
  congr 1
  ring

theorem integrableOn_gaussian_real_place_mellin (s : ℂ) (a : ℝ)
    (hs : 0 < s.re) (ha : 0 < a) :
    IntegrableOn (fun q : ℝ ↦
      (q : ℂ) ^ (s - 1) *
        Complex.exp (-((Real.pi * a ^ 2 : ℝ) : ℂ) * (q : ℂ) ^ 2))
      (Set.Ioi 0) := by
  simpa only [Complex.ofReal_mul, Complex.ofReal_pow, neg_mul] using
    AbelianQuotient.integrableOn_gaussian_real_place_mellin s (a ^ 2) hs
      (sq_pos_of_pos ha)

theorem gaussian_real_place_mellin (s : ℂ) (a : ℝ)
    (hs : 0 < s.re) (ha : 0 < a) :
    (∫ q : ℝ in Set.Ioi 0,
      (q : ℂ) ^ (s - 1) *
        Complex.exp (-((Real.pi * a ^ 2 : ℝ) : ℂ) * (q : ℂ) ^ 2)) =
      (1 / 2 : ℂ) * (a : ℂ) ^ (-s) * Complex.Gammaℝ s := by
  have h := AbelianQuotient.gaussian_real_place_mellin s (a ^ 2) hs
    (sq_pos_of_pos ha)
  rw [square_cpow a ha, show (2 : ℂ) * (-s / 2) = -s by ring] at h
  simpa only [Complex.ofReal_mul, Complex.ofReal_pow, neg_mul, one_div] using h

theorem integrableOn_gaussian_complex_place_mellin (s : ℂ) (a : ℝ)
    (hs : 0 < s.re) (ha : 0 < a) :
    IntegrableOn (fun q : ℝ ↦
      (q : ℂ) ^ (2 * s - 1) *
        Complex.exp (-((2 * Real.pi * a ^ 2 : ℝ) : ℂ) * (q : ℂ) ^ 2))
      (Set.Ioi 0) := by
  simpa only [Complex.ofReal_mul, Complex.ofReal_pow, neg_mul] using
    AbelianQuotient.integrableOn_gaussian_complex_place_mellin s (a ^ 2) hs
      (sq_pos_of_pos ha)

theorem gaussian_complex_place_mellin (s : ℂ) (a : ℝ)
    (hs : 0 < s.re) (ha : 0 < a) :
    (∫ q : ℝ in Set.Ioi 0,
      (q : ℂ) ^ (2 * s - 1) *
        Complex.exp (-((2 * Real.pi * a ^ 2 : ℝ) : ℂ) * (q : ℂ) ^ 2)) =
      (1 / 4 : ℂ) * (a : ℂ) ^ (-2 * s) * Complex.Gammaℂ s := by
  have h := AbelianQuotient.gaussian_complex_place_mellin s (a ^ 2) hs
    (sq_pos_of_pos ha)
  rw [square_cpow a ha, show (2 : ℂ) * (-s) = -2 * s by ring] at h
  simpa only [Complex.ofReal_mul, Complex.ofReal_pow, neg_mul, one_div] using h

end DedekindZetaZeroFree.AbelianQuotient.Theta
end

/- Upstream module DedekindZetaZeroFree.Nonvanishing.Mellin.MixedGaussianProduct -/
section

noncomputable section

open Classical NumberField NumberField.InfinitePlace MeasureTheory

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K : Type*) [Field K] [NumberField K]

private theorem positive_prod_cpow {ι : Type*} (t : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ t, 0 ≤ a i) (s : ℂ) :
    (∏ i ∈ t, (a i : ℂ) ^ s) = ((∏ i ∈ t, a i : ℝ) : ℂ) ^ s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (ha i (Finset.mem_insert_self _ _))
        (Finset.prod_nonneg (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))),
      ih (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))]

private theorem place_integral (x : K) (hx : x ≠ 0) (s : ℂ) (hs : 0 < s.re)
    (v : InfinitePlace K) :
    (∫ q : ℝ in Set.Ioi 0,
      (q : ℂ) ^ ((v.mult : ℂ) * s - 1) *
        Complex.exp (-(Real.pi : ℂ) * (v.mult : ℂ) * (q : ℂ) ^ 2 * (v x : ℂ) ^ 2)) =
      (if IsReal v then (1 / 2 : ℂ) * Complex.Gammaℝ s
        else (1 / 4 : ℂ) * Complex.Gammaℂ s) *
      ((v x ^ v.mult : ℝ) : ℂ) ^ (-s) := by
  classical
  have ha : 0 < v x := pos_iff.mpr hx
  have hp : ((v x ^ v.mult : ℝ) : ℂ) ^ (-s) =
      (v x : ℂ) ^ ((v.mult : ℂ) * (-s)) := by
    rw [← Real.rpow_natCast, ← Complex.cpow_mul_ofReal_nonneg ha.le]
    simp
  rw [hp]
  rcases isReal_or_isComplex v with hv | hv
  · rw [if_pos hv, hv.mult_eq_one]
    simp only [Nat.cast_one, one_mul]
    convert gaussian_real_place_mellin s (v x) hs ha using 1
    · push_cast
      congr! 2
      ring_nf
    · ring
  · rw [if_neg (not_isReal_iff_isComplex.mpr hv), hv.mult_eq_two]
    simp only [Nat.cast_ofNat]
    convert gaussian_complex_place_mellin s (v x) hs ha using 1
    · push_cast
      congr! 2
      ring_nf
    · ring

theorem integrable_mixedMellinGaussian (x : K) (hx : x ≠ 0)
    (s : ℂ) (hs : 0 < s.re) :
    Integrable (mixedMellinGaussian K x s)
      (Measure.pi (fun _v : InfinitePlace K ↦
        (volume : Measure ℝ).restrict (Set.Ioi 0))) := by
  classical
  unfold mixedMellinGaussian
  apply Integrable.fintype_prod (f := fun (v : InfinitePlace K) (q : ℝ) ↦
    (q : ℂ) ^ ((v.mult : ℂ) * s - 1) *
      Complex.exp (-(Real.pi : ℂ) * (v.mult : ℂ) * (q : ℂ) ^ 2 * (v x : ℂ) ^ 2))
  intro v
  have ha : 0 < v x := pos_iff.mpr hx
  rcases isReal_or_isComplex v with hv | hv
  · convert integrableOn_gaussian_real_place_mellin s (v x) hs ha using 1
    simp only [hv.mult_eq_one, Nat.cast_one, one_mul, Complex.ofReal_mul,
      Complex.ofReal_pow, IntegrableOn]
    congr! 2
    push_cast
    ring_nf
  · convert integrableOn_gaussian_complex_place_mellin s (v x) hs ha using 1
    simp only [hv.mult_eq_two, Nat.cast_ofNat, Complex.ofReal_mul,
      Complex.ofReal_pow, IntegrableOn]
    congr! 2
    push_cast
    ring_nf

theorem integral_mixedMellinGaussian (x : K) (hx : x ≠ 0)
    (s : ℂ) (hs : 0 < s.re) :
    (∫ q : InfinitePlace K → ℝ, mixedMellinGaussian K x s q
      ∂Measure.pi (fun _v : InfinitePlace K ↦
        (volume : Measure ℝ).restrict (Set.Ioi 0))) =
      (1 / 2 : ℂ) ^ nrRealPlaces K *
        (1 / 4 : ℂ) ^ nrComplexPlaces K *
        Complex.Gammaℝ s ^ nrRealPlaces K *
        Complex.Gammaℂ s ^ nrComplexPlaces K *
        ((|Algebra.norm ℚ x| : ℚ) : ℂ) ^ (-s) := by
  classical
  unfold mixedMellinGaussian
  rw [integral_fintype_prod_eq_prod (fun (v : InfinitePlace K) (q : ℝ) ↦
    (q : ℂ) ^ ((v.mult : ℂ) * s - 1) *
      Complex.exp (-(Real.pi : ℂ) * (v.mult : ℂ) * (q : ℂ) ^ 2 * (v x : ℂ) ^ 2))]
  simp_rw [place_integral K x hx s hs]
  rw [Finset.prod_mul_distrib, positive_prod_cpow]
  · rw [prod_eq_abs_norm]
    have hc : (∏ v : InfinitePlace K,
        if IsReal v then (1 / 2 : ℂ) * Complex.Gammaℝ s
          else (1 / 4 : ℂ) * Complex.Gammaℂ s) =
        ((1 / 2 : ℂ) * Complex.Gammaℝ s) ^ nrRealPlaces K *
          ((1 / 4 : ℂ) * Complex.Gammaℂ s) ^ nrComplexPlaces K := by
      rw [prod_eq_prod_mul_prod]
      have hr (v : {v : InfinitePlace K // IsReal v}) : IsReal v.val := v.property
      have hi (v : {v : InfinitePlace K // IsComplex v}) : ¬IsReal v.val :=
        not_isReal_iff_isComplex.mpr v.property
      simp only [hr, hi, if_true, if_false, Finset.prod_const, Finset.card_univ,
        nrRealPlaces, nrComplexPlaces]
    rw [hc, Rat.cast_abs]
    norm_cast
    ring
  · intro v hv
    exact pow_nonneg (AbsoluteValue.nonneg _ _) _

theorem norm_mixedMellinGaussian_eq_realPart (x : K) (s : ℂ)
    (q : InfinitePlace K → ℝ) (hq : ∀ v, 0 < q v) :
    ‖mixedMellinGaussian K x s q‖ =
      ‖mixedMellinGaussian K x (s.re : ℂ) q‖ := by
  rw [norm_mixedMellinGaussian K x s q hq,
    norm_mixedMellinGaussian K x (s.re : ℂ) q hq]
  simp

private theorem kernel_real_norm (x : K) (σ : ℝ) (q : InfinitePlace K → ℝ)
    (hq : ∀ v, 0 < q v) :
    mixedMellinGaussian K x (σ : ℂ) q =
      (‖mixedMellinGaussian K x (σ : ℂ) q‖ : ℂ) := by
  rw [norm_mixedMellinGaussian K x (σ : ℂ) q hq]
  unfold mixedMellinGaussian
  simp only [Complex.ofReal_re, Complex.ofReal_prod, Complex.ofReal_mul,
    Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow,
    Complex.ofReal_natCast, Complex.ofReal_sub, Complex.ofReal_one]
  apply Finset.prod_congr rfl
  intro v hv
  rw [Complex.ofReal_cpow (hq v).le]
  push_cast
  ring_nf

private theorem positive_coordinates_ae :
    ∀ᵐ q : InfinitePlace K → ℝ ∂Measure.pi (fun _v : InfinitePlace K ↦
      (volume : Measure ℝ).restrict (Set.Ioi 0)), ∀ v, 0 < q v := by
  apply Filter.eventually_all.mpr
  intro v
  exact (MeasureTheory.Measure.tendsto_eval_ae_ae (i := v)).eventually
    (ae_restrict_mem measurableSet_Ioi)

theorem integral_norm_mixedMellinGaussian (x : K) (hx : x ≠ 0)
    (s : ℂ) (hs : 0 < s.re) :
    (∫ q : InfinitePlace K → ℝ, ‖mixedMellinGaussian K x s q‖
      ∂Measure.pi (fun _v : InfinitePlace K ↦
        (volume : Measure ℝ).restrict (Set.Ioi 0))) =
      (1 / 2 : ℝ) ^ nrRealPlaces K *
        (1 / 4 : ℝ) ^ nrComplexPlaces K *
        ‖Complex.Gammaℝ (s.re : ℂ)‖ ^ nrRealPlaces K *
        ‖Complex.Gammaℂ (s.re : ℂ)‖ ^ nrComplexPlaces K *
        ((|Algebra.norm ℚ x| : ℚ) : ℝ) ^ (-s.re) := by
  let μ := Measure.pi (fun _v : InfinitePlace K ↦
    (volume : Measure ℝ).restrict (Set.Ioi 0))
  have heq : (∫ q, ‖mixedMellinGaussian K x s q‖ ∂μ) =
      ∫ q, ‖mixedMellinGaussian K x (s.re : ℂ) q‖ ∂μ := by
    apply integral_congr_ae
    exact (positive_coordinates_ae K).mono fun q hq ↦
      norm_mixedMellinGaussian_eq_realPart K x s q hq
  have hi : (∫ q, mixedMellinGaussian K x (s.re : ℂ) q ∂μ) =
      (((∫ q, ‖mixedMellinGaussian K x (s.re : ℂ) q‖ ∂μ) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    exact (positive_coordinates_ae K).mono fun q hq ↦ kernel_real_norm K x s.re q hq
  have hn : ‖∫ q, mixedMellinGaussian K x (s.re : ℂ) q ∂μ‖ =
      ∫ q, ‖mixedMellinGaussian K x (s.re : ℂ) q‖ ∂μ := by
    rw [hi, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun q ↦ norm_nonneg _)]
  change (∫ q, ‖mixedMellinGaussian K x s q‖ ∂μ) = _
  rw [heq, ← hn]
  change ‖∫ q, mixedMellinGaussian K x (s.re : ℂ) q
    ∂Measure.pi (fun _v : InfinitePlace K ↦
      (volume : Measure ℝ).restrict (Set.Ioi 0))‖ = _
  rw [integral_mixedMellinGaussian K x hx (s.re : ℂ) (by simpa using hs)]
  simp only [norm_mul, norm_pow]
  have hnorm : 0 < ((|Algebra.norm ℚ x| : ℚ) : ℝ) := by
    have hprod : 0 < ∏ v : InfinitePlace K, v x ^ v.mult :=
      Finset.prod_pos fun v hv ↦ pow_pos (pos_iff.mpr hx) _
    rwa [prod_eq_abs_norm] at hprod
  rw [show (-(s.re : ℂ)) = ((-s.re : ℝ) : ℂ) by simp,
    ← Complex.ofReal_ratCast, Complex.norm_cpow_eq_rpow_re_of_pos hnorm]
  norm_num

end DedekindZetaZeroFree.AbelianQuotient.Theta

end
end

/- Upstream module DedekindZetaZeroFree.Arithmetic.Units.TorsionFreeDecomposition -/
section

/-
Mechanical port of `LeanPool/Odlyzko/CompletedZeta/UnitDecomposition.lean`
from https://github.com/LeanPool/lean-pool at exact revision
`68aa6ee63d20ad76bcc15f595adfc72949991f06` (Lean 4.35.0-rc3, ported to rc2).
Original copyright and author attribution are retained above. Released under
Apache 2.0; the full license is in the repository root `LICENSE`.
Source changes: imports, module visibility syntax, namespace, and additional
multiplication/inverse formulas below the original declarations.
-/

noncomputable section

open NumberField NumberField.InfinitePlace NumberField.Units
  dirichletUnitTheorem

namespace DedekindZetaZeroFree.Theta

open mixedEmbedding.fundamentalCone

variable (K : Type*) [Field K] [NumberField K]

open scoped Classical in

def unitExponentReindex :
    (Fin (rank K) → ℤ) ≃
      ({w : InfinitePlace K // w ≠ w₀} → ℤ) where
  toFun f i := f (equivFinRank.symm i)
  invFun z i := z (equivFinRank i)
  left_inv f := by
    simp
  right_inv z := by
    simp

theorem fundamentalUnitForShift_unitExponentReindex
    (f : Fin (rank K) → ℤ) :
    fundamentalUnitForShift (unitExponentReindex K f) =
      ∏ i, fundSystem K i ^ f i := by
  classical
  exact (Fintype.prod_equiv
    (mixedEmbedding.fundamentalCone.equivFinRank (K := K))
    (fun i ↦ fundSystem K i ^ f i)
    (fun w ↦ fundSystem K (equivFinRank.symm w) ^
      unitExponentReindex K f w)
    (fun _ ↦ by simp [unitExponentReindex])).symm

noncomputable def unitDecompositionMap :
    torsion K × ({w : InfinitePlace K // w ≠ w₀} → ℤ) →
      (𝓞 K)ˣ :=
  fun p ↦ p.1 * fundamentalUnitForShift p.2

theorem bijective_unitDecompositionMap :
    Function.Bijective (unitDecompositionMap K) := by
  classical
  constructor
  · rintro ⟨ζ, z⟩ ⟨ζ', z'⟩ h
    let f := (unitExponentReindex K).symm z
    let f' := (unitExponentReindex K).symm z'
    have hfund : fundamentalUnitForShift z =
        ∏ i, fundSystem K i ^ f i := by
      rw [← fundamentalUnitForShift_unitExponentReindex K f]
      simp [f]
    have hfund' : fundamentalUnitForShift z' =
        ∏ i, fundSystem K i ^ f' i := by
      rw [← fundamentalUnitForShift_unitExponentReindex K f']
      simp [f']
    have hu := exist_unique_eq_mul_prod K (unitDecompositionMap K (ζ, z))
    have h₁ : unitDecompositionMap K (ζ, z) =
        ζ * ∏ i, fundSystem K i ^ f i := by
      rw [unitDecompositionMap, hfund]
    have h₂ : unitDecompositionMap K (ζ, z) =
        ζ' * ∏ i, fundSystem K i ^ f' i := by
      calc
        unitDecompositionMap K (ζ, z) =
            unitDecompositionMap K (ζ', z') := h
        _ = ζ' * ∏ i, fundSystem K i ^ f' i := by
          rw [unitDecompositionMap, hfund']
    have hp : (ζ, f) = (ζ', f') := hu.unique h₁ h₂
    apply Prod.ext
    · simp_all
    · apply (unitExponentReindex K).symm.injective
      grind
  · intro u
    obtain ⟨⟨ζ, f⟩, hu, _⟩ := exist_unique_eq_mul_prod K u
    refine ⟨(ζ, unitExponentReindex K f), ?_⟩
    rw [unitDecompositionMap,
      fundamentalUnitForShift_unitExponentReindex]
    simp_all

open scoped Classical in

def unitDecompositionEquiv :
    torsion K × ({w : InfinitePlace K // w ≠ w₀} → ℤ) ≃
      (𝓞 K)ˣ :=
  Equiv.ofBijective (unitDecompositionMap K)
    (bijective_unitDecompositionMap K)

@[simp]
theorem unitDecompositionEquiv_apply
    (p : torsion K × ({w : InfinitePlace K // w ≠ w₀} → ℤ)) :
    unitDecompositionEquiv K p =
      p.1 * fundamentalUnitForShift p.2 :=
  rfl

@[simp]
theorem fundamentalUnitForShift_zero :
    fundamentalUnitForShift (K := K) 0 = 1 := by
  classical
  simp [fundamentalUnitForShift]

theorem fundamentalUnitForShift_add
    (z z' : {w : InfinitePlace K // w ≠ w₀} → ℤ) :
    fundamentalUnitForShift (z + z') =
      fundamentalUnitForShift z * fundamentalUnitForShift z' := by
  classical
  simp [fundamentalUnitForShift, zpow_add, Finset.prod_mul_distrib]

@[simp]
theorem fundamentalUnitForShift_neg
    (z : {w : InfinitePlace K // w ≠ w₀} → ℤ) :
    fundamentalUnitForShift (-z) = (fundamentalUnitForShift z)⁻¹ := by
  classical
  simp [fundamentalUnitForShift, Finset.prod_inv_distrib]

@[simp]
theorem unitDecompositionEquiv_symm_apply_mul
    (ζ : torsion K) (z : {w : InfinitePlace K // w ≠ w₀} → ℤ) :
    (unitDecompositionEquiv K).symm (ζ * fundamentalUnitForShift z) =
      (ζ, z) := by
  exact (unitDecompositionEquiv K).symm_apply_apply (ζ, z)

@[simp]
theorem unitDecompositionEquiv_symm_apply_fundamentalUnitForShift
    (z : {w : InfinitePlace K // w ≠ w₀} → ℤ) :
    (unitDecompositionEquiv K).symm (fundamentalUnitForShift z) = (1, z) := by
  simpa using unitDecompositionEquiv_symm_apply_mul K 1 z

theorem unitDecompositionEquiv_mul
    (p q : torsion K × ({w : InfinitePlace K // w ≠ w₀} → ℤ)) :
    unitDecompositionEquiv K (p.1 * q.1, p.2 + q.2) =
      unitDecompositionEquiv K p * unitDecompositionEquiv K q := by
  simp only [unitDecompositionEquiv_apply, fundamentalUnitForShift_add,
    Subgroup.coe_mul]
  ac_rfl

@[simp]
theorem unitDecompositionEquiv_symm_mul (u v : (𝓞 K)ˣ) :
    (unitDecompositionEquiv K).symm (u * v) =
      (((unitDecompositionEquiv K).symm u).1 *
        ((unitDecompositionEquiv K).symm v).1,
       ((unitDecompositionEquiv K).symm u).2 +
        ((unitDecompositionEquiv K).symm v).2) := by
  apply (unitDecompositionEquiv K).injective
  simp only [Equiv.apply_symm_apply, unitDecompositionEquiv_mul]

end DedekindZetaZeroFree.Theta

end
end

/- Upstream module DedekindZetaZeroFree.Arithmetic.Ideals.IdealElementDecomposition -/
section

/-
Vendored from https://github.com/LeanPool/lean-pool,
commit 68aa6ee63d20ad76bcc15f595adfc72949991f06.
Original sources: LeanPool/Odlyzko/CompletedZeta/IdealElementDecomposition.lean;
the signature-general prefix of ConeGaussianIntegral.lean;
the idealSetElement_injective lemma of ConeGaussianInterchange.lean; and
the idealSetIntNorm definition of FundamentalConeSeries.lean.
Modifications: renamed namespace, replaced local imports, removed rc3 module
visibility syntax, and ported decomposition proofs.
Full upstream Apache-2.0 license: LICENSE.
-/

noncomputable section

open Ideal IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.Units
  NumberField.Units.dirichletUnitTheorem
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.Theta

open mixedEmbedding mixedEmbedding.fundamentalCone

variable (K : Type*) [Field K] [NumberField K]

def idealSetIntNorm (J : (Ideal (𝓞 K))⁰) (a : idealSet K J) : ℕ :=
  intNorm (idealSetEquiv K J a).val

noncomputable def idealSetElement
    (J : (Ideal (𝓞 K))⁰) (a : idealSet K J) : K :=
  (preimageOfMemIntegerSet (idealSetEquiv K J a).val : 𝓞 K)

theorem idealSetElement_ne_zero
    (J : (Ideal (𝓞 K))⁰) (a : idealSet K J) :
    idealSetElement K J a ≠ 0 := by
  rw [idealSetElement]
  simp

theorem absNorm_idealSetElement
    (J : (Ideal (𝓞 K))⁰) (a : idealSet K J) :
    (((|Algebra.norm ℚ (idealSetElement K J a)| : ℚ) : ℝ)) =
      idealSetIntNorm K J a := by
  calc
    (((|Algebra.norm ℚ (idealSetElement K J a)| : ℚ) : ℝ)) =
        mixedEmbedding.norm (mixedEmbedding K (idealSetElement K J a)) := by simp
    _ = mixedEmbedding.norm (a : mixedSpace K) := by
      rw [idealSetElement, mixedEmbedding_preimageOfMemIntegerSet,
        idealSetEquiv_apply]
    _ = idealSetIntNorm K J a := by
      rw [idealSetIntNorm, intNorm_idealSetEquiv_apply]

theorem idealSetElement_injective (J : (Ideal (𝓞 K))⁰) :
    Function.Injective (idealSetElement K J) := by
  intro a b hab
  apply Subtype.ext
  calc
    (a : mixedSpace K) =
        mixedEmbedding K (idealSetElement K J a) := by
      rw [idealSetElement, mixedEmbedding_preimageOfMemIntegerSet,
        idealSetEquiv_apply]
    _ = mixedEmbedding K (idealSetElement K J b) := congrArg _ hab
    _ = (b : mixedSpace K) := by
      rw [idealSetElement, mixedEmbedding_preimageOfMemIntegerSet,
        idealSetEquiv_apply]

open Classical in

abbrev unitShiftIndex :=
  {w : InfinitePlace K // w ≠ w₀} → ℤ

open Classical in

abbrev nonzeroIdealElement (J : (Ideal (𝓞 K))⁰) :=
  {x : 𝓞 K // (x : 𝓞 K) ∈ (J : Ideal (𝓞 K)) ∧ x ≠ 0}

open Classical in

noncomputable def idealSetInteger
    (J : (Ideal (𝓞 K))⁰) (a : idealSet K J) : 𝓞 K :=
  preimageOfMemIntegerSet (idealSetEquiv K J a).val

open Classical in
theorem idealSetInteger_mem
    (J : (Ideal (𝓞 K))⁰) (a : idealSet K J) :
    idealSetInteger K J a ∈ (J : Ideal (𝓞 K)) := by
  exact (idealSetEquiv K J a).prop

open Classical in
theorem idealSetInteger_ne_zero
    (J : (Ideal (𝓞 K))⁰) (a : idealSet K J) :
    idealSetInteger K J a ≠ 0 := by
  exact mem_nonZeroDivisors_iff_ne_zero.mp
    (preimageOfMemIntegerSet (idealSetEquiv K J a).val).2

open Classical in
theorem idealSetInteger_injective (J : (Ideal (𝓞 K))⁰) :
    Function.Injective (idealSetInteger K J) := by
  intro a b hab
  apply idealSetElement_injective K J
  exact congrArg (fun x : 𝓞 K ↦ (x : K)) hab

open Classical in

noncomputable def idealElementDecompositionMap
    (J : (Ideal (𝓞 K))⁰) :
    idealSet K J × unitShiftIndex K → nonzeroIdealElement K J :=
  fun p ↦
    ⟨((fundamentalUnitForShift p.2)⁻¹ : (𝓞 K)ˣ) *
        idealSetInteger K J p.1,
      (J : Ideal (𝓞 K)).mul_mem_left _
        (idealSetInteger_mem K J p.1),
      mul_ne_zero (Units.ne_zero _) (idealSetInteger_ne_zero K J p.1)⟩

open Classical in
@[simp]
theorem idealElementDecompositionMap_coe
    (J : (Ideal (𝓞 K))⁰) (p : idealSet K J × unitShiftIndex K) :
    ((idealElementDecompositionMap K J p : 𝓞 K) : K) =
      (((fundamentalUnitForShift p.2)⁻¹ : (𝓞 K)ˣ) : K) *
        idealSetElement K J p.1 := by
  rfl

open Classical in
theorem injective_idealElementDecompositionMap
    (J : (Ideal (𝓞 K))⁰) :
    Function.Injective (idealElementDecompositionMap K J) := by
  rintro ⟨a, z⟩ ⟨a', z'⟩ h
  have hval := congrArg
    (fun t : nonzeroIdealElement K J ↦ (t : 𝓞 K)) h
  change
    ((fundamentalUnitForShift z)⁻¹ : (𝓞 K)ˣ) *
        idealSetInteger K J a =
      ((fundamentalUnitForShift z')⁻¹ : (𝓞 K)ˣ) *
        idealSetInteger K J a' at hval
  let v : (𝓞 K)ˣ :=
    fundamentalUnitForShift z' * (fundamentalUnitForShift z)⁻¹
  have haeq :
      (v : 𝓞 K) * idealSetInteger K J a =
        idealSetInteger K J a' := by
    calc
      (v : 𝓞 K) * idealSetInteger K J a =
          (fundamentalUnitForShift z' : 𝓞 K) *
            (((fundamentalUnitForShift z)⁻¹ : (𝓞 K)ˣ) *
              idealSetInteger K J a) := by
        simp only [v, Units.val_mul]
        ring
      _ = (fundamentalUnitForShift z' : 𝓞 K) *
            (((fundamentalUnitForShift z')⁻¹ : (𝓞 K)ˣ) *
              idealSetInteger K J a') := congrArg _ hval
      _ = idealSetInteger K J a' := by simp
  have haembed :
      mixedEmbedding K ((idealSetInteger K J a : 𝓞 K) : K) =
        (a : mixedSpace K) := by
    rw [idealSetInteger,
      mixedEmbedding_preimageOfMemIntegerSet,
      idealSetEquiv_apply]
  have haembed' :
      mixedEmbedding K ((idealSetInteger K J a' : 𝓞 K) : K) =
        (a' : mixedSpace K) := by
    rw [idealSetInteger,
      mixedEmbedding_preimageOfMemIntegerSet,
      idealSetEquiv_apply]
  have hsmul : v • (a : mixedSpace K) = (a' : mixedSpace K) := by
    rw [unitSMul_smul]
    grind
  have hv : v ∈ torsion K :=
    (unit_smul_mem_iff_mem_torsion a.prop.1 v).mp
      (hsmul ▸ a'.prop.1)
  have hvshift :
      v = fundamentalUnitForShift (z' + -z) := by
    rw [fundamentalUnitForShift_add,
      fundamentalUnitForShift_neg]
  have hp :
      ((⟨v, hv⟩ : torsion K), (0 : unitShiftIndex K)) =
        (1, z' + -z) := by
    apply (unitDecompositionEquiv K).injective
    simp_all
  have : z' = z := by grind
  subst z'
  apply Prod.ext
  · apply idealSetInteger_injective K J
    exact mul_left_cancel₀ (Units.ne_zero _) hval
  · simp

open Classical in
theorem surjective_idealElementDecompositionMap
    (J : (Ideal (𝓞 K))⁰) :
    Function.Surjective (idealElementDecompositionMap K J) := by
  intro x
  have hxemb :
      mixedEmbedding K ((x : 𝓞 K) : K) ≠ 0 := by
    exact (map_ne_zero_iff (mixedEmbedding K)
      (mixedEmbedding_injective K)).mpr
        (RingOfIntegers.coe_ne_zero_iff.mpr x.prop.2)
  have hxnorm :
      mixedEmbedding.norm
          (mixedEmbedding K ((x : 𝓞 K) : K)) ≠ 0 :=
    (norm_eq_zero_iff'
      (Set.mem_range_self ((x : 𝓞 K) : K))).not.mpr hxemb
  obtain ⟨u, hu⟩ :=
    exists_unit_smul_mem hxnorm
  let a : idealSet K J :=
    ⟨u • mixedEmbedding K ((x : 𝓞 K) : K),
      mem_idealSet.mpr
        ⟨hu, ⟨(u : 𝓞 K) * x,
          (J : Ideal (𝓞 K)).mul_mem_left _ x.prop.1, by
            simp⟩⟩⟩
  have haInteger :
      idealSetInteger K J a = (u : 𝓞 K) * x := by
    apply RingOfIntegers.coe_injective
    apply mixedEmbedding_injective K
    rw [idealSetInteger,
      mixedEmbedding_preimageOfMemIntegerSet,
      idealSetEquiv_apply]
    change u • mixedEmbedding K ((x : 𝓞 K) : K) =
      mixedEmbedding K (((u : 𝓞 K) * x : 𝓞 K) : K)
    simp
  let p := (unitDecompositionEquiv K).symm u
  let ζ : torsion K := p.1
  let z : unitShiftIndex K := p.2
  have huDecomp :
      (ζ : (𝓞 K)ˣ) * fundamentalUnitForShift z = u := by
    have hp := (unitDecompositionEquiv K).apply_symm_apply u
    change unitDecompositionEquiv K (ζ, z) = u at hp
    simp_all
  have hζinv : ((ζ : (𝓞 K)ˣ)⁻¹) ∈ torsion K :=
    (torsion K).inv_mem ζ.prop
  let b : idealSet K J :=
    ⟨((ζ : (𝓞 K)ˣ)⁻¹) • (a : mixedSpace K),
      mem_idealSet.mpr
        ⟨torsion_smul_mem_of_mem a.prop.1 hζinv,
          ⟨(↑((ζ : (𝓞 K)ˣ)⁻¹) : 𝓞 K) *
              idealSetInteger K J a,
            (J : Ideal (𝓞 K)).mul_mem_left _
              (idealSetInteger_mem K J a), by
              rw [unitSMul_smul]
              push_cast
              rw [map_mul]
              rw [idealSetInteger,
                mixedEmbedding_preimageOfMemIntegerSet,
                idealSetEquiv_apply]⟩⟩⟩
  have hbInteger :
      idealSetInteger K J b =
        (↑((ζ : (𝓞 K)ˣ)⁻¹) : 𝓞 K) *
          idealSetInteger K J a := by
    apply RingOfIntegers.coe_injective
    apply mixedEmbedding_injective K
    rw [idealSetInteger,
      mixedEmbedding_preimageOfMemIntegerSet,
      idealSetEquiv_apply]
    change ((ζ : (𝓞 K)ˣ)⁻¹) • (a : mixedSpace K) =
      mixedEmbedding K
        ((((↑((ζ : (𝓞 K)ˣ)⁻¹) : 𝓞 K) *
          idealSetInteger K J a : 𝓞 K) : K))
    rw [unitSMul_smul]
    push_cast
    rw [map_mul]
    rw [idealSetInteger,
      mixedEmbedding_preimageOfMemIntegerSet,
      idealSetEquiv_apply]
  refine ⟨(b, z), ?_⟩
  apply Subtype.ext
  change
    ((fundamentalUnitForShift z)⁻¹ : (𝓞 K)ˣ) *
        idealSetInteger K J b = x
  rw [hbInteger, haInteger, ← huDecomp]
  calc
    (↑((fundamentalUnitForShift z)⁻¹) : 𝓞 K) *
        ((↑((ζ : (𝓞 K)ˣ)⁻¹) : 𝓞 K) *
          (((ζ : (𝓞 K)ˣ) : 𝓞 K) *
            (fundamentalUnitForShift z : 𝓞 K) * x)) =
      ((↑((fundamentalUnitForShift z)⁻¹) : 𝓞 K) *
          (↑((ζ : (𝓞 K)ˣ)⁻¹) : 𝓞 K) *
          ((ζ : (𝓞 K)ˣ) : 𝓞 K) *
          (fundamentalUnitForShift z : 𝓞 K)) * x := by ring
    _ = x := by simp

open Classical in

noncomputable def idealElementDecompositionEquiv
    (J : (Ideal (𝓞 K))⁰) :
    idealSet K J × unitShiftIndex K ≃ nonzeroIdealElement K J :=
  Equiv.ofBijective (idealElementDecompositionMap K J)
    ⟨injective_idealElementDecompositionMap K J,
      surjective_idealElementDecompositionMap K J⟩

open Classical in
@[simp]
theorem idealElementDecompositionEquiv_apply
    (J : (Ideal (𝓞 K))⁰)
    (p : idealSet K J × unitShiftIndex K) :
    idealElementDecompositionEquiv K J p =
      idealElementDecompositionMap K J p := by
  rfl

open Classical in

def unitShiftNegEquiv : unitShiftIndex K ≃ unitShiftIndex K where
  toFun z := -z
  invFun z := -z
  left_inv z := neg_neg z
  right_inv z := neg_neg z

open Classical in

noncomputable def idealElementMulDecompositionEquiv
    (J : (Ideal (𝓞 K))⁰) :
    idealSet K J × unitShiftIndex K ≃ nonzeroIdealElement K J :=
  (Equiv.prodCongr (Equiv.refl _) (unitShiftNegEquiv K)).trans
    (idealElementDecompositionEquiv K J)

open Classical in
@[simp]
theorem idealElementMulDecompositionEquiv_coe
    (J : (Ideal (𝓞 K))⁰)
    (p : idealSet K J × unitShiftIndex K) :
    (((idealElementMulDecompositionEquiv K J p :
        nonzeroIdealElement K J) : 𝓞 K) : K) =
      ((fundamentalUnitForShift p.2 : (𝓞 K)ˣ) : K) *
        idealSetElement K J p.1 := by
  change
    (((idealElementDecompositionEquiv K J (p.1, -p.2) :
        nonzeroIdealElement K J) : 𝓞 K) : K) = _
  simp

theorem countable_idealSet (J : (Ideal (𝓞 K))⁰) : Countable (idealSet K J) := by
  haveI : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  haveI : Countable (𝓞 K) := RingOfIntegers.coe_injective.countable
  exact (idealSetInteger_injective K J).countable

theorem countable_nonzeroIdealElement (J : (Ideal (𝓞 K))⁰) :
    Countable (nonzeroIdealElement K J) := by
  haveI : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  haveI : Countable (𝓞 K) := RingOfIntegers.coe_injective.countable
  infer_instance

end DedekindZetaZeroFree.Theta

end
end

/- Upstream module DedekindZetaZeroFree.LFunctions.Dedekind.IdealClassConeSeries -/
section

/-
Vendored from https://github.com/LeanPool/lean-pool,
commit 68aa6ee63d20ad76bcc15f595adfc72949991f06.
Original sources: LeanPool/Odlyzko/CompletedZeta/FundamentalConeSeries.lean and
LeanPool/Odlyzko/CompletedZeta/ClassRepresentatives.lean.
Modifications: local imports and namespace, removal of module visibility syntax,
restriction to ordinary ideal/cone counting and series, and porting of the upstream
proofs. The already landed ideal series/convergence are imported, not copied.
The upstream idealSetIntNorm definition is reused from VendorIdealElementDecomposition.
Full upstream Apache-2.0 license: LICENSE.
-/

noncomputable section

open Ideal IsDedekindDomain NumberField NumberField.Units Submodule
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

open mixedEmbedding fundamentalCone
open DedekindZetaZeroFree.Odlyzko

variable (K : Type*) [Field K] [NumberField K]

abbrev idealSetIntNorm (J : (Ideal (𝓞 K))⁰) (a : idealSet K J) : ℕ :=
  DedekindZetaZeroFree.Theta.idealSetIntNorm K J a

def principalIdealNormCount (J : (Ideal (𝓞 K))⁰) (n : ℕ) : ℕ :=
  Nat.card {I : (Ideal (𝓞 K))⁰ //
    (J : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K)) ∧
      absNorm (I : Ideal (𝓞 K)) = n}

def fundamentalConeNormCount (J : (Ideal (𝓞 K))⁰) (n : ℕ) : ℕ :=
  Nat.card {a : idealSet K J //
    mixedEmbedding.norm (a : mixedSpace K) = n}

theorem idealSetIntNorm_eq_norm
    (J : (Ideal (𝓞 K))⁰) (a : idealSet K J) :
    ((idealSetIntNorm K J a : ℝ)) = mixedEmbedding.norm (a : mixedSpace K) :=
  intNorm_idealSetEquiv_apply a

noncomputable def idealSetIntNormFiberEquiv
    (J : (Ideal (𝓞 K))⁰) (n : ℕ) :
    {a : idealSet K J // idealSetIntNorm K J a = n} ≃
      {a : idealSet K J //
        mixedEmbedding.norm (a : mixedSpace K) = n} :=
  Equiv.subtypeEquivRight fun a ↦ by
    rw [← idealSetIntNorm_eq_norm K J a]
    exact_mod_cast Iff.rfl

private theorem finite_idealSetIntNorm_fiber
    (J : (Ideal (𝓞 K))⁰) (n : ℕ) :
    Finite {a : idealSet K J // idealSetIntNorm K J a = n} := by
  let : Fintype {I : Ideal (𝓞 K) // absNorm I = n} :=
    (Ideal.finite_setOfPred_absNorm_eq n).fintype
  let f :
      {I : (Ideal (𝓞 K))⁰ //
        (J : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K)) ∧
          absNorm (I : Ideal (𝓞 K)) = n} →
        {I : Ideal (𝓞 K) // absNorm I = n} :=
    fun I ↦ ⟨I.1.1, I.2.2.2⟩
  have hf : Function.Injective f := fun I I' h ↦ by
    grind
  let : Finite
      {I : (Ideal (𝓞 K))⁰ //
        (J : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K)) ∧
          absNorm (I : Ideal (𝓞 K)) = n} :=
    Finite.of_injective f hf
  exact Finite.of_equiv _
    ((idealSetEquivNorm K J n).symm.trans
      (idealSetIntNormFiberEquiv K J n).symm)

theorem fundamentalConeNormCount_eq_natCard_idealSetIntNorm
    (J : (Ideal (𝓞 K))⁰) (n : ℕ) :
    fundamentalConeNormCount K J n =
      Nat.card {a : idealSet K J // idealSetIntNorm K J a = n} := by
  rw [fundamentalConeNormCount]
  exact (Nat.card_congr (idealSetIntNormFiberEquiv K J n)).symm

theorem idealSetIntNorm_ne_zero
    (J : (Ideal (𝓞 K))⁰) (a : idealSet K J) :
    idealSetIntNorm K J a ≠ 0 := by
  have hpos := fundamentalCone.norm_pos_of_mem a.prop.1
  rw [← idealSetIntNorm_eq_norm K J a] at hpos
  intro h
  rw [h] at hpos
  exact absurd hpos (by norm_num)

theorem fundamentalConeNormCount_eq_torsion_mul
    (J : (Ideal (𝓞 K))⁰) (n : ℕ) :
    fundamentalConeNormCount K J n =
      principalIdealNormCount K J n * torsionOrder K := by
  rw [fundamentalConeNormCount, principalIdealNormCount, torsionOrder,
    ← Nat.card_prod]
  exact Nat.card_congr (idealSetEquivNorm K J n)

theorem principalIdealNormCount_le_idealNormCount
    (J : (Ideal (𝓞 K))⁰) (n : ℕ) :
    principalIdealNormCount K J n ≤ idealNormCount K n := by
  let : Fintype {I : Ideal (𝓞 K) // absNorm I = n} :=
    (Ideal.finite_setOfPred_absNorm_eq n).fintype
  rw [principalIdealNormCount, idealNormCount]
  let f :
      {I : (Ideal (𝓞 K))⁰ //
        (J : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K)) ∧
          absNorm (I : Ideal (𝓞 K)) = n} →
        {I : Ideal (𝓞 K) // absNorm I = n} :=
    fun I ↦ ⟨I.1.1, I.2.2.2⟩
  exact Nat.card_le_card_of_injective f fun I I' h ↦ by
    grind

def principalIdealZeta (J : (Ideal (𝓞 K))⁰) (s : ℂ) : ℂ :=
  LSeries (fun n ↦ (principalIdealNormCount K J n : ℂ)) s

def fundamentalConeZeta (J : (Ideal (𝓞 K))⁰) (s : ℂ) : ℂ :=
  LSeries (fun n ↦ (fundamentalConeNormCount K J n : ℂ)) s

theorem lSeriesSummable_principalIdealNormCount
    (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (principalIdealNormCount K J n : ℂ)) s := by
  rw [LSeriesSummable]
  refine Summable.of_norm_bounded (lSeriesSummable_idealNormCount K hs).norm ?_
  intro n
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  simp only [LSeries.term_of_ne_zero hn.ne', norm_div,
    Complex.norm_natCast]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast principalIdealNormCount_le_idealNormCount K J n)
    (norm_nonneg _)

theorem lSeriesSummable_fundamentalConeNormCount
    (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (fundamentalConeNormCount K J n : ℂ)) s := by
  have hcoeff :
      (fun n ↦ (fundamentalConeNormCount K J n : ℂ)) =
        (torsionOrder K : ℂ) •
          (fun n ↦ (principalIdealNormCount K J n : ℂ)) := by
    funext n
    rw [fundamentalConeNormCount_eq_torsion_mul]
    simp [Pi.smul_apply, Nat.cast_mul, mul_comm]
  rw [hcoeff]
  exact (lSeriesSummable_principalIdealNormCount K J hs).smul _

theorem summable_idealSet_inverseNormPower
    (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun a : idealSet K J ↦
      ((idealSetIntNorm K J a : ℂ) ^ (-s))) := by
  let (n : ℕ) :
      Finite {a : idealSet K J // idealSetIntNorm K J a = n} :=
    finite_idealSetIntNorm_fiber K J n
  apply summable_inversePower_of_lSeriesSummable_fiberCard
    (idealSetIntNorm K J) (idealSetIntNorm_ne_zero K J)
  convert lSeriesSummable_fundamentalConeNormCount K J hs using 1
  funext n
  rw [fundamentalConeNormCount_eq_natCard_idealSetIntNorm]

theorem hasSum_idealSet_inverseNormPower
    (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun a : idealSet K J ↦
      ((idealSetIntNorm K J a : ℂ) ^ (-s)))
      (fundamentalConeZeta K J s) := by
  let (n : ℕ) :
      Finite {a : idealSet K J // idealSetIntNorm K J a = n} :=
    finite_idealSetIntNorm_fiber K J n
  have h := hasSum_inversePower_eq_lSeries_fiberCard
    (idealSetIntNorm K J) (idealSetIntNorm_ne_zero K J)
    (summable_idealSet_inverseNormPower K J hs)
  simpa only [fundamentalConeZeta,
    ← fundamentalConeNormCount_eq_natCard_idealSetIntNorm] using h

theorem fundamentalConeZeta_eq_torsion_mul_principalIdealZeta
    (J : (Ideal (𝓞 K))⁰) (s : ℂ) :
    fundamentalConeZeta K J s =
      (torsionOrder K : ℂ) * principalIdealZeta K J s := by
  have hcoeff :
      (fun n ↦ (fundamentalConeNormCount K J n : ℂ)) =
        (torsionOrder K : ℂ) •
          (fun n ↦ (principalIdealNormCount K J n : ℂ)) := by
    funext n
    rw [fundamentalConeNormCount_eq_torsion_mul]
    simp [Pi.smul_apply, Nat.cast_mul, mul_comm]
  rw [fundamentalConeZeta, hcoeff, LSeries_smul, principalIdealZeta]

open Classical in

def classIdealNormCount (C : ClassGroup (𝓞 K)) (n : ℕ) : ℕ :=
  Nat.card {I : (Ideal (𝓞 K))⁰ //
    ClassGroup.mk0 I = C ∧ absNorm (I : Ideal (𝓞 K)) = n}

open Classical in

def partialDedekindZeta (C : ClassGroup (𝓞 K)) (s : ℂ) : ℂ :=
  LSeries (fun n ↦ (classIdealNormCount K C n : ℂ)) s

open Classical in
noncomputable def idealNormFiberEquivNonzero
    {n : ℕ} (hn : n ≠ 0) :
    {I : Ideal (𝓞 K) // absNorm I = n} ≃
      {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) = n} where
  toFun I :=
    ⟨⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr fun hI ↦
      hn <| I.2.symm.trans (Ideal.absNorm_eq_zero_iff.mpr hI)⟩, I.2⟩
  invFun I := ⟨I.1.1, I.2⟩
  left_inv I := by simp
  right_inv I := by
    simp

open Classical in

theorem sum_classIdealNormCount {n : ℕ} (hn : n ≠ 0) :
    ∑ C : ClassGroup (𝓞 K), classIdealNormCount K C n =
      idealNormCount K n := by
  let : Fintype {I : Ideal (𝓞 K) // absNorm I = n} :=
    (Ideal.finite_setOfPred_absNorm_eq n).fintype
  let : Fintype {I : (Ideal (𝓞 K))⁰ //
      absNorm (I : Ideal (𝓞 K)) = n} :=
    Fintype.ofEquiv _ (idealNormFiberEquivNonzero K hn)
  let e := fun C : ClassGroup (𝓞 K) ↦
    (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun I : (Ideal (𝓞 K))⁰ ↦ absNorm (I : Ideal (𝓞 K)) = n)
      (fun I ↦ ClassGroup.mk0 I = C)).trans
      (Equiv.subtypeEquivRight fun _ ↦ and_comm)
  calc
    _ = ∑ C : ClassGroup (𝓞 K),
        Nat.card {I : {I : (Ideal (𝓞 K))⁰ //
          absNorm (I : Ideal (𝓞 K)) = n} //
            ClassGroup.mk0 I.1 = C} := by
      apply Finset.sum_congr rfl
      intro C _
      exact (Nat.card_congr (e C)).symm
    _ = Nat.card
        (Σ C : ClassGroup (𝓞 K),
          {I : {I : (Ideal (𝓞 K))⁰ //
            absNorm (I : Ideal (𝓞 K)) = n} //
              ClassGroup.mk0 I.1 = C}) := Nat.card_sigma.symm
    _ = Nat.card {I : (Ideal (𝓞 K))⁰ //
        absNorm (I : Ideal (𝓞 K)) = n} :=
      Nat.card_congr
        (Equiv.sigmaFiberEquiv
          (fun I : {I : (Ideal (𝓞 K))⁰ //
            absNorm (I : Ideal (𝓞 K)) = n} ↦ ClassGroup.mk0 I.1))
    _ = idealNormCount K n := by
      rw [idealNormCount]
      exact Nat.card_congr (idealNormFiberEquivNonzero K hn).symm

open Classical in

theorem classIdealNormCount_le_idealNormCount
    (C : ClassGroup (𝓞 K)) (n : ℕ) :
    classIdealNormCount K C n ≤ idealNormCount K n := by
  let : Fintype {I : Ideal (𝓞 K) // absNorm I = n} :=
    (Ideal.finite_setOfPred_absNorm_eq n).fintype
  rw [classIdealNormCount, idealNormCount]
  let f :
      {I : (Ideal (𝓞 K))⁰ //
        ClassGroup.mk0 I = C ∧ absNorm (I : Ideal (𝓞 K)) = n} →
        {I : Ideal (𝓞 K) // absNorm I = n} :=
    fun I ↦ ⟨I.1.1, I.2.2⟩
  exact Nat.card_le_card_of_injective f fun I I' h ↦ by
    grind

open Classical in

theorem lSeriesSummable_classIdealNormCount
    (C : ClassGroup (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (classIdealNormCount K C n : ℂ)) s := by
  rw [LSeriesSummable]
  refine Summable.of_norm_bounded (lSeriesSummable_idealNormCount K hs).norm ?_
  intro n
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  simp only [LSeries.term_of_ne_zero hn.ne', norm_div,
    Complex.norm_natCast]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast classIdealNormCount_le_idealNormCount K C n)
    (norm_nonneg _)

open Classical in
def classIdealNormFiberEquiv
    (C : ClassGroup (𝓞 K)) (n : ℕ) :
    {I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C} //
      absNorm (I.1 : Ideal (𝓞 K)) = n} ≃
      {I : (Ideal (𝓞 K))⁰ //
        ClassGroup.mk0 I = C ∧ absNorm (I : Ideal (𝓞 K)) = n} :=
  Equiv.subtypeSubtypeEquivSubtypeInter
    (fun I : (Ideal (𝓞 K))⁰ ↦ ClassGroup.mk0 I = C)
    (fun I ↦ absNorm (I : Ideal (𝓞 K)) = n)

noncomputable instance finite_classIdealNormFiber
    (C : ClassGroup (𝓞 K)) (n : ℕ) :
    Finite
      {I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C} //
        absNorm (I.1 : Ideal (𝓞 K)) = n} := by
  let : Fintype {I : Ideal (𝓞 K) // absNorm I = n} :=
    (Ideal.finite_setOfPred_absNorm_eq n).fintype
  let f :
      {I : (Ideal (𝓞 K))⁰ //
        ClassGroup.mk0 I = C ∧ absNorm (I : Ideal (𝓞 K)) = n} →
        {I : Ideal (𝓞 K) // absNorm I = n} :=
    fun I ↦ ⟨I.1.1, I.2.2⟩
  have hf : Function.Injective f := fun I I' h ↦ by
    grind
  let : Finite
      {I : (Ideal (𝓞 K))⁰ //
        ClassGroup.mk0 I = C ∧ absNorm (I : Ideal (𝓞 K)) = n} :=
    Finite.of_injective f hf
  exact Finite.of_equiv _
    (classIdealNormFiberEquiv K C n).symm

open Classical in
private theorem summable_inverseNormPower_inverseIdealClass
    (C : ClassGroup (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    Summable
      (fun I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C} ↦
        ((absNorm (I.1 : Ideal (𝓞 K)) : ℂ) ^ (-s))) :=
  by
    let f :
        {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C} →
          Ideal (𝓞 K) :=
      fun I ↦ I.1.1
    have hf : Function.Injective f := fun I I' h ↦ by
      grind
    have hsum :=
      (summable_idealInverseNormPower K hs).comp_injective hf
    apply hsum.congr
    intro I
    change idealInverseNormPower K s (f I) =
      ((absNorm (I.1 : Ideal (𝓞 K)) : ℂ) ^ (-s))
    rw [idealInverseNormPower_of_ne_zero K s]
    change (I.1 : Ideal (𝓞 K)) ≠ 0
    exact mem_nonZeroDivisors_iff_ne_zero.mp I.1.2

open Classical in

theorem hasSum_inverseIdealClass_inverseNormPower
    (C : ClassGroup (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    HasSum
      (fun I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C} ↦
        ((absNorm (I.1 : Ideal (𝓞 K)) : ℂ) ^ (-s)))
      (partialDedekindZeta K C s) := by
  let ν :
      {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C} → ℕ :=
    fun I ↦ absNorm (I.1 : Ideal (𝓞 K))
  have hν (I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C}) :
      ν I ≠ 0 :=
    absNorm_ne_zero_of_nonZeroDivisors I.1
  have h := hasSum_inversePower_eq_lSeries_fiberCard ν hν
    (summable_inverseNormPower_inverseIdealClass K C hs)
  have hcoeff :
      (fun n ↦
        (Nat.card
          {I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C} //
            ν I = n} : ℂ)) =
        (fun n ↦ (classIdealNormCount K C n : ℂ)) := by
    funext n
    norm_cast
    exact Nat.card_congr (classIdealNormFiberEquiv K C n)
  rw [hcoeff] at h
  exact h

open Classical in

theorem sum_partialDedekindZeta {s : ℂ} (hs : 1 < s.re) :
    ∑ C : ClassGroup (𝓞 K), partialDedekindZeta K C s =
      NumberField.dedekindZeta K s := by
  simp_rw [partialDedekindZeta]
  rw [dedekindZeta_eq_LSeries_idealNormCount]
  rw [← LSeries_sum (fun C _ ↦ lSeriesSummable_classIdealNormCount K C hs)]
  apply LSeries_congr
  intro n hn
  simp only [Finset.sum_apply]
  exact_mod_cast sum_classIdealNormCount K hn

open Classical in

abbrev PrincipalIdealAbove (J : (Ideal (𝓞 K))⁰) :=
  {I : (Ideal (𝓞 K))⁰ //
    (J : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K))}

open Classical in

abbrev InverseIdealClass (J : (Ideal (𝓞 K))⁰) :=
  {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹}

open Classical in
noncomputable def inverseIdealClassEquivPrincipalIdealAbove
    (J : (Ideal (𝓞 K))⁰) :
    InverseIdealClass K J ≃ PrincipalIdealAbove K J := by
  let e₁ :
      InverseIdealClass K J ≃
        {I : {I : (Ideal (𝓞 K))⁰ // J ∣ I} //
          IsPrincipal (I.1 : Ideal (𝓞 K))} :=
    (Equiv.dvd J).subtypeEquiv fun I ↦ by
      rw [← ClassGroup.mk0_eq_one_iff (SetLike.coe_mem _)]
      simp only [Equiv.dvd_apply]
      change ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹ ↔
        ClassGroup.mk0 (J * I) = 1
      rw [_root_.map_mul]
      constructor
      · simp_all
      · exact mul_eq_one_iff_eq_inv'.mp
  let e₂ :
      {I : {I : (Ideal (𝓞 K))⁰ // J ∣ I} //
          IsPrincipal (I.1 : Ideal (𝓞 K))} ≃
        {I : (Ideal (𝓞 K))⁰ // J ∣ I ∧
          IsPrincipal (I : Ideal (𝓞 K))} :=
    Equiv.subtypeSubtypeEquivSubtypeInter
      (fun I : (Ideal (𝓞 K))⁰ ↦ J ∣ I)
      (fun I ↦ IsPrincipal (I : Ideal (𝓞 K)))
  let e₃ :
      {I : (Ideal (𝓞 K))⁰ // J ∣ I ∧
          IsPrincipal (I : Ideal (𝓞 K))} ≃
        PrincipalIdealAbove K J :=
    Equiv.subtypeEquivRight fun I ↦ by
      rw [nonZeroDivisors_dvd_iff_dvd_coe]
  exact e₁.trans (e₂.trans e₃)

open Classical in
private theorem absNorm_inverseIdealClassEquivPrincipalIdealAbove
    (J : (Ideal (𝓞 K))⁰) (I : InverseIdealClass K J) :
    absNorm (inverseIdealClassEquivPrincipalIdealAbove K J I).1.1 =
      absNorm (J : Ideal (𝓞 K)) *
        absNorm I.1.1 := by
  simp [inverseIdealClassEquivPrincipalIdealAbove, Equiv.dvd_apply,
    map_mul]

open Classical in
def principalIdealAboveNormFiberEquiv
    (J : (Ideal (𝓞 K))⁰) (n : ℕ) :
    {I : PrincipalIdealAbove K J //
      absNorm I.1.1 = n} ≃
      {I : (Ideal (𝓞 K))⁰ //
        (J : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K)) ∧
          absNorm (I : Ideal (𝓞 K)) = n} := by
  refine (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun I : (Ideal (𝓞 K))⁰ ↦
      (J : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K)))
    (fun I ↦ absNorm (I : Ideal (𝓞 K)) = n)).trans ?_
  exact Equiv.subtypeEquivRight fun _ ↦ by
    grind

noncomputable instance finite_principalIdealAboveNormFiber
    (J : (Ideal (𝓞 K))⁰) (n : ℕ) :
    Finite {I : PrincipalIdealAbove K J //
      absNorm I.1.1 = n} := by
  let : Fintype {I : Ideal (𝓞 K) // absNorm I = n} :=
    (Ideal.finite_setOfPred_absNorm_eq n).fintype
  let f :
      {I : (Ideal (𝓞 K))⁰ //
        (J : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K)) ∧
          absNorm (I : Ideal (𝓞 K)) = n} →
        {I : Ideal (𝓞 K) // absNorm I = n} :=
    fun I ↦ ⟨I.1.1, I.2.2.2⟩
  have hf : Function.Injective f := fun I I' h ↦ by
    grind
  let : Finite
      {I : (Ideal (𝓞 K))⁰ //
        (J : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K)) ∧
          absNorm (I : Ideal (𝓞 K)) = n} :=
    Finite.of_injective f hf
  exact Finite.of_equiv _
    (principalIdealAboveNormFiberEquiv K J n).symm

open Classical in
private theorem summable_inverseNormPower_principalIdealAbove
    (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    Summable
      (fun I : PrincipalIdealAbove K J ↦
        ((absNorm I.1.1 : ℂ) ^ (-s))) := by
  let f : PrincipalIdealAbove K J → Ideal (𝓞 K) := fun I ↦ I.1.1
  have hf : Function.Injective f := fun I I' h ↦ by
    grind
  have hsum := (summable_idealInverseNormPower K hs).comp_injective hf
  apply hsum.congr
  intro I
  change idealInverseNormPower K s (f I) =
    ((absNorm I.1.1 : ℂ) ^ (-s))
  rw [idealInverseNormPower_of_ne_zero K s]
  change I.1.1 ≠ 0
  exact mem_nonZeroDivisors_iff_ne_zero.mp I.1.2

open Classical in
private theorem hasSum_principalIdealAbove_inverseNormPower
    (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    HasSum
      (fun I : PrincipalIdealAbove K J ↦
        ((absNorm I.1.1 : ℂ) ^ (-s)))
      (principalIdealZeta K J s) := by
  let ν : PrincipalIdealAbove K J → ℕ :=
    fun I ↦ absNorm I.1.1
  have hν (I : PrincipalIdealAbove K J) : ν I ≠ 0 :=
    absNorm_ne_zero_of_nonZeroDivisors I.1
  have h := hasSum_inversePower_eq_lSeries_fiberCard ν hν
    (summable_inverseNormPower_principalIdealAbove K J hs)
  have hcoeff :
      (fun n ↦
        (Nat.card {I : PrincipalIdealAbove K J // ν I = n} : ℂ)) =
        (fun n ↦ (principalIdealNormCount K J n : ℂ)) := by
    funext n
    norm_cast
    exact Nat.card_congr (principalIdealAboveNormFiberEquiv K J n)
  rw [hcoeff] at h
  exact h

open Classical in

theorem principalIdealZeta_eq_inverseNormPower_mul_partialDedekindZeta
    (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    principalIdealZeta K J s =
      ((absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (-s)) *
        partialDedekindZeta K (ClassGroup.mk0 J)⁻¹ s := by
  let e := inverseIdealClassEquivPrincipalIdealAbove K J
  have hclass := hasSum_inverseIdealClass_inverseNormPower K
    (ClassGroup.mk0 J)⁻¹ hs
  have hscaled :
      HasSum
        (fun I : InverseIdealClass K J ↦
          ((absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (-s)) *
            ((absNorm I.1.1 : ℂ) ^ (-s)))
        (((absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (-s)) *
          partialDedekindZeta K (ClassGroup.mk0 J)⁻¹ s) :=
    hclass.mul_left ((absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (-s))
  have habove :
      HasSum
        (fun I : PrincipalIdealAbove K J ↦
          ((absNorm I.1.1 : ℂ) ^ (-s)))
        (((absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (-s)) *
          partialDedekindZeta K (ClassGroup.mk0 J)⁻¹ s) := by
    apply e.hasSum_iff.mp
    change HasSum
      (fun I : InverseIdealClass K J ↦
        ((absNorm (e I).1.1 : ℂ) ^ (-s)))
      (((absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (-s)) *
        partialDedekindZeta K (ClassGroup.mk0 J)⁻¹ s)
    have hfun :
        (fun I : InverseIdealClass K J ↦
          ((absNorm (e I).1.1 : ℂ) ^ (-s))) =
        (fun I : InverseIdealClass K J ↦
          ((absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (-s)) *
            ((absNorm I.1.1 : ℂ) ^ (-s))) := by
      funext I
      rw [show e I = inverseIdealClassEquivPrincipalIdealAbove K J I from rfl,
        absNorm_inverseIdealClassEquivPrincipalIdealAbove]
      rw [Nat.cast_mul]
      exact Complex.mul_cpow_ofReal_nonneg
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) (-s)
    simp_all
  exact (hasSum_principalIdealAbove_inverseNormPower K J hs).unique habove

open Classical in

def inverseClassIdealRepresentative
    (C : ClassGroup (𝓞 K)) : (Ideal (𝓞 K))⁰ :=
  Classical.choose
    (ClassGroup.mk0_surjective (R := 𝓞 K) C⁻¹)

open Classical in

@[simp] theorem mk0_inverseClassIdealRepresentative
    (C : ClassGroup (𝓞 K)) :
    ClassGroup.mk0 (inverseClassIdealRepresentative K C) = C⁻¹ :=
  Classical.choose_spec
    (ClassGroup.mk0_surjective (R := 𝓞 K) C⁻¹)

open Classical in

theorem partialDedekindZeta_eq_normalized_fundamentalConeZeta_of_mk0
    (C : ClassGroup (𝓞 K)) (J : (Ideal (𝓞 K))⁰)
    (hJ : ClassGroup.mk0 J = C⁻¹) {s : ℂ} (hs : 1 < s.re) :
    partialDedekindZeta K C s =
      (torsionOrder K : ℂ)⁻¹ *
        (absNorm (J : Ideal (𝓞 K)) : ℂ) ^ s *
        fundamentalConeZeta K J s := by
  have hcone :=
    fundamentalConeZeta_eq_torsion_mul_principalIdealZeta K J s
  have hprincipal :=
    principalIdealZeta_eq_inverseNormPower_mul_partialDedekindZeta K J hs
  have hclass : (ClassGroup.mk0 J)⁻¹ = C := by simp_all
  rw [hprincipal, hclass] at hcone
  have ht : (torsionOrder K : ℂ) ≠ 0 := by
    exact_mod_cast torsionOrder_ne_zero K
  have hnNat :
      absNorm (J : Ideal (𝓞 K)) ≠ 0 :=
    absNorm_ne_zero_of_nonZeroDivisors J
  have hn : (absNorm (J : Ideal (𝓞 K)) : ℂ) ≠ 0 := by simp_all
  have hpow :
      (absNorm (J : Ideal (𝓞 K)) : ℂ) ^ s *
          (absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (-s) = 1 := by
    rw [← Complex.cpow_add s (-s) hn]
    simp
  grind

open Classical in

theorem partialDedekindZeta_eq_normalized_fundamentalConeZeta
    (C : ClassGroup (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    partialDedekindZeta K C s =
      (torsionOrder K : ℂ)⁻¹ *
        (absNorm
          (inverseClassIdealRepresentative K C : Ideal (𝓞 K)) : ℂ) ^ s *
        fundamentalConeZeta K (inverseClassIdealRepresentative K C) s :=
  partialDedekindZeta_eq_normalized_fundamentalConeZeta_of_mk0 K C
    (inverseClassIdealRepresentative K C)
    (mk0_inverseClassIdealRepresentative K C) hs

end DedekindZetaZeroFree.AbelianQuotient.Theta

end
end

/- Upstream module DedekindZetaZeroFree.Theta.Unfolding.MixedConeMellinSummability -/
section

noncomputable section

open NumberField NumberField.InfinitePlace MeasureTheory
open NumberField.mixedEmbedding.fundamentalCone
open DedekindZetaZeroFree.Theta
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K : Type*) [Field K] [NumberField K]

theorem summable_integral_norm_mixedMellinGaussian_idealSet
    (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun a : idealSet K J ↦
      ∫ q : InfinitePlace K → ℝ,
        ‖mixedMellinGaussian K (idealSetElement K J a) s q‖
        ∂Measure.pi (fun _v : InfinitePlace K ↦
          (volume : Measure ℝ).restrict (Set.Ioi 0))) := by
  have hbase := (summable_idealSet_inverseNormPower K J (s := (s.re : ℂ)) hs).norm
  refine (hbase.mul_left ((1 / 2 : ℝ) ^ nrRealPlaces K *
    (1 / 4 : ℝ) ^ nrComplexPlaces K *
    ‖Complex.Gammaℝ (s.re : ℂ)‖ ^ nrRealPlaces K *
    ‖Complex.Gammaℂ (s.re : ℂ)‖ ^ nrComplexPlaces K)).congr fun a ↦ ?_
  rw [integral_norm_mixedMellinGaussian K (idealSetElement K J a) (idealSetElement_ne_zero K J a) s
    (lt_trans zero_lt_one hs)]
  rw [absNorm_idealSetElement K J a]
  rw [← Complex.ofReal_natCast]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (idealSetIntNorm_ne_zero K J a)))]
  simp

theorem hasSum_integral_mixedMellinGaussian_idealSet
    (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun a : idealSet K J ↦
      ∫ q : InfinitePlace K → ℝ,
        mixedMellinGaussian K (idealSetElement K J a) s q
        ∂Measure.pi (fun _v : InfinitePlace K ↦
          (volume : Measure ℝ).restrict (Set.Ioi 0)))
      (((1 / 2 : ℂ) ^ nrRealPlaces K *
          (1 / 4 : ℂ) ^ nrComplexPlaces K *
          Complex.Gammaℝ s ^ nrRealPlaces K *
          Complex.Gammaℂ s ^ nrComplexPlaces K) *
        fundamentalConeZeta K J s) := by
  have h := (hasSum_idealSet_inverseNormPower K J hs).mul_left
    ((1 / 2 : ℂ) ^ nrRealPlaces K *
      (1 / 4 : ℂ) ^ nrComplexPlaces K *
      Complex.Gammaℝ s ^ nrRealPlaces K *
      Complex.Gammaℂ s ^ nrComplexPlaces K)
  refine h.congr_fun fun a ↦ ?_
  rw [integral_mixedMellinGaussian K (idealSetElement K J a) (idealSetElement_ne_zero K J a) s
    (lt_trans zero_lt_one hs)]
  congr 2
  exact_mod_cast absNorm_idealSetElement K J a

end DedekindZetaZeroFree.AbelianQuotient.Theta

end
end

/- Upstream module DedekindZetaZeroFree.Theta.Unfolding.UnitSlabRadialAngularIntegration -/
section

/-
Port of `LeanPool/Odlyzko/CompletedZeta/UnitSlabTranslation.lean`,
`UnitSlabRadial.lean`, and `UnitSlabRadialIntegral.lean` from
https://github.com/LeanPool/lean-pool at exact revision
`68aa6ee63d20ad76bcc15f595adfc72949991f06` (Lean 4.35.0-rc3, ported to rc2).
Original copyright and author attribution are retained above. Released under
Apache 2.0; full license: repository root `LICENSE`.
Source changes are imports, module visibility syntax, and namespace.
-/

noncomputable section

open MeasureTheory NumberField NumberField.InfinitePlace NumberField.Units Set
  dirichletUnitTheorem

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

open DedekindZetaZeroFree.Theta
open mixedEmbedding

variable {K : Type*} [Field K] [NumberField K]

open Classical in

noncomputable def unitCoordinateShiftHom :
    ({w : InfinitePlace K // w ≠ w₀} → ℤ) →+
      mixedEmbedding.realSpace K where
  toFun := unitCoordinateShift
  map_zero' := by
    ext w
    by_cases hw : w = w₀ <;> simp [unitCoordinateShift, hw]
  map_add' z z' := by
    ext w
    by_cases hw : w = w₀ <;> simp [unitCoordinateShift, hw]

open Classical in
@[simp]
theorem unitCoordinateShiftHom_apply
    (z : {w : InfinitePlace K // w ≠ w₀} → ℤ) :
    unitCoordinateShiftHom (K := K) z = unitCoordinateShift z :=
  rfl

open Classical in

noncomputable def unitCoordinateLattice :
    AddSubgroup (mixedEmbedding.realSpace K) :=
  (unitCoordinateShiftHom (K := K)).range

open Classical in
theorem unitCoordinateShift_mem_lattice
    (z : {w : InfinitePlace K // w ≠ w₀} → ℤ) :
    unitCoordinateShift z ∈ unitCoordinateLattice (K := K) :=
  ⟨z, rfl⟩

open Classical in
noncomputable instance countable_unitCoordinateLattice :
    Countable (unitCoordinateLattice (K := K)) :=
  Function.Surjective.countable
    (f := fun z : {w : InfinitePlace K // w ≠ w₀} → ℤ ↦
      (⟨unitCoordinateShift z, unitCoordinateShift_mem_lattice z⟩ :
        unitCoordinateLattice (K := K)))
    (by
      intro g
      obtain ⟨z, hz⟩ := g.prop
      refine ⟨z, Subtype.ext ?_⟩
      simpa using hz)

open Classical in

def unitAngularParamSet (K : Type*) [Field K] [NumberField K] :
    Set ({w : InfinitePlace K // w ≠ w₀} → ℝ) :=
  Set.univ.pi fun _ ↦ Ico 0 1

open Classical in
theorem measurableSet_unitAngularParamSet :
    MeasurableSet (unitAngularParamSet K) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

open Classical in

def unitRadialAngularEquiv :
    mixedEmbedding.realSpace K ≃ᵐ
      (ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ)) where
  toFun y := (y w₀, fun w ↦ y w)
  invFun p w := if hw : w = w₀ then p.1 else p.2 ⟨w, hw⟩
  left_inv y := by
    ext w
    by_cases hw : w = w₀ <;> simp [hw]
  right_inv p := by
    rcases p with ⟨a, u⟩
    apply Prod.ext
    · simp
    · funext w
      simp [w.prop]
  measurable_toFun :=
    (measurable_pi_apply w₀).prodMk (measurable_pi_lambda _ fun w ↦ measurable_pi_apply w.val)
  measurable_invFun := by
    apply measurable_pi_lambda _
    intro w
    change Measurable (fun p : ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ) ↦
      if hw : w = w₀ then p.1 else p.2 ⟨w, hw⟩)
    by_cases hw : w = w₀
    · simpa [hw] using
        (measurable_fst : Measurable (fun p : ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ) ↦ p.1))
    · simpa only [dif_neg hw, Function.comp_def] using
        ((measurable_pi_apply (⟨w, hw⟩ : {w : InfinitePlace K // w ≠ w₀})).comp
          (measurable_snd : Measurable (fun p : ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ) ↦ p.2)))

open Classical in

def unitSlabCoordinates (a : ℝ) (u : {w : InfinitePlace K // w ≠ w₀} → ℝ) :
    mixedEmbedding.realSpace K :=
  (unitRadialAngularEquiv (K := K)).symm (a, u)

open Classical in
@[simp] theorem unitSlabCoordinates_apply_w₀
    (a : ℝ) (u : {w : InfinitePlace K // w ≠ w₀} → ℝ) :
    unitSlabCoordinates a u w₀ = a := by
  simp [unitSlabCoordinates, unitRadialAngularEquiv]

open Classical in
@[simp] theorem unitSlabCoordinates_apply_ne
    (a : ℝ) (u : {w : InfinitePlace K // w ≠ w₀} → ℝ)
    (w : {w : InfinitePlace K // w ≠ w₀}) :
    unitSlabCoordinates a u w = u w := by
  simp [unitSlabCoordinates, unitRadialAngularEquiv, w.prop]

open Classical in
theorem measurePreserving_unitRadialAngularEquiv :
    MeasurePreserving (unitRadialAngularEquiv (K := K)) volume
      ((volume : Measure ℝ).prod
        (volume : Measure ({w : InfinitePlace K // w ≠ w₀} → ℝ))) := by
  letI : Fintype {w : InfinitePlace K // w = w₀} := Unique.fintype
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : InfinitePlace K ↦ ℝ)
    (fun w ↦ w = w₀)
  have he := volume_preserving_piEquivPiSubtypeProd (fun _ : InfinitePlace K ↦ ℝ)
    (fun w ↦ w = w₀)
  rw [Measure.volume_eq_prod] at he
  have hf := (volume_preserving_funUnique {w : InfinitePlace K // w = w₀} ℝ).prod
    (MeasurePreserving.id (volume : Measure ({w : InfinitePlace K // w ≠ w₀} → ℝ)))
  have he' : MeasurePreserving e volume
      ((volume : Measure ({w : InfinitePlace K // w = w₀} → ℝ)).prod
        (volume : Measure ({w : InfinitePlace K // w ≠ w₀} → ℝ))) := by
    convert he using 1 <;> congr 4 <;> exact Subsingleton.elim _ _
  have hdefault : (default : {w : InfinitePlace K // w = w₀}).val = w₀ :=
    (default : {w : InfinitePlace K // w = w₀}).prop
  simpa [unitRadialAngularEquiv, e, Function.comp_def,
    MeasurableEquiv.piEquivPiSubtypeProd, MeasurableEquiv.funUnique,
    MeasurableEquiv.piUnique, Equiv.piEquivPiSubtypeProd, Prod.map, hdefault] using hf.comp he'

open Classical in
theorem unitRadialAngularEquiv_image_radialSlab (s : Set ℝ) :
    (unitRadialAngularEquiv (K := K)) ''
      (unitFundamentalParamSet K ∩ {y | y w₀ ∈ s}) =
        s ×ˢ unitAngularParamSet K := by
  rw [MeasurableEquiv.image_eq_preimage_symm]
  ext p
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_prod]
  change ((unitSlabCoordinates p.1 p.2 ∈ unitFundamentalParamSet K) ∧
    unitSlabCoordinates p.1 p.2 w₀ ∈ s) ↔ _
  rw [unitSlabCoordinates_apply_w₀, mem_unitFundamentalParamSet_iff]
  have hunit : (∀ w : InfinitePlace K, w ≠ w₀ →
      unitSlabCoordinates p.1 p.2 w ∈ Ico (0 : ℝ) 1) ↔ p.2 ∈ unitAngularParamSet K := by
    constructor
    · intro h
      change ∀ w ∈ Set.univ, p.2 w ∈ Ico (0 : ℝ) 1
      intro w _
      simpa using h w w.prop
    · intro h w hw
      have h' : ∀ i : {w : InfinitePlace K // w ≠ w₀}, p.2 i ∈ Ico (0 : ℝ) 1 := by
        simpa [unitAngularParamSet] using h
      simpa [unitSlabCoordinates, unitRadialAngularEquiv, hw] using h' ⟨w, hw⟩
  rw [hunit, and_comm]

open Classical in

theorem integrableOn_radialSlab_iff
    {E : Type*} [NormedAddCommGroup E]
    (f : mixedEmbedding.realSpace K → E) (s : Set ℝ) :
    IntegrableOn f (unitFundamentalParamSet K ∩ {y | y w₀ ∈ s}) ↔
      IntegrableOn (fun p ↦ unitSlabCoordinates (K := K) p.1 p.2 |> f)
        (s ×ˢ unitAngularParamSet K)
        ((volume : Measure ℝ).prod
          (volume : Measure ({w : InfinitePlace K // w ≠ w₀} → ℝ))) := by
  let e := unitRadialAngularEquiv (K := K)
  have he := measurePreserving_unitRadialAngularEquiv (K := K)
  have hpre : e.symm ⁻¹' (unitFundamentalParamSet K ∩ {y | y w₀ ∈ s}) =
      s ×ˢ unitAngularParamSet K := by
    rw [← MeasurableEquiv.image_eq_preimage_symm]
    exact unitRadialAngularEquiv_image_radialSlab s
  have h := (he.symm e).integrableOn_comp_preimage e.symm.measurableEmbedding
    (f := f) (s := unitFundamentalParamSet K ∩ {y | y w₀ ∈ s})
  rw [hpre] at h
  exact h.symm

open Classical in

theorem setIntegral_radialSlab_eq_radialAngular
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : mixedEmbedding.realSpace K → E) (s : Set ℝ)
    (hf : IntegrableOn f (unitFundamentalParamSet K ∩ {y | y w₀ ∈ s})) :
    (∫ y in unitFundamentalParamSet K ∩ {y | y w₀ ∈ s}, f y) =
      ∫ a in s, ∫ u in unitAngularParamSet K, f (unitSlabCoordinates a u) := by
  let e := unitRadialAngularEquiv (K := K)
  have he := measurePreserving_unitRadialAngularEquiv (K := K)
  have hchange := he.setIntegral_image_emb e.measurableEmbedding
    (fun p ↦ f (e.symm p)) (unitFundamentalParamSet K ∩ {y | y w₀ ∈ s})
  rw [unitRadialAngularEquiv_image_radialSlab] at hchange
  change (∫ p in s ×ˢ unitAngularParamSet K, f (e.symm p)
    ∂(volume : Measure ℝ).prod (volume : Measure ({w : InfinitePlace K // w ≠ w₀} → ℝ))) =
    (∫ y in unitFundamentalParamSet K ∩ {y | y w₀ ∈ s}, f (e.symm (e y))) at hchange
  simp only [MeasurableEquiv.symm_apply_apply] at hchange
  rw [← hchange]
  exact setIntegral_prod (fun p ↦ f (e.symm p)) ((integrableOn_radialSlab_iff f s).mp hf)

open Classical in

theorem setIntegral_unitFundamentalParamSet_eq_radialAngular
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : mixedEmbedding.realSpace K → E)
    (hf : IntegrableOn f (unitFundamentalParamSet K)) :
    (∫ y in unitFundamentalParamSet K, f y) =
      ∫ a : ℝ, ∫ u in unitAngularParamSet K, f (unitSlabCoordinates a u) := by
  simpa using setIntegral_radialSlab_eq_radialAngular f Set.univ (by simpa using hf)

end DedekindZetaZeroFree.AbelianQuotient.Theta

end
end

/- Upstream module DedekindZetaZeroFree.Theta.Unfolding.MixedConeMellin -/
section

noncomputable section

open NumberField NumberField.InfinitePlace MeasureTheory
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open DedekindZetaZeroFree.Theta
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K : Type*) [Field K] [NumberField K]

/-!
The change-of-variables and unit-slab helpers below adapt proof code from
LeanPool/lean-pool, commit 68aa6ee63d20ad76bcc15f595adfc72949991f06,
`CompletedZeta/ConeGaussianRadial.lean` and `IdealThetaUnfolding.lean`.
Copyright (c) 2026 The FLT Project. Released under Apache 2.0;
see `DedekindZetaZeroFree/LICENSE`.
-/

def mixedConeRadialKernel (x : K) (s : ℂ) (y : realSpace K) : ℂ :=
  (mixedRadialJacobian K y : ℂ) * mixedMellinGaussian K x s (expMapBasis y)

private theorem mixedCone_expMapBasis_image_univ :
    expMapBasis '' (Set.univ : Set (realSpace K)) =
      Set.univ.pi (fun _ : InfinitePlace K ↦ Set.Ioi (0 : ℝ)) := by
  ext q
  constructor
  · rintro ⟨x, -, rfl⟩
    exact Set.mem_univ_pi.mpr fun w ↦ expMapBasis_pos x w
  · intro hq
    have htarget : q ∈ expMapBasis.target := hq
    exact ⟨expMapBasis.symm q, Set.mem_univ _, expMapBasis.right_inv htarget⟩

private theorem mixedCone_pi_restrict :
    Measure.pi (fun _ : InfinitePlace K ↦ (volume : Measure ℝ).restrict (Set.Ioi 0)) =
      (volume : Measure (realSpace K)).restrict
        (Set.univ.pi (fun _ : InfinitePlace K ↦ Set.Ioi (0 : ℝ))) := by
  rw [← Measure.restrict_pi_pi, ← MeasureTheory.volume_pi]

theorem integral_mixedConeRadialKernel (x : K) (s : ℂ) :
    (∫ y : realSpace K, mixedConeRadialKernel K x s y) =
      ∫ q : realSpace K, mixedMellinGaussian K x s q
        ∂Measure.pi (fun _ : InfinitePlace K ↦
          (volume : Measure ℝ).restrict (Set.Ioi 0)) := by
  rw [mixedCone_pi_restrict, ← mixedCone_expMapBasis_image_univ]
  symm
  convert setIntegral_expMapBasis_image (K := K) MeasurableSet.univ
    (mixedMellinGaussian K x s) using 1
  simp only [MeasureTheory.setIntegral_univ, mixedConeRadialKernel,
    mixedRadialJacobian, smul_eq_mul, Complex.real_smul,
    mul_comm (b := (Module.finrank ℚ K : ℝ))]

theorem integrable_mixedConeRadialKernel {x : K} (hx : x ≠ 0)
    {s : ℂ} (hs : 0 < s.re) : Integrable (mixedConeRadialKernel K x s) := by
  have h := integrable_mixedMellinGaussian K x hx s hs
  rw [mixedCone_pi_restrict, ← mixedCone_expMapBasis_image_univ] at h
  have h' := (integrableOn_expMapBasis_image_iff (K := K) MeasurableSet.univ
    (mixedMellinGaussian K x s)).mp h
  change Integrable (fun y ↦ (mixedRadialJacobian K y : ℂ) *
    mixedMellinGaussian K x s (expMapBasis y))
  simpa only [integrableOn_univ, mixedConeRadialKernel, mixedRadialJacobian,
    smul_eq_mul, Complex.real_smul, mul_comm (b := (Module.finrank ℚ K : ℝ))] using h'

theorem integral_norm_mixedConeRadialKernel (x : K) (s : ℂ) :
    (∫ y : realSpace K, ‖mixedConeRadialKernel K x s y‖) =
      ∫ q : realSpace K, ‖mixedMellinGaussian K x s q‖
        ∂Measure.pi (fun _ : InfinitePlace K ↦
          (volume : Measure ℝ).restrict (Set.Ioi 0)) := by
  classical
  rw [mixedCone_pi_restrict, ← mixedCone_expMapBasis_image_univ]
  symm
  convert setIntegral_expMapBasis_image (K := K) MeasurableSet.univ
    (fun q ↦ ‖mixedMellinGaussian K x s q‖) using 1
  simp only [setIntegral_univ]
  apply integral_congr_ae
  filter_upwards with y
  have hprod : 0 < ∏ v : {v : InfinitePlace K // IsComplex v}, expMapBasis y v.1 :=
    Finset.prod_pos fun _ _ ↦ expMapBasis_pos _ _
  have hreg := Units.regulator_pos K
  have hpos : 0 ≤ mixedRadialJacobian K y := by
    unfold mixedRadialJacobian
    positivity
  rw [mixedConeRadialKernel, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hpos]
  simp only [smul_eq_mul, mixedRadialJacobian,
    mul_comm (b := (Module.finrank ℚ K : ℝ))]

theorem mixedConeRadialKernel_add_unitCoordinateShift
    (x : K) (s : ℂ) (y : realSpace K) (z : unitShiftIndex K) :
    mixedConeRadialKernel K x s (y + unitCoordinateShift z) =
      mixedConeRadialKernel K
        (((fundamentalUnitForShift z : (𝓞 K)ˣ) : K) * x) s y := by
  simp only [mixedConeRadialKernel, mixedRadialJacobian_mul_mixedMellinGaussian]
  have hrad : (y + unitCoordinateShift z) Units.dirichletUnitTheorem.w₀ =
      y Units.dirichletUnitTheorem.w₀ := by
    simp [unitCoordinateShift]
  rw [hrad, expMapBasis_add_unitCoordinateShift, mixedGaussian_mul_unit]
  rfl

theorem hasSum_integral_norm_mixedConeRadialKernel_unitSlab
    (J : (Ideal (𝓞 K))⁰) (a : idealSet K J)
    {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun z : unitShiftIndex K ↦
      ∫ y in unitFundamentalParamSet K,
        ‖mixedConeRadialKernel K
          (((fundamentalUnitForShift z : (𝓞 K)ˣ) : K) * idealSetElement K J a) s y‖)
      (∫ y : realSpace K, ‖mixedConeRadialKernel K (idealSetElement K J a) s y‖) := by
  classical
  let f : realSpace K → ℝ := fun y ↦
    ‖mixedConeRadialKernel K (idealSetElement K J a) s y‖
  have hf : Integrable f :=
    (integrable_mixedConeRadialKernel K (idealSetElement_ne_zero K J a) hs).norm
  have hp := hasSum_integral_iUnion (f := f)
    (fun z : unitShiftIndex K ↦ measurableSet_unitFundamentalTranslate z)
    pairwise_disjoint_unitFundamentalTranslate (by
      rw [iUnion_unitFundamentalTranslate]
      simpa only [integrableOn_univ] using hf)
  have hp' : HasSum (fun z : unitShiftIndex K ↦
      ∫ y in unitFundamentalTranslate z, f y) (∫ y, f y) := by
    simpa only [iUnion_unitFundamentalTranslate, setIntegral_univ] using hp
  refine hp'.congr_fun fun z ↦ ?_
  rw [setIntegral_unitFundamentalTranslate f z]
  apply setIntegral_congr_fun measurableSet_unitFundamentalParamSet
  intro y _
  exact congrArg norm (mixedConeRadialKernel_add_unitCoordinateShift K
    (idealSetElement K J a) s y z).symm

theorem summable_prod_integral_norm_mixedConeRadialKernel_unitSlab
    (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : idealSet K J × unitShiftIndex K ↦
      ∫ y in unitFundamentalParamSet K,
        ‖mixedConeRadialKernel K
          (((fundamentalUnitForShift p.2 : (𝓞 K)ˣ) : K) * idealSetElement K J p.1) s y‖) := by
  classical
  apply (summable_prod_of_nonneg fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _).mpr
  constructor
  · intro a
    exact (hasSum_integral_norm_mixedConeRadialKernel_unitSlab K J a
      (lt_trans zero_lt_one hs)).summable
  · refine (summable_integral_norm_mixedMellinGaussian_idealSet K J hs).congr fun a ↦ ?_
    rw [(hasSum_integral_norm_mixedConeRadialKernel_unitSlab K J a
      (lt_trans zero_lt_one hs)).tsum_eq, integral_norm_mixedConeRadialKernel]

theorem integral_mixedConeRadialKernel_eq_tsum_unitSlab
    {x : K} (hx : x ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    (∫ y : realSpace K, mixedConeRadialKernel K x s y) =
      ∑' z : unitShiftIndex K, ∫ y in unitFundamentalParamSet K,
        mixedConeRadialKernel K (((fundamentalUnitForShift z : (𝓞 K)ˣ) : K) * x) s y := by
  rw [integral_eq_tsum_setIntegral_add_unitCoordinateShift _
    (integrable_mixedConeRadialKernel K hx hs)]
  apply tsum_congr
  intro z
  apply setIntegral_congr_fun measurableSet_unitFundamentalParamSet
  intro y _
  exact mixedConeRadialKernel_add_unitCoordinateShift K x s y z

open Classical in
noncomputable def coneIdealElementShapeMap
    (J : (Ideal (𝓞 K))⁰)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0)
    (x : ↥(J : Ideal (𝓞 K))) :
    shapeIdealLattice K (FractionalIdeal.mk0 K J) q hq :=
  ⟨traceRadialScale K q hq
      (traceEmbedding K (((x : 𝓞 K) : K))),
      (traceRadialScale_traceEmbedding_mem_shapeIdealLattice
        K (FractionalIdeal.mk0 K J) q hq _).2 (by
          rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal]
          exact ⟨x, x.prop, rfl⟩)⟩

theorem coneIdealElementShapeMap_bijective
    (J : (Ideal (𝓞 K))⁰)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    Function.Bijective (coneIdealElementShapeMap K J q hq) := by
  constructor
  · intro x y hxy
    have htrace :
        traceEmbedding K (((x : 𝓞 K) : K)) =
          traceEmbedding K (((y : 𝓞 K) : K)) :=
      (traceRadialScale K q hq).injective (congrArg Subtype.val hxy)
    apply Subtype.ext
    apply RingOfIntegers.coe_injective
    apply mixedEmbedding_injective K
    simpa [traceEmbedding] using congrArg (traceToMixed K) htrace
  · intro v
    have hv :
        (traceRadialScale K q hq).symm (v : mixedEmbedding.euclidean.mixedSpace K) ∈
          traceIdealLattice K (FractionalIdeal.mk0 K J) :=
      v.prop
    obtain ⟨x, hx, hxv⟩ :=
      exists_traceEmbedding_eq_of_mem_traceIdealLattice
        K (FractionalIdeal.mk0 K J) hv
    rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    refine ⟨⟨y, hy⟩, Subtype.ext ?_⟩
    change traceRadialScale K q hq (traceEmbedding K ((y : 𝓞 K) : K)) = v
    simp_all

noncomputable def coneIdealElementShapeEquiv
    (J : (Ideal (𝓞 K))⁰)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    ↥(J : Ideal (𝓞 K)) ≃
      shapeIdealLattice K (FractionalIdeal.mk0 K J) q hq :=
  Equiv.ofBijective (coneIdealElementShapeMap K J q hq)
    (coneIdealElementShapeMap_bijective K J q hq)

@[simp]
theorem coneIdealElementShapeEquiv_coe
    (J : (Ideal (𝓞 K))⁰)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0)
    (x : ↥(J : Ideal (𝓞 K))) :
    ((coneIdealElementShapeEquiv K J q hq x :
        shapeIdealLattice K (FractionalIdeal.mk0 K J) q hq) :
      mixedEmbedding.euclidean.mixedSpace K) =
      traceRadialScale K q hq
        (traceEmbedding K (((x : 𝓞 K) : K))) :=
  by rfl

open Classical in
def coneNonzeroEquivSingletonCompl
    (J : (Ideal (𝓞 K))⁰) :
    nonzeroIdealElement K J ≃
      {x : ↥(J : Ideal (𝓞 K)) // x ∉ ({0} : Finset ↥(J : Ideal (𝓞 K)))} where
  toFun x :=
    ⟨⟨x.1, x.2.1⟩, by
      simp only [Finset.mem_singleton]
      intro hx
      exact x.2.2 (congrArg Subtype.val hx)⟩
  invFun x :=
    ⟨x.1.1, x.1.2, by
      intro hx
      apply x.2
      simp_all⟩
  left_inv x := by
    simp
  right_inv x := by
    apply Subtype.ext
    simp

private theorem coneTheta_eq_one_add_nonzero
    (J : (Ideal (𝓞 K))⁰) (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    fractionalShapeIdealTheta K (FractionalIdeal.mk0 K J) q hq =
      1 + ∑' x : nonzeroIdealElement K J, mixedGaussian K (((x : 𝓞 K) : K)) q := by
  classical
  let f : ↥(J : Ideal (𝓞 K)) → ℂ := fun x ↦ mixedGaussian K (((x : 𝓞 K) : K)) q
  have hsL := summable_latticeTheta
    (shapeIdealLattice K (FractionalIdeal.mk0 K J) q hq) Real.pi_pos
  have hs : Summable f := by
    have h := (Equiv.summable_iff (coneIdealElementShapeEquiv K J q hq)).mpr hsL
    exact h.congr fun x ↦ by
      dsimp only [Function.comp_apply, f]
      rw [coneIdealElementShapeEquiv_coe, ← mixedGaussian_eq_latticeGaussian]
  have heq : fractionalShapeIdealTheta K (FractionalIdeal.mk0 K J) q hq = ∑' x, f x := by
    rw [fractionalShapeIdealTheta, latticeTheta,
      ← (coneIdealElementShapeEquiv K J q hq).tsum_eq]
    apply tsum_congr
    intro x
    rw [coneIdealElementShapeEquiv_coe, ← mixedGaussian_eq_latticeGaussian]
  rw [heq, ← hs.sum_add_tsum_subtype_compl ({0} : Finset ↥(J : Ideal (𝓞 K)))]
  simp only [Finset.sum_singleton]
  have hz : f 0 = 1 := by simp [f, mixedGaussian]
  rw [hz, ← (coneNonzeroEquivSingletonCompl K J).tsum_eq]
  rfl

private theorem coneRadialConstant_ne_zero :
    ((((2 : ℝ)⁻¹ ^ nrComplexPlaces K * (Module.finrank ℚ K : ℝ) *
      Units.regulator K) : ℝ) : ℂ) ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  have hn : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  exact (mul_pos (mul_pos (by positivity) hn) (Units.regulator_pos K)).ne'

private theorem cone_tsum_radialKernel
    (J : (Ideal (𝓞 K))⁰) (s : ℂ) (y : realSpace K) :
    (∑' x : nonzeroIdealElement K J, mixedConeRadialKernel K (((x : 𝓞 K) : K)) s y) =
      (((2 : ℝ)⁻¹ ^ nrComplexPlaces K * (Module.finrank ℚ K : ℝ) *
        Units.regulator K : ℝ) : ℂ) *
      (Complex.exp ((Module.finrank ℚ K : ℂ) * s *
        (y Units.dirichletUnitTheorem.w₀ : ℂ)) *
      (fractionalShapeIdealTheta K (FractionalIdeal.mk0 K J) (expMapBasis y)
        (fun w ↦ ne_of_gt (expMapBasis_pos _ w)) - 1)) := by
  rw [coneTheta_eq_one_add_nonzero]
  simp only [add_sub_cancel_left]
  rw [← mul_assoc, ← tsum_mul_left]
  apply tsum_congr
  intro x
  exact mixedRadialJacobian_mul_mixedMellinGaussian K y (((x : 𝓞 K) : K)) s

private theorem cone_summable_integral_norm
    (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun x : nonzeroIdealElement K J ↦ ∫ y in unitFundamentalParamSet K,
      ‖mixedConeRadialKernel K (((x : 𝓞 K) : K)) s y‖) := by
  rw [← (idealElementMulDecompositionEquiv K J).summable_iff]
  convert summable_prod_integral_norm_mixedConeRadialKernel_unitSlab K J hs using 1
  funext p
  apply setIntegral_congr_fun measurableSet_unitFundamentalParamSet
  intro y _
  rw [idealElementMulDecompositionEquiv_coe]

private theorem cone_integrable_tsum {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} [Countable ι] {F : ι → α → ℂ}
    (hF_int : ∀ i, Integrable (F i) μ)
    (hF_sum : Summable fun i ↦ ∫ a, ‖F i a‖ ∂μ) :
    Integrable (fun a ↦ ∑' i, F i a) μ := by
  let G : ι → α →₁[μ] ℂ := fun i ↦ (hF_int i).toL1 (F i)
  have hnorm (i : ι) : ‖G i‖ = ∫ a, ‖F i a‖ ∂μ := by
    rw [show G i = (hF_int i).toL1 (F i) by rfl,
      Integrable.norm_toL1, integral_norm_eq_lintegral_enorm
        (hF_int i).aestronglyMeasurable]
    simp only [edist_zero_right]
  have hG_norm : Summable fun i ↦ ‖G i‖ := hF_sum.congr fun i ↦ (hnorm i).symm
  have hG_enorm : ∑' i, ‖G i‖ₑ ≠ ⊤ := tsum_enorm_ne_top_iff_summable_norm.mpr hG_norm
  have hcoe : (⇑(∑' i, G i) : α → ℂ) =ᵐ[μ] fun a ↦ ∑' i, F i a := by
    filter_upwards [Lp.coeFn_tsum hG_enorm,
      ae_all_iff.mpr (fun i ↦ (hF_int i).coeFn_toL1)] with a hsum hterm
    exact hsum.trans (tsum_congr fun i ↦ hterm i)
  exact (L1.integrable_coeFn (∑' i, G i)).congr hcoe

theorem integrableOn_fractionalShapeIdealTheta_logMellin
    (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn
      (fun y : realSpace K ↦
        Complex.exp ((Module.finrank ℚ K : ℂ) * s *
          (y Units.dirichletUnitTheorem.w₀ : ℂ)) *
          (fractionalShapeIdealTheta K (FractionalIdeal.mk0 K J)
            (expMapBasis y) (fun w ↦ ne_of_gt (expMapBasis_pos _ w)) - 1))
      (unitFundamentalParamSet K) := by
  classical
  letI := countable_nonzeroIdealElement K J
  have hi (x : nonzeroIdealElement K J) : IntegrableOn
      (mixedConeRadialKernel K (((x : 𝓞 K) : K)) s) (unitFundamentalParamSet K) :=
    (integrable_mixedConeRadialKernel K (RingOfIntegers.coe_ne_zero_iff.mpr x.prop.2)
      (lt_trans zero_lt_one hs)).integrableOn
  have ht := cone_integrable_tsum hi (cone_summable_integral_norm K J hs)
  have hscaled := ht.const_mul (
    ((((2 : ℝ)⁻¹ ^ nrComplexPlaces K * (Module.finrank ℚ K : ℝ) *
      Units.regulator K) : ℝ) : ℂ)⁻¹)
  apply IntegrableOn.congr_fun hscaled _ measurableSet_unitFundamentalParamSet
  intro y _
  dsimp only
  rw [cone_tsum_radialKernel, ← mul_assoc, inv_mul_cancel₀ (coneRadialConstant_ne_zero K), one_mul]

private theorem cone_integral_tsum_radialKernel
    (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    (∫ y in unitFundamentalParamSet K,
      ∑' x : nonzeroIdealElement K J, mixedConeRadialKernel K (((x : 𝓞 K) : K)) s y) =
      ((1 / 2 : ℂ) ^ nrRealPlaces K * (1 / 4 : ℂ) ^ nrComplexPlaces K *
        Complex.Gammaℝ s ^ nrRealPlaces K * Complex.Gammaℂ s ^ nrComplexPlaces K) *
          fundamentalConeZeta K J s := by
  classical
  letI := countable_nonzeroIdealElement K J
  letI := countable_idealSet K J
  have hi (x : nonzeroIdealElement K J) : IntegrableOn
      (mixedConeRadialKernel K (((x : 𝓞 K) : K)) s) (unitFundamentalParamSet K) :=
    (integrable_mixedConeRadialKernel K (RingOfIntegers.coe_ne_zero_iff.mpr x.prop.2)
      (lt_trans zero_lt_one hs)).integrableOn
  rw [← integral_tsum_of_summable_integral_norm hi (cone_summable_integral_norm K J hs),
    ← (idealElementMulDecompositionEquiv K J).tsum_eq]
  have hp : Summable (fun p : idealSet K J × unitShiftIndex K ↦
      ∫ y in unitFundamentalParamSet K,
        mixedConeRadialKernel K
          (((fundamentalUnitForShift p.2 : (𝓞 K)ˣ) : K) * idealSetElement K J p.1) s y) := by
    apply Summable.of_norm_bounded
      (summable_prod_integral_norm_mixedConeRadialKernel_unitSlab K J hs)
    intro p
    exact norm_integral_le_integral_norm _
  have hrewrite : (fun p : idealSet K J × unitShiftIndex K ↦
    ∫ y in unitFundamentalParamSet K,
      mixedConeRadialKernel K (((idealElementMulDecompositionEquiv K J p : 𝓞 K) : K)) s y) =
    (fun p : idealSet K J × unitShiftIndex K ↦
    ∫ y in unitFundamentalParamSet K,
      mixedConeRadialKernel K
        (((fundamentalUnitForShift p.2 : (𝓞 K)ˣ) : K) * idealSetElement K J p.1) s y) := by
    funext p
    apply setIntegral_congr_fun measurableSet_unitFundamentalParamSet
    intro y _
    rw [idealElementMulDecompositionEquiv_coe]
  rw [hrewrite, hp.tsum_prod]
  have hin : (fun a : idealSet K J ↦ ∑' z : unitShiftIndex K,
      ∫ y in unitFundamentalParamSet K,
        mixedConeRadialKernel K
          (((fundamentalUnitForShift z : (𝓞 K)ˣ) : K) * idealSetElement K J a) s y) =
      (fun a : idealSet K J ↦ ∫ q : realSpace K,
        mixedMellinGaussian K (idealSetElement K J a) s q
        ∂Measure.pi (fun _ : InfinitePlace K ↦
          (volume : Measure ℝ).restrict (Set.Ioi 0))) := by
    funext a
    rw [← integral_mixedConeRadialKernel_eq_tsum_unitSlab K
      (idealSetElement_ne_zero K J a) (lt_trans zero_lt_one hs),
      integral_mixedConeRadialKernel]
  rw [hin]
  exact (hasSum_integral_mixedMellinGaussian_idealSet K J hs).tsum_eq

private theorem cone_normalizingCoefficient :
    ((((2 : ℝ)⁻¹ ^ nrComplexPlaces K * (Module.finrank ℚ K : ℝ) *
      Units.regulator K) : ℝ) : ℂ)⁻¹ *
      ((1 / 2 : ℂ) ^ nrRealPlaces K * (1 / 4 : ℂ) ^ nrComplexPlaces K) =
    (2 : ℂ) ^ (-(↑(nrRealPlaces K + nrComplexPlaces K) : ℤ)) /
      ((Module.finrank ℚ K : ℂ) * (Units.regulator K : ℂ)) := by
  push_cast
  rw [zpow_neg, zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)]
  simp only [zpow_natCast]
  have hfour : (1 / 4 : ℂ) = (2 : ℂ)⁻¹ ^ 2 := by norm_num
  rw [hfour, one_div, inv_pow, ← pow_mul, Nat.mul_comm 2, pow_mul]
  simp only [mul_inv_rev, inv_inv, inv_pow]
  field_simp
  <;> ring

theorem setIntegral_fractionalShapeIdealTheta_logMellin
    (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    (∫ y : realSpace K in unitFundamentalParamSet K,
      Complex.exp ((Module.finrank ℚ K : ℂ) * s *
        (y Units.dirichletUnitTheorem.w₀ : ℂ)) *
        (fractionalShapeIdealTheta K (FractionalIdeal.mk0 K J)
          (expMapBasis y) (fun w ↦ ne_of_gt (expMapBasis_pos _ w)) - 1)) =
      (2 : ℂ) ^ (-(↑(nrRealPlaces K + nrComplexPlaces K) : ℤ)) /
        ((Module.finrank ℚ K : ℂ) * (Units.regulator K : ℂ)) *
        Complex.Gammaℝ s ^ nrRealPlaces K *
        Complex.Gammaℂ s ^ nrComplexPlaces K *
        fundamentalConeZeta K J s := by
  have hi := cone_integral_tsum_radialKernel K J hs
  simp_rw [cone_tsum_radialKernel] at hi
  rw [integral_const_mul] at hi
  have hi' := congrArg
    (fun z : ℂ ↦
      ((((2 : ℝ)⁻¹ ^ nrComplexPlaces K * (Module.finrank ℚ K : ℝ) *
        Units.regulator K) : ℝ) : ℂ)⁻¹ * z) hi
  rw [← mul_assoc, inv_mul_cancel₀ (coneRadialConstant_ne_zero K), one_mul] at hi'
  calc
    _ = _ := hi'
    _ = _ := by
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc,
        cone_normalizingCoefficient]

end DedekindZetaZeroFree.AbelianQuotient.Theta

end
end

/- Upstream module DedekindZetaZeroFree.Theta.Profiles.MixedThetaDefinitions -/
section

noncomputable section

open Classical MeasureTheory NumberField NumberField.InfinitePlace
  NumberField.Units NumberField.Units.dirichletUnitTheorem
open NumberField.mixedEmbedding.fundamentalCone
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K : Type*) [Field K] [NumberField K]

abbrev Angular := {v : InfinitePlace K // v ≠ w₀} → ℝ

def angularLift (u : Angular K) : mixedEmbedding.realSpace K :=
  fun v ↦ if h : v = w₀ then 0 else u ⟨v, h⟩

def radialLift (a : ℝ) : mixedEmbedding.realSpace K :=
  fun v ↦ if v = w₀ then a else 0

def angularCube : Set (Angular K) :=
  Set.univ.pi (fun _ ↦ Set.Ico (0 : ℝ) 1)

def mixedThetaCovolume (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : ℝ :=
  (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
    Real.sqrt |(discr K : ℝ)|

def mixedThetaShape (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (t : ℝ) (u : Angular K) : InfinitePlace K → ℝ :=
  expMapBasis (angularLift K u +
    radialLift K ((Real.log t - Real.log (mixedThetaCovolume K I)) /
      (Module.finrank ℚ K : ℝ)))

def mixedRadialTheta (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (t : ℝ) (u : Angular K) : ℂ :=
  fractionalShapeIdealTheta K I (mixedThetaShape K I t u)
    (fun v ↦ ne_of_gt (expMapBasis_pos _ v))

def mixedAngularAverage (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ) : ℂ :=
  ∫ u in angularCube K, mixedRadialTheta K I t u

def mixedNegAngularAverage (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ) : ℂ :=
  ∫ u in angularCube K, mixedRadialTheta K I t (-u)

def alpha : ℝ :=
  (2 : ℝ) ^ (nrRealPlaces K + nrComplexPlaces K) * regulator K /
    (torsionOrder K : ℝ)

end DedekindZetaZeroFree.AbelianQuotient.Theta

end
end

/- Upstream module DedekindZetaZeroFree.HarmonicAnalysis.Schwartz.UniformGaussianTail -/
section

namespace DedekindZetaZeroFree

theorem thetaUniformGaussianTail
    {ι : Type*} [Countable ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} (x : ι → E) (S : Set H) (F : ℝ → H → ι → ℂ)
    (P c p η : ℝ) (hP : 0 < P) (hc : 0 < c) (hp : 0 < p) (hη : 0 < η)
    (hgap : ∀ i, η ≤ ‖x i‖)
    (hsum : Summable (fun i => Real.exp (-(c / 2) * ‖x i‖ ^ 2)))
    (hbound : ∀ t : ℝ, 1 ≤ t → ∀ h ∈ S, ∀ i,
      ‖F t h i‖ ≤ P * Real.exp (-c * t ^ p * ‖x i‖ ^ 2)) :
    ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ, 1 ≤ t → ∀ h ∈ S,
      Summable (F t h) ∧
        ‖∑' i, F t h i‖ ≤ A * Real.exp (-(c * η ^ 2 / 2) * t ^ p) := by
  set G : ι → ℝ := fun i => Real.exp (-(c / 2) * ‖x i‖ ^ 2) with hG
  have hGsum : Summable G := by simpa only [hG] using hsum
  have hGnonneg : ∀ i, 0 ≤ G i := fun i => by rw [hG]; exact Real.exp_nonneg _
  have hGtsum : 0 ≤ ∑' i, G i := tsum_nonneg hGnonneg
  have hc2 : 0 ≤ c / 2 := by positivity
  refine ⟨P * (1 + ∑' i, G i), mul_pos hP (by linarith), ?_⟩
  intro t ht h hh
  have htp : 1 ≤ t ^ p := Real.one_le_rpow ht hp.le
  set E' : ℝ := Real.exp (-(c * η ^ 2 / 2) * t ^ p) with hE'
  have hE'pos : 0 < E' := Real.exp_pos _
  have hpoint : ∀ i, ‖F t h i‖ ≤ (P * E') * G i := by
    intro i
    have hxnonneg : 0 ≤ ‖x i‖ := norm_nonneg _
    have hη2 : η ^ 2 ≤ ‖x i‖ ^ 2 := by nlinarith [hη.le, hgap i, hxnonneg]
    have hexp_eq : Real.exp (-c * t ^ p * ‖x i‖ ^ 2)
        = Real.exp (-(c / 2) * t ^ p * ‖x i‖ ^ 2)
          * Real.exp (-(c / 2) * t ^ p * ‖x i‖ ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hle1 : Real.exp (-(c / 2) * t ^ p * ‖x i‖ ^ 2) ≤ E' := by
      rw [hE', Real.exp_le_exp]
      have hmul : (c / 2) * t ^ p * η ^ 2 ≤ (c / 2) * t ^ p * ‖x i‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hη2 (by positivity)
      have heq : (c * η ^ 2 / 2) * t ^ p = (c / 2) * t ^ p * η ^ 2 := by ring
      linarith [hmul, heq]
    have hle2 : Real.exp (-(c / 2) * t ^ p * ‖x i‖ ^ 2) ≤ G i := by
      rw [hG, Real.exp_le_exp]
      have hA : 0 ≤ (c / 2) * ‖x i‖ ^ 2 := mul_nonneg hc2 (sq_nonneg _)
      have h1 : (c / 2) * ‖x i‖ ^ 2 * (t ^ p - 1) ≥ 0 :=
        mul_nonneg hA (by linarith)
      nlinarith [h1]
    have hprod : Real.exp (-c * t ^ p * ‖x i‖ ^ 2) ≤ E' * G i := by
      rw [hexp_eq]
      exact mul_le_mul hle1 hle2 (Real.exp_nonneg _) hE'pos.le
    calc ‖F t h i‖ ≤ P * Real.exp (-c * t ^ p * ‖x i‖ ^ 2) := hbound t ht h hh i
      _ ≤ P * (E' * G i) := mul_le_mul_of_nonneg_left hprod hP.le
      _ = (P * E') * G i := by ring
  have hsumPE : Summable (fun i => (P * E') * G i) := hGsum.mul_left (P * E')
  have hnormsum : Summable (fun i => ‖F t h i‖) :=
    Summable.of_norm_bounded hsumPE fun i => by simpa using hpoint i
  have hFsum : Summable (F t h) := hnormsum.of_norm
  refine ⟨hFsum, ?_⟩
  have step1 : ‖∑' i, F t h i‖ ≤ ∑' i, ‖F t h i‖ := norm_tsum_le_tsum_norm hnormsum
  have step2 : ∑' i, ‖F t h i‖ ≤ ∑' i, (P * E') * G i :=
    hnormsum.tsum_le_tsum hpoint hsumPE
  have step3 : ∑' i, (P * E') * G i = (P * E') * ∑' i, G i := tsum_mul_left
  have step4 : (P * E') * ∑' i, G i ≤ (P * (1 + ∑' i, G i)) * E' := by
    have hPE : 0 ≤ P * E' := mul_nonneg hP.le hE'pos.le
    nlinarith [hPE]
  calc ‖∑' i, F t h i‖ ≤ ∑' i, ‖F t h i‖ := step1
    _ ≤ ∑' i, (P * E') * G i := step2
    _ = (P * E') * ∑' i, G i := step3
    _ ≤ (P * (1 + ∑' i, G i)) * E' := step4
    _ = (P * (1 + ∑' i, G i)) * Real.exp (-(c * η ^ 2 / 2) * t ^ p) := by rw [hE']

end DedekindZetaZeroFree
end

/- Upstream module DedekindZetaZeroFree.Geometry.TranslatedLatticeGap -/
section

namespace DedekindZetaZeroFree

theorem thetaTranslateGap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] (z : E) :
    ∃ η : ℝ, 0 < η ∧ ∀ ℓ : L, z + (ℓ : E) ≠ 0 → η ≤ ‖z + (ℓ : E)‖ := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  have hdisc : IsDiscrete ((L : Set E)) := DiscreteTopology.isDiscrete
  have hclosed : IsClosed ((L : Set E)) :=
    AddSubgroup.isClosed_of_discrete (H := L.toAddSubgroup)

  have hbdd : Bornology.IsBounded (Metric.closedBall (0 : E) (1 + ‖z‖)) :=
    Metric.isBounded_closedBall
  have hSfin : Set.Finite ({x : E | x ∈ (L : Set E) ∧ ‖z + x‖ ≤ 1}) := by
    refine (Metric.finite_isBounded_inter_isClosed hdisc hbdd hclosed).subset ?_
    intro x hx
    refine ⟨?_, hx.1⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖x‖ ≤ ‖z + x‖ + ‖z‖ := by
      have := norm_sub_le (z + x) z
      simpa using this
    linarith [hx.2]
  have hfin : Set.Finite ({ℓ : L | ‖z + (ℓ : E)‖ ≤ 1} : Set L) :=
    (hSfin.preimage_embedding (Function.Embedding.subtype (· ∈ (L : Set E)))).subset
      (by intro ℓ hℓ; exact ⟨ℓ.2, hℓ⟩)
  rcases Set.eq_empty_or_nonempty
      ({ℓ : L | z + (ℓ : E) ≠ 0 ∧ ‖z + (ℓ : E)‖ ≤ 1} : Set L) with hempty | hne
  ·
    refine ⟨1, one_pos, fun ℓ hℓ => ?_⟩
    by_contra hcon
    have h2 : ‖z + (ℓ : E)‖ ≤ 1 := le_of_lt (not_le.mp hcon)
    have hmem : ℓ ∈ ({ℓ : L | z + (ℓ : E) ≠ 0 ∧ ‖z + (ℓ : E)‖ ≤ 1} : Set L) := ⟨hℓ, h2⟩
    rw [hempty] at hmem
    exact hmem
  · have hfin' : ({ℓ : L | z + (ℓ : E) ≠ 0 ∧ ‖z + (ℓ : E)‖ ≤ 1} : Set L).Finite :=
      hfin.subset (by intro ℓ hℓ; exact hℓ.2)
    obtain ⟨b, hb, hmin⟩ :=
      Set.exists_min_image _ (fun ℓ : L => ‖z + (ℓ : E)‖) hfin' hne
    refine ⟨min 1 ‖z + (b : E)‖, lt_min one_pos (norm_pos_iff.mpr hb.1), fun ℓ hℓ => ?_⟩
    by_cases h2 : ‖z + (ℓ : E)‖ ≤ 1
    · have hmem : ℓ ∈ ({ℓ : L | z + (ℓ : E) ≠ 0 ∧ ‖z + (ℓ : E)‖ ≤ 1} : Set L) :=
        ⟨hℓ, h2⟩
      exact (min_le_right _ _).trans (hmin ℓ hmem)
    · exact (min_le_left _ _).trans (le_of_lt (not_le.mp h2))

end DedekindZetaZeroFree
end

/- Upstream module DedekindZetaZeroFree.Theta.Profiles.UniformMixedThetaTail -/
section

noncomputable section

open Classical NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding.fundamentalCone
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K : Type*) [Field K] [NumberField K]

private theorem continuous_angularLift : Continuous (angularLift K) := by
  apply continuous_pi
  intro v
  by_cases h : v = NumberField.Units.dirichletUnitTheorem.w₀
  · simpa [angularLift, h] using (continuous_const : Continuous (fun _ : Angular K => (0 : ℝ)))
  · simpa [angularLift, h] using (continuous_apply (⟨v,h⟩ : {v : InfinitePlace K // v ≠ NumberField.Units.dirichletUnitTheorem.w₀}))
private theorem continuous_radialLift : Continuous (radialLift K) := by
  apply continuous_pi
  intro v
  by_cases h : v = NumberField.Units.dirichletUnitTheorem.w₀
  · change Continuous (fun x : ℝ => if v = NumberField.Units.dirichletUnitTheorem.w₀ then x else 0)
    simp only [if_pos h]
    fun_prop
  · simpa [radialLift, h] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
private theorem continuousOn_shape (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
  ContinuousOn (fun p : ℝ × Angular K => mixedThetaShape K I p.1 p.2)
    (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  apply (continuous_expMapBasis K).comp_continuousOn
  apply ((continuous_angularLift K).comp continuous_snd).continuousOn.add
  apply (continuous_radialLift K).comp_continuousOn
  apply ContinuousOn.div_const
  apply ContinuousOn.sub _ continuousOn_const
  apply Real.continuousOn_log.comp continuous_fst.continuousOn
  intro p hp
  exact ne_of_gt hp.1
private theorem continuous_scale_family :
  Continuous (fun p : (InfinitePlace K → ℝ) × NumberField.mixedEmbedding.euclidean.mixedSpace K =>
    (traceToMixed K).symm (NumberField.mixedEmbedding.mixedSpaceOfRealSpace p.1 * traceToMixed K p.2)) := by
  apply (traceToMixed K).symm.continuous.comp
  apply Continuous.mul _ ((traceToMixed K).continuous.comp continuous_snd)
  exact (NumberField.mixedEmbedding.mixedSpaceOfRealSpace (K := K)).continuous.comp continuous_fst
private theorem uniform_lower_scale
    (T : Set (InfinitePlace K → ℝ)) (hT : IsCompact T)
    (hpos : ∀ q ∈ T, ∀ v, q v ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ q, ∀ hq : q ∈ T, ∀ x : NumberField.mixedEmbedding.euclidean.mixedSpace K,
      d * ‖x‖ ≤ ‖traceRadialScale K q (hpos q hq) x‖ := by
  let E := NumberField.mixedEmbedding.euclidean.mixedSpace K
  let F : (InfinitePlace K → ℝ) × E → E := fun p =>
    (traceToMixed K).symm (NumberField.mixedEmbedding.mixedSpaceOfRealSpace p.1 * traceToMixed K p.2)
  have hc : IsCompact (T ×ˢ Metric.sphere (0 : E) 1) := hT.prod (isCompact_sphere _ _)
  obtain ⟨d, hd, hbound⟩ := hc.exists_forall_le' (continuous_scale_family K).norm.continuousOn (a := 0) (by
    intro p hp
    have heq : F p = traceRadialScale K p.1 (hpos _ hp.1) p.2 := by
      apply (traceToMixed K).injective
      simp [F, traceToMixed_traceRadialScale]
    change 0 < ‖F p‖
    rw [heq, norm_pos_iff]
    intro hz
    have : p.2 = 0 := (traceRadialScale K p.1 (hpos _ hp.1)).injective (by simpa using hz)
    have hs : dist p.2 0 = 1 := hp.2
    rw [this, dist_self] at hs
    norm_num at hs)
  refine ⟨d, hd, ?_⟩
  intro q hq x
  by_cases hx : x = 0
  · simp [hx]
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy : ‖(‖x‖⁻¹ : ℝ) • x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hnorm.ne']
  have hb := hbound (q, (‖x‖⁻¹ : ℝ) • x) ⟨hq, by simpa [Metric.mem_sphere, dist_eq_norm] using hy⟩
  have heq : F (q, (‖x‖⁻¹ : ℝ) • x) = traceRadialScale K q (hpos q hq) ((‖x‖⁻¹ : ℝ) • x) := by
    apply (traceToMixed K).injective
    simp [F, traceToMixed_traceRadialScale]
  change d ≤ ‖F (q, (‖x‖⁻¹ : ℝ) • x)‖ at hb
  rw [heq, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))] at hb
  calc
    d * ‖x‖ ≤ (‖x‖⁻¹ * ‖traceRadialScale K q (hpos q hq) x‖) * ‖x‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
    _ = _ := by field_simp
private theorem theta_tsum_fixed (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ v, q v ≠ 0) :
    fractionalShapeIdealTheta K I q hq =
      ∑' x : traceIdealLattice K I, latticeGaussian Real.pi (traceRadialScale K q hq x) := by
  let e : traceIdealLattice K I ≃ shapeIdealLattice K I q hq := {
    toFun := fun x => ⟨traceRadialScale K q hq x, by
      change (traceRadialScale K q hq).symm (traceRadialScale K q hq x) ∈ traceIdealLattice K I
      simpa using x.prop⟩
    invFun := fun x => ⟨(traceRadialScale K q hq).symm x, x.prop⟩
    left_inv := fun x => by ext; simp
    right_inv := fun x => by ext; simp }
  exact (e.tsum_eq (fun x => latticeGaussian Real.pi (x : NumberField.mixedEmbedding.euclidean.mixedSpace K))).symm

private theorem shape_radial (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (t : ℝ) (ht : 0 < t) (u : Angular K) :
    mixedThetaShape K I t u = t ^ (1 / (Module.finrank ℚ K : ℝ)) • mixedThetaShape K I 1 u := by
  let n : ℝ := Module.finrank ℚ K
  have hshape (s : ℝ) : mixedThetaShape K I s u =
      Real.exp ((Real.log s - Real.log (mixedThetaCovolume K I)) / n) • expMapBasis (angularLift K u) := by
    rw [mixedThetaShape, expMapBasis_apply'']
    congr 1
    · simp [angularLift, radialLift, n]
    · congr 1
      funext v
      by_cases hv : v = NumberField.Units.dirichletUnitTheorem.w₀
      · simp [angularLift, radialLift, hv]
      · simp [angularLift, radialLift, hv]
  rw [hshape t, hshape 1, smul_smul, Real.rpow_def_of_pos ht, ← Real.exp_add]
  congr 2
  simp only [Real.log_one]
  ring
set_option maxHeartbeats 800000 in
private theorem scale_shape_radial (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (t : ℝ) (ht : 0 < t) (u : Angular K)
    (x : NumberField.mixedEmbedding.euclidean.mixedSpace K) :
    traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) x =
    t ^ (1 / (Module.finrank ℚ K : ℝ)) •
      traceRadialScale K (mixedThetaShape K I 1 u) (fun v => ne_of_gt (expMapBasis_pos _ v)) x := by
  apply (traceToMixed K).injective
  simp only [traceToMixed_traceRadialScale, map_smul]
  rw [shape_radial K I t ht u, map_smul, smul_mul_assoc]

set_option maxHeartbeats 3000000 in

theorem mixedRadialTheta_uniform_exponential_tail
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (S : Set (Angular K)) (hS : IsCompact S) :
    ∃ B b : ℝ, 0 < B ∧ 0 < b ∧
      ∀ t : ℝ, 1 ≤ t → ∀ u ∈ S,
        ‖mixedRadialTheta K I t u - 1‖ ≤
          B * Real.exp (-b * t ^ (2 / (Module.finrank ℚ K : ℝ))) := by
  let L := traceIdealLattice K I
  let E := NumberField.mixedEmbedding.euclidean.mixedSpace K
  let X := {x : L // x ≠ 0}
  let T := (mixedThetaShape K I 1) '' S
  have hT : IsCompact T := by
    apply hS.image_of_continuousOn
    change ContinuousOn (fun u => expMapBasis (angularLift K u + radialLift K ((Real.log 1 - Real.log (mixedThetaCovolume K I)) / (Module.finrank ℚ K : ℝ)))) S
    exact ((continuous_expMapBasis K).comp ((continuous_angularLift K).add continuous_const)).continuousOn
  have hn : ∀ q ∈ T, ∀ v, q v ≠ 0 := by
    intro q hq v
    obtain ⟨u, hu, rfl⟩ := hq
    exact ne_of_gt (expMapBasis_pos _ _)
  obtain ⟨d, hd, hb⟩ := uniform_lower_scale K T hT hn
  obtain ⟨η, hη, hgap⟩ := DedekindZetaZeroFree.thetaTranslateGap L (0 : E)
  let c := Real.pi * d ^ 2
  let p := 2 / (Module.finrank ℚ K : ℝ)
  have hc : 0 < c := mul_pos Real.pi_pos (sq_pos_of_pos hd)
  have hp : 0 < p := div_pos (by norm_num) (Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K)))
  let F : ℝ → Angular K → X → ℂ := fun t u x => latticeGaussian Real.pi
    (traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) (x.val : E))
  have hs : Summable (fun x : X => Real.exp (-(c / 2) * ‖(x.val : E)‖ ^ 2)) := by
    have hh := ((summable_latticeGaussian L (half_pos hc)).norm).subtype (fun x => x ≠ 0)
    change Summable (fun x : {x : L // x ≠ 0} => Real.exp (-(c / 2) * ‖(x.val : E)‖ ^ 2))
    simpa only [Function.comp_def, norm_latticeGaussian] using hh
  have hg : ∀ x : X, η ≤ ‖(x.val : E)‖ := by
    intro x
    have hxx : (x.val : E) ≠ 0 := fun hz => x.prop (Subtype.ext hz)
    have hgg := hgap x.val (by simpa only [zero_add] using hxx)
    simpa only [zero_add] using hgg
  have hbound : ∀ t : ℝ, 1 ≤ t → ∀ u ∈ S, ∀ x : X,
      ‖F t u x‖ ≤ 1 * Real.exp (-c * t ^ p * ‖(x.val : E)‖ ^ 2) := by
    intro t ht u hu x
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
    change ‖latticeGaussian Real.pi _‖ ≤ _
    rw [norm_latticeGaussian, scale_shape_radial K I t ht0 u, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), mul_pow, one_mul]
    have hpow : (t ^ (1 / (Module.finrank ℚ K : ℝ))) ^ 2 = t ^ p := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht0.le]
      congr 1
      dsimp [p]
      ring
    rw [hpow]
    apply Real.exp_le_exp.mpr
    have hh := hb _ ⟨u, hu, rfl⟩ (x.val : E)
    have hh2 : d ^ 2 * ‖(x.val : E)‖ ^ 2 ≤
        ‖traceRadialScale K (mixedThetaShape K I 1 u) (fun v => ne_of_gt (expMapBasis_pos _ v)) (x.val : E)‖ ^ 2 := by
      simpa only [mul_pow] using (sq_le_sq₀ (mul_nonneg hd.le (norm_nonneg _)) (norm_nonneg _)).mpr hh
    have hmm := mul_le_mul_of_nonneg_left hh2 (mul_nonneg Real.pi_pos.le (Real.rpow_nonneg ht0.le p))
    dsimp [c]
    nlinarith [hmm]
  obtain ⟨B, hB, hres⟩ := DedekindZetaZeroFree.thetaUniformGaussianTail
    (fun x : X => (x.val : E)) S F 1 c p η one_pos hc hp hη hg hs hbound
  refine ⟨B, c * η ^ 2 / 2, hB, div_pos (mul_pos hc (sq_pos_of_pos hη)) (by norm_num), ?_⟩
  intro t ht u hu
  have hres' := hres t ht u hu
  have hfull : Summable (fun x : L => latticeGaussian Real.pi
      (traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) (x : E))) := by
    let e : L ≃ shapeIdealLattice K I (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) := {
      toFun := fun x => ⟨traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) x, by
        change (traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v))).symm (traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) x) ∈ traceIdealLattice K I
        rw [ContinuousLinearEquiv.symm_apply_apply]
        exact x.prop⟩
      invFun := fun x => ⟨(traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v))).symm x, x.prop⟩
      left_inv := fun x => by ext; simp
      right_inv := fun x => by ext; simp }
    exact e.summable_iff.mpr (summable_latticeGaussian _ Real.pi_pos)
  have heq : mixedRadialTheta K I t u - 1 = ∑' x : X, F t u x := by
    rw [mixedRadialTheta, theta_tsum_fixed]
    have hh := hfull.tsum_subtype_add_tsum_subtype_compl ({0} : Set L)
    have hsingle : (∑' x : ↥({0} : Set L), latticeGaussian Real.pi (traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) (x.val : E))) = latticeGaussian Real.pi (traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) (0 : L)) :=
      tsum_singleton (0 : L) (fun x : L => latticeGaussian Real.pi (traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) (x : E)))
    rw [hsingle] at hh
    have hz : latticeGaussian Real.pi (traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) (0 : L)) = 1 := by
      simp [latticeGaussian]
    rw [hz] at hh
    have he : (∑' x : ↥({0} : Set L)ᶜ, latticeGaussian Real.pi (traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) (x.val : E))) = ∑' x : X, F t u x := by
      rfl
    rw [he] at hh
    exact sub_eq_iff_eq_add.mpr (by simpa [add_comm] using hh.symm)
  rw [heq]
  exact hres'.2

theorem mixedRadialTheta_hasSumUniformlyOn
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (a b' : ℝ) (ha : 0 < a) (hab : a ≤ b')
    (S : Set (Angular K)) (hS : IsCompact S) :
    HasSumUniformlyOn
      (fun (x : ↥(traceIdealLattice K I)) (p : ℝ × Angular K) ↦
        latticeGaussian Real.pi
          (traceRadialScale K (mixedThetaShape K I p.1 p.2)
            (fun v ↦ ne_of_gt (expMapBasis_pos _ v))
            (x : NumberField.mixedEmbedding.euclidean.mixedSpace K)))
      (fun p : ℝ × Angular K ↦ mixedRadialTheta K I p.1 p.2)
      (Set.Icc a b' ×ˢ S) := by
  let C := Set.Icc a b' ×ˢ S
  have hC : IsCompact C := isCompact_Icc.prod hS
  have hsub : C ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ := fun p hp => ⟨lt_of_lt_of_le ha hp.1.1, Set.mem_univ _⟩
  have hc := (continuousOn_shape K I).mono hsub
  let T := (fun p : ℝ × Angular K => mixedThetaShape K I p.1 p.2) '' C
  have hT : IsCompact T := hC.image_of_continuousOn hc
  have hn : ∀ q ∈ T, ∀ v, q v ≠ 0 := by
    intro q hq v
    obtain ⟨p, hp, rfl⟩ := hq
    exact ne_of_gt (expMapBasis_pos _ _)
  obtain ⟨d, hd, hb⟩ := uniform_lower_scale K T hT hn
  have hs := (summable_latticeGaussian (traceIdealLattice K I) (mul_pos Real.pi_pos (sq_pos_of_pos hd))).norm
  have heq : (fun p : ℝ × Angular K => mixedRadialTheta K I p.1 p.2) =
    (fun p => ∑' x : traceIdealLattice K I, latticeGaussian Real.pi
      (traceRadialScale K (mixedThetaShape K I p.1 p.2) (fun v => ne_of_gt (expMapBasis_pos _ v)) x)) := by
    funext p
    exact theta_tsum_fixed K I _ _
  rw [heq]
  apply HasSumUniformlyOn.of_norm_le_summable hs
  intro x p hp
  rw [norm_latticeGaussian, norm_latticeGaussian]
  apply Real.exp_le_exp.mpr
  have hb' := hb _ ⟨p, hp, rfl⟩ x
  have hsquare : d ^ 2 * ‖(x : NumberField.mixedEmbedding.euclidean.mixedSpace K)‖ ^ 2 ≤
    ‖traceRadialScale K (mixedThetaShape K I p.1 p.2) (fun v => ne_of_gt (expMapBasis_pos _ v)) x‖ ^ 2 := by
    have hh := sq_le_sq₀ (mul_nonneg hd.le (norm_nonneg (x : NumberField.mixedEmbedding.euclidean.mixedSpace K))) (norm_nonneg (traceRadialScale K (mixedThetaShape K I p.1 p.2) (fun v => ne_of_gt (expMapBasis_pos _ v)) x))
    simpa only [mul_pow] using hh.mpr hb'
  nlinarith [Real.pi_pos]

private theorem continuousOn_summand (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (x : traceIdealLattice K I) : ContinuousOn
      (fun p : ℝ × Angular K => latticeGaussian Real.pi
        (traceRadialScale K (mixedThetaShape K I p.1 p.2) (fun v => ne_of_gt (expMapBasis_pos _ v)) x))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  have heq : (fun p : ℝ × Angular K => traceRadialScale K (mixedThetaShape K I p.1 p.2) (fun v => ne_of_gt (expMapBasis_pos _ v)) x) =
    (fun p => (traceToMixed K).symm (NumberField.mixedEmbedding.mixedSpaceOfRealSpace (mixedThetaShape K I p.1 p.2) * traceToMixed K x)) := by
    funext p
    apply (traceToMixed K).injective
    simp [traceToMixed_traceRadialScale]
  have hgauss : Continuous (latticeGaussian Real.pi (E := NumberField.mixedEmbedding.euclidean.mixedSpace K)) := by
    unfold latticeGaussian
    fun_prop
  apply hgauss.comp_continuousOn
  rw [heq]
  apply (traceToMixed K).symm.continuous.comp_continuousOn
  apply ContinuousOn.mul _ continuousOn_const
  exact NumberField.mixedEmbedding.mixedSpaceOfRealSpace.continuous.comp_continuousOn (continuousOn_shape K I)

theorem continuousOn_mixedRadialTheta
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ContinuousOn (fun p : ℝ × Angular K ↦ mixedRadialTheta K I p.1 p.2)
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Angular K))) := by
  intro p hp
  have hpp : 0 < p.1 := hp.1
  let a := p.1 / 2
  let b := p.1 + 1
  let S := Metric.closedBall p.2 1
  have ha : 0 < a := half_pos hp.1
  have hab : a ≤ b := by dsimp [a, b]; linarith [hpp]
  have hc : ContinuousOn (fun p : ℝ × Angular K => mixedRadialTheta K I p.1 p.2) (Set.Icc a b ×ˢ S) := by
    apply (mixedRadialTheta_hasSumUniformlyOn K I a b ha hab S (isCompact_closedBall _ _)).tendstoUniformlyOn.continuousOn
    apply Filter.Eventually.frequently
    apply Filter.Eventually.of_forall
    intro n
    apply continuousOn_finsetSum
    intro x hx
    apply (continuousOn_summand K I x).mono
    intro q hq
    exact ⟨lt_of_lt_of_le ha hq.1.1, Set.mem_univ _⟩
  apply (hc.continuousAt ?_).continuousWithinAt
  rw [show p = (p.1, p.2) from rfl, nhds_prod_eq]
  exact Filter.Eventually.prod_mk (Icc_mem_nhds (by dsimp [a]; linarith [hpp]) (by dsimp [b]; linarith)) (Metric.closedBall_mem_nhds _ (by norm_num : (0 : ℝ) < 1))

end DedekindZetaZeroFree.AbelianQuotient.Theta

end
end

/- Upstream module DedekindZetaZeroFree.Theta.Profiles.AngularAverageRegularityAndDecay -/
section

noncomputable section

open Classical MeasureTheory NumberField
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K : Type*) [Field K] [NumberField K]

def angularBox : Set (Angular K) :=
  Set.univ.pi (fun _ ↦ Set.Icc (0 : ℝ) 1)

private theorem compact_angularBox : IsCompact (angularBox K) :=
  isCompact_univ_pi (fun _ ↦ isCompact_Icc)

private theorem cube_subset_box : angularCube K ⊆ angularBox K := by
  intro u hu i hi
  exact ⟨(hu i hi).1, (hu i hi).2.le⟩

private theorem measurable_cube : MeasurableSet (angularCube K) :=
  MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ico)

private theorem volume_cube : volume (angularCube K) = 1 := by
  simp [angularCube, Real.volume_pi_Ico]

private theorem continuous_slice (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (t : ℝ) (ht : 0 < t) : Continuous (mixedRadialTheta K I t) := by
  change Continuous ((fun p : ℝ × Angular K ↦ mixedRadialTheta K I p.1 p.2) ∘
    (fun u : Angular K ↦ (t, u)))
  exact (continuousOn_mixedRadialTheta K I).comp_continuous
    (show Continuous (fun u : Angular K ↦ (t, u)) from
      continuous_const.prodMk continuous_id) (fun _ ↦ ⟨ht, Set.mem_univ _⟩)

theorem integrableOn_mixedRadialTheta
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ) (ht : 0 < t) :
    IntegrableOn (fun u ↦ mixedRadialTheta K I t u) (angularCube K) := by
  exact ((continuous_slice K I t ht).continuousOn.integrableOn_compact
    (compact_angularBox K)).mono_set (cube_subset_box K)

theorem integrableOn_mixedRadialTheta_neg
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ) (ht : 0 < t) :
    IntegrableOn (fun u ↦ mixedRadialTheta K I t (-u)) (angularCube K) := by
  exact (((continuous_slice K I t ht).comp continuous_neg).continuousOn.integrableOn_compact
    (compact_angularBox K)).mono_set (cube_subset_box K)

theorem integral_one_angularCube :
    (∫ _u in angularCube K, (1 : ℂ)) = 1 := by
  simp [setIntegral_const, volume_cube K, Measure.real]

theorem mixedAngularAverage_sub_one
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ) (ht : 0 < t) :
    mixedAngularAverage K I t - 1 =
      ∫ u in angularCube K, (mixedRadialTheta K I t u - 1) := by
  rw [integral_sub (integrableOn_mixedRadialTheta K I t ht)
    (integrableOn_const (by simp [volume_cube K])), integral_one_angularCube]
  rfl

theorem mixedNegAngularAverage_sub_one
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ) (ht : 0 < t) :
    mixedNegAngularAverage K I t - 1 =
      ∫ u in angularCube K, (mixedRadialTheta K I t (-u) - 1) := by
  rw [integral_sub (integrableOn_mixedRadialTheta_neg K I t ht)
    (integrableOn_const (by simp [volume_cube K])), integral_one_angularCube]
  rfl

private theorem continuousOn_average
    (f : ℝ × Angular K → ℂ)
    (hf : ContinuousOn f (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) :
    ContinuousOn (fun t ↦ ∫ u in angularCube K, f (t, u)) (Set.Ioi (0 : ℝ)) := by
  intro t ht
  change 0 < t at ht
  have hslice : ∀ x : ℝ, 0 < x → Continuous (fun u : Angular K ↦ f (x, u)) := by
    intro x hx
    change Continuous (f ∘ (fun u : Angular K ↦ (x, u)))
    exact hf.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ ↦ ⟨hx, Set.mem_univ _⟩)
  have hcp := (isCompact_Icc : IsCompact (Set.Icc (t / 2) (t + 1))).prod
    (compact_angularBox K)
  have hsub : Set.Icc (t / 2) (t + 1) ×ˢ angularBox K ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ := by
    intro p hp
    exact ⟨lt_of_lt_of_le (by linarith) hp.1.1, Set.mem_univ _⟩
  obtain ⟨M, hM⟩ := hcp.bddAbove_image (hf.mono hsub).norm
  have hnb : Set.Ioo (t / 2) (t + 1) ∈ nhds t := Ioo_mem_nhds (by linarith) (by linarith)
  have hc : ContinuousAt (fun x ↦ ∫ u in angularCube K, f (x, u)) t := by
    apply continuousAt_of_dominated (bound := fun _ ↦ M)
    · filter_upwards [hnb] with x hx
      exact (hslice x (by have := hx.1; linarith)).aestronglyMeasurable
    · filter_upwards [hnb] with x hx
      filter_upwards [ae_restrict_mem (measurable_cube K)] with u hu
      exact hM (Set.mem_image_of_mem _ ⟨⟨hx.1.le, hx.2.le⟩, cube_subset_box K hu⟩)
    · exact integrableOn_const (by simp [volume_cube K])
    · filter_upwards with u
      have hrad : ContinuousOn (fun x ↦ f (x, u)) (Set.Ioi (0 : ℝ)) := by
        change ContinuousOn (f ∘ (fun x : ℝ ↦ (x, u))) _
        exact hf.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun x hx ↦ ⟨hx, Set.mem_univ _⟩)
      exact hrad.continuousAt (isOpen_Ioi.mem_nhds ht)
  exact hc.continuousWithinAt

theorem locallyIntegrableOn_mixedAngularAverage
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    LocallyIntegrableOn (mixedAngularAverage K I) (Set.Ioi (0 : ℝ)) := by
  exact (continuousOn_average K _ (continuousOn_mixedRadialTheta K I)).locallyIntegrableOn
    measurableSet_Ioi

theorem locallyIntegrableOn_mixedNegAngularAverage
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    LocallyIntegrableOn (mixedNegAngularAverage K I) (Set.Ioi (0 : ℝ)) := by
  have hf : ContinuousOn (fun p : ℝ × Angular K ↦ mixedRadialTheta K I p.1 (-p.2))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
    change ContinuousOn ((fun p : ℝ × Angular K ↦ mixedRadialTheta K I p.1 p.2) ∘
      (fun p : ℝ × Angular K ↦ (p.1, -p.2))) _
    exact (continuousOn_mixedRadialTheta K I).comp
      (continuous_fst.prodMk continuous_snd.neg).continuousOn (fun p hp ↦ ⟨hp.1, trivial⟩)
  exact (continuousOn_average K _ hf).locallyIntegrableOn measurableSet_Ioi

private theorem exp_rpow_isBigO (b p r : ℝ) (hb : 0 < b) (hp : 0 < p) :
    Asymptotics.IsBigO Filter.atTop (fun t : ℝ ↦ Real.exp (-b * t ^ p))
      (fun t : ℝ ↦ t ^ r) := by
  have h := ((isLittleO_exp_neg_mul_rpow_atTop hb (r / p)).comp_tendsto
    (tendsto_rpow_atTop hp)).isBigO
  apply h.congr' (Filter.Eventually.of_forall (fun _ ↦ rfl))
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  change (t ^ p) ^ (r / p) = t ^ r
  rw [← Real.rpow_mul ht, mul_div_cancel₀ r hp.ne']

private theorem integral_centered_isBigO
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (q : Angular K → Angular K)
    (hq : Continuous q) (r : ℝ) :
    Asymptotics.IsBigO Filter.atTop
      (fun t : ℝ ↦ ∫ u in angularCube K, (mixedRadialTheta K I t (q u) - 1))
      (fun t : ℝ ↦ t ^ r) := by
  obtain ⟨B, b, hB, hb, htail⟩ := mixedRadialTheta_uniform_exponential_tail K I
    (q '' angularBox K) ((compact_angularBox K).image hq)
  have hbound : Asymptotics.IsBigO Filter.atTop
      (fun t : ℝ ↦ ∫ u in angularCube K, (mixedRadialTheta K I t (q u) - 1))
      (fun t : ℝ ↦ Real.exp (-b * t ^ (2 / (Module.finrank ℚ K : ℝ)))) := by
    apply Asymptotics.IsBigO.of_bound B
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (by simp [volume_cube K])
      (fun u hu ↦ htail t ht (q u) (Set.mem_image_of_mem q (cube_subset_box K hu)))
    simpa [Measure.real, volume_cube K, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using h
  exact hbound.trans (exp_rpow_isBigO b _ r hb
    (div_pos (by norm_num) (Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K)))))

theorem mixedAngularAverage_isBigO_rpow
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (r : ℝ) :
    Asymptotics.IsBigO Filter.atTop
      (fun t : ℝ ↦ mixedAngularAverage K I t - 1)
      (fun t : ℝ ↦ t ^ r) := by
  apply (integral_centered_isBigO K I id continuous_id r).congr'
    _ (Filter.Eventually.of_forall (fun _ ↦ rfl))
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  exact (mixedAngularAverage_sub_one K I t ht).symm

theorem mixedNegAngularAverage_isBigO_rpow
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (r : ℝ) :
    Asymptotics.IsBigO Filter.atTop
      (fun t : ℝ ↦ mixedNegAngularAverage K I t - 1)
      (fun t : ℝ ↦ t ^ r) := by
  apply (integral_centered_isBigO K I (fun u ↦ -u) continuous_neg r).congr'
    _ (Filter.Eventually.of_forall (fun _ ↦ rfl))
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  exact (mixedNegAngularAverage_sub_one K I t ht).symm

end DedekindZetaZeroFree.AbelianQuotient.Theta

end
end

/- Upstream module DedekindZetaZeroFree.LFunctions.Dedekind.IdealClassThetaMellin -/
section

noncomputable section

open MeasureTheory NumberField NumberField.InfinitePlace
open NumberField.Units.dirichletUnitTheorem NumberField.mixedEmbedding
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

private theorem exp_weight (s : ℂ) (x : ℝ) :
    (Real.exp x : ℂ) * (Real.exp x : ℂ) ^ (s - 1) = Complex.exp (s * x) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos x).ne'),
    ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp, Complex.ofReal_exp,
    ← Complex.exp_add]
  congr 1
  ring
private theorem log_mellin (f : ℝ → ℂ) (s : ℂ) {c n : ℝ} (hc : 0 < c) (hn : 0 < n)
    (hi : Integrable (fun a : ℝ ↦ Complex.exp ((n : ℂ) * s * a) * f (c * Real.exp (n * a)))) :
    HasMellin f s ((n : ℂ) * (c : ℂ) ^ s *
      ∫ a : ℝ, Complex.exp ((n : ℂ) * s * a) * f (c * Real.exp (n * a))) := by
  let h := fun a : ℝ ↦ Complex.exp ((n : ℂ) * s * a) * f (c * Real.exp (n * a))
  let g := fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * f t
  have heq (x : ℝ) : Real.exp x • g (Real.exp x) =
      (c : ℂ) ^ s * h ((x - Real.log c) / n) := by
    have ha : n * ((x - Real.log c) / n) = x - Real.log c := by field_simp
    have ht : c * Real.exp (n * ((x - Real.log c) / n)) = Real.exp x := by
      rw [ha, Real.exp_sub, Real.exp_log hc]
      field_simp
    dsimp [g, h]
    rw [ht, ← mul_assoc, exp_weight,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne'),
      ← Complex.ofReal_log hc.le, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hn.ne']
    <;> ring
  have hj : Integrable (fun x : ℝ ↦ h ((x - Real.log c) / n)) :=
    (hi.comp_div hn.ne').comp_sub_right (Real.log c)
  have hconv : MellinConvergent f s := by
    apply (PisanoDensityCompat.integrable_comp_exp g).mp
    simpa only [heq] using hj.const_mul ((c : ℂ) ^ s)
  refine ⟨hconv, ?_⟩
  change (∫ t in Set.Ioi 0, g t) = _
  rw [← PisanoDensityCompat.integral_comp_exp g]
  simp_rw [heq]
  rw [integral_const_mul, integral_sub_right_eq_self (fun x : ℝ ↦ h (x / n))]
  rw [Measure.integral_comp_div]
  simp only [abs_of_pos hn, Complex.real_smul]
  dsimp [h]
  ring
private theorem slab_coords (K : Type*) [Field K] [NumberField K]
    (a : ℝ) (u : Angular K) :
    unitSlabCoordinates (K := K) a u = angularLift K u + radialLift K a := by
  classical
  ext w
  by_cases hw : w = w₀ <;> simp [unitSlabCoordinates, unitRadialAngularEquiv,
    angularLift, radialLift, hw]

private theorem cov_pos (K : Type*) [Field K] [NumberField K]
    (J : (Ideal (𝓞 K))⁰) : 0 < mixedThetaCovolume K (FractionalIdeal.mk0 K J) := by
  unfold mixedThetaCovolume
  rw [FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm]
  have hJ := Ideal.absNorm_ne_zero_of_nonZeroDivisors J
  have hd : (discr K : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero K
  positivity

private theorem class_centered_mellin (K : Type) [Field K] [NumberField K]
    (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    HasMellin (fun t : ℝ ↦ mixedAngularAverage K (FractionalIdeal.mk0 K J) t - 1) s
      ((Module.finrank ℚ K : ℂ) *
        (mixedThetaCovolume K (FractionalIdeal.mk0 K J) : ℂ) ^ s *
        ((2 : ℂ) ^ (-(↑(nrRealPlaces K + nrComplexPlaces K) : ℤ)) /
          ((Module.finrank ℚ K : ℂ) * (Units.regulator K : ℂ)) *
          Complex.Gammaℝ s ^ nrRealPlaces K * Complex.Gammaℂ s ^ nrComplexPlaces K *
          fundamentalConeZeta K J s)) := by
  classical
  let I := FractionalIdeal.mk0 K J
  let n : ℝ := Module.finrank ℚ K
  let c := mixedThetaCovolume K I
  let F := fun y : realSpace K ↦ Complex.exp ((n : ℂ) * s * (y w₀ : ℂ)) *
    (fractionalShapeIdealTheta K I (NumberField.mixedEmbedding.fundamentalCone.expMapBasis y)
      (fun w ↦ ne_of_gt (NumberField.mixedEmbedding.fundamentalCone.expMapBasis_pos _ w)) - 1)
  have hn : 0 < n := by dsimp [n]; exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
  have hc : 0 < c := cov_pos K J
  have hi : IntegrableOn F (DedekindZetaZeroFree.Theta.unitFundamentalParamSet K) :=
    integrableOn_fractionalShapeIdealTheta_logMellin K J hs
  have hip : Integrable (fun p : ℝ × Angular K ↦ F (unitSlabCoordinates p.1 p.2))
      ((volume : Measure ℝ).prod ((volume : Measure (Angular K)).restrict (angularCube K))) := by
    have h := (integrableOn_radialSlab_iff F Set.univ).mp (by simpa using hi)
    unfold IntegrableOn at h
    rw [← Measure.prod_restrict, Measure.restrict_univ] at h
    exact h
  have hcoord (a : ℝ) (u : Angular K) :
      fractionalShapeIdealTheta K I
        (NumberField.mixedEmbedding.fundamentalCone.expMapBasis (unitSlabCoordinates a u))
        (fun w ↦ ne_of_gt (NumberField.mixedEmbedding.fundamentalCone.expMapBasis_pos _ w)) =
        mixedRadialTheta K I (c * Real.exp (n * a)) u := by
    have ht : (Real.log (c * Real.exp (n * a)) - Real.log c) / n = a := by
      rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]
      field_simp
      ring
    unfold mixedRadialTheta
    congr 1
    unfold mixedThetaShape
    change _ = NumberField.mixedEmbedding.fundamentalCone.expMapBasis
      (angularLift K u + radialLift K ((Real.log (c * Real.exp (n * a)) - Real.log c) / n))
    rw [ht, slab_coords]
  have hinner (a : ℝ) : (∫ u in angularCube K, F (unitSlabCoordinates a u)) =
      Complex.exp ((n : ℂ) * s * a) * (mixedAngularAverage K I (c * Real.exp (n * a)) - 1) := by
    have ht : 0 < c * Real.exp (n * a) := mul_pos hc (Real.exp_pos _)
    rw [mixedAngularAverage_sub_one K I _ ht, ← integral_const_mul]
    apply setIntegral_congr_fun (measurableSet_unitAngularParamSet (K := K))
    intro u hu
    dsimp [F]
    rw [unitSlabCoordinates_apply_w₀, hcoord]
  have havg := hip.integral_prod_left
  have hi' : Integrable (fun a : ℝ ↦ Complex.exp ((n : ℂ) * s * a) *
      (mixedAngularAverage K I (c * Real.exp (n * a)) - 1)) := by
    simpa only [hinner] using havg
  have hm := log_mellin (fun t ↦ mixedAngularAverage K I t - 1) s hc hn hi'
  have hint := setIntegral_unitFundamentalParamSet_eq_radialAngular F hi
  change (∫ y in DedekindZetaZeroFree.Theta.unitFundamentalParamSet K, F y) =
    ∫ a : ℝ, ∫ u in angularCube K, F (unitSlabCoordinates a u) at hint
  simp only [hinner] at hint
  rw [← hint] at hm
  have hcone := setIntegral_fractionalShapeIdealTheta_logMellin K J hs
  change (∫ y in DedekindZetaZeroFree.Theta.unitFundamentalParamSet K, F y) = _ at hcone
  rw [hcone] at hm
  exact hm
private theorem cov_cpow (K : Type) [Field K] [NumberField K]
    (J : (Ideal (𝓞 K))⁰) (s : ℂ) :
    (mixedThetaCovolume K (FractionalIdeal.mk0 K J) : ℂ) ^ s =
      (Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ^ s *
        (((|discr K| : ℤ) : ℂ) ^ (s / 2)) := by
  have hN : 0 < (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors J)
  have hD : 0 < |(discr K : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  unfold mixedThetaCovolume
  rw [FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm]
  rw [Complex.ofReal_mul, Rat.cast_natCast]
  change (((Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) : ℂ) *
    (Real.sqrt |(discr K : ℝ)| : ℂ)) ^ s = _
  rw [Complex.mul_cpow_ofReal_nonneg hN.le (Real.sqrt_nonneg _)]
  congr 1
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hD).ne'),
    ← Complex.ofReal_log (Real.sqrt_nonneg _), Real.log_sqrt hD.le]
  have hd : ((|discr K| : ℤ) : ℂ) = Complex.ofReal |(discr K : ℝ)| := by norm_cast
  rw [hd, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hD.ne'),
    ← Complex.ofReal_log hD.le]
  congr 1
  push_cast
  ring

private theorem normalized_calibration (K : Type) [Field K] [NumberField K]
    (C : ClassGroup (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    (alpha K : ℂ) *
      ((Module.finrank ℚ K : ℂ) *
        (mixedThetaCovolume K (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C)) : ℂ) ^ s *
        ((2 : ℂ) ^ (-(↑(nrRealPlaces K + nrComplexPlaces K) : ℤ)) /
          ((Module.finrank ℚ K : ℂ) * (Units.regulator K : ℂ)) *
          Complex.Gammaℝ s ^ nrRealPlaces K * Complex.Gammaℂ s ^ nrComplexPlaces K *
          fundamentalConeZeta K (inverseClassIdealRepresentative K C) s)) =
        zetaGammaFactor K s * partialDedekindZeta K C s := by
  have hn : (Module.finrank ℚ K : ℂ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have hr : (Units.regulator K : ℂ) ≠ 0 := by
    exact_mod_cast (Units.regulator_pos K).ne'
  have hw : (Units.torsionOrder K : ℂ) ≠ 0 := by
    exact_mod_cast Units.torsionOrder_ne_zero K
  rw [partialDedekindZeta_eq_normalized_fundamentalConeZeta K C hs,
    cov_cpow K _ s]
  unfold alpha zetaGammaFactor
  push_cast
  rw [← Nat.cast_add (R := ℤ), zpow_neg, zpow_natCast]
  field_simp [hn, hr, hw]
  <;> ring

theorem hasMellin_classTheta (K : Type) [Field K] [NumberField K]
    (C : ClassGroup (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    HasMellin
      (fun t : ℝ ↦ (alpha K : ℂ) *
        (mixedAngularAverage K
          (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C)) t - 1))
      s (zetaGammaFactor K s * partialDedekindZeta K C s) := by
  have hm := class_centered_mellin K (inverseClassIdealRepresentative K C) hs
  have hscalar := hasMellin_const_smul hm.1 (alpha K : ℂ)
  change HasMellin _ s ((alpha K : ℂ) * _) at hscalar
  rw [hm.2, normalized_calibration K C hs] at hscalar
  exact hscalar

end DedekindZetaZeroFree.AbelianQuotient.Theta

end
end

/- Upstream module DedekindZetaZeroFree.Theta.Profiles.CenteredPoissonSummation -/
section

noncomputable section

open Classical MeasureTheory NumberField
open NumberField.mixedEmbedding.fundamentalCone
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K : Type*) [Field K] [NumberField K]

open NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem

private theorem centeredCovolume_pos (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    0 < mixedThetaCovolume K I := by
  have hI : 0 < FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) :=
    lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm
      (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero I)))
  have hd : 0 < |(discr K : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  exact mul_pos (by exact_mod_cast hI) (Real.sqrt_pos.mpr hd)

private theorem centeredShape_prod (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (t : ℝ) (ht : 0 < t) (u : Angular K) :
    (∏ w : {w : InfinitePlace K // IsReal w}, mixedThetaShape K I t u w.1) *
      ∏ w : {w : InfinitePlace K // IsComplex w}, (mixedThetaShape K I t u w.1)^2 =
        t / mixedThetaCovolume K I := by
  have hn : (Module.finrank ℚ K : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have hp := prod_expMapBasis_pow (angularLift K u +
    radialLift K ((Real.log t - Real.log (mixedThetaCovolume K I)) /
      (Module.finrank ℚ K : ℝ)))
  rw [prod_eq_prod_mul_prod] at hp
  simp only [mult_isReal, mult_isComplex, pow_one] at hp
  change _ = _ at hp
  rw [show (angularLift K u + radialLift K
      ((Real.log t - Real.log (mixedThetaCovolume K I)) /
        (Module.finrank ℚ K : ℝ))) w₀ =
      (Real.log t - Real.log (mixedThetaCovolume K I)) /
        (Module.finrank ℚ K : ℝ) by simp [angularLift, radialLift]] at hp
  rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hn, Real.exp_sub,
    Real.exp_log ht, Real.exp_log (centeredCovolume_pos K I)] at hp
  exact hp

theorem covolume_shapeIdealLattice_mixedThetaShape
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ) (ht : 0 < t) (u : Angular K) :
    ZLattice.covolume
      (shapeIdealLattice K I (mixedThetaShape K I t u)
        (fun v ↦ ne_of_gt (expMapBasis_pos _ v))) volume = t := by
  rw [covolume_shapeIdealLattice, centeredShape_prod K I t ht u,
    abs_of_pos (div_pos ht (centeredCovolume_pos K I))]
  exact div_mul_cancel₀ t (ne_of_gt (centeredCovolume_pos K I))

private theorem centeredCovolume_dual (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    mixedThetaCovolume K (traceDualIdealUnit K I) = (mixedThetaCovolume K I)⁻¹ := by
  have hI : (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≠ 0 := by
    exact_mod_cast (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero I))
  have hd : |(discr K : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast discr_ne_zero K)
  have hs := Real.sq_sqrt (abs_nonneg (discr K : ℝ))
  have hs0 : Real.sqrt |(discr K : ℝ)| ≠ 0 := by
    exact ne_of_gt (Real.sqrt_pos.mpr (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hd)))
  unfold mixedThetaCovolume
  rw [absNorm_traceDualIdealUnit, absNorm_traceDual_one]
  push_cast
  rw [mul_inv_rev]
  field_simp
  nlinarith [hs]

private theorem centeredShape_inverse (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (t : ℝ) (u : Angular K) :
    (fun w ↦ (mixedThetaShape K I (1 / t) u w)⁻¹) =
      mixedThetaShape K (traceDualIdealUnit K I) t (-u) := by
  have hx : angularLift K (-u) + radialLift K
      ((Real.log t - Real.log (mixedThetaCovolume K (traceDualIdealUnit K I))) /
        (Module.finrank ℚ K : ℝ)) =
      -(angularLift K u + radialLift K
        ((Real.log (1 / t) - Real.log (mixedThetaCovolume K I)) /
          (Module.finrank ℚ K : ℝ))) := by
    rw [centeredCovolume_dual, one_div, Real.log_inv, Real.log_inv]
    ext w
    simp only [Pi.add_apply, Pi.neg_apply, angularLift, radialLift]
    split_ifs <;> simp <;> ring
  unfold mixedThetaShape
  rw [hx, expMapBasis_apply, expMapBasis_apply, map_neg]
  ext w
  simp [expMap_apply, Real.exp_neg]

theorem mixedRadialTheta_poisson
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ) (ht : 0 < t) (u : Angular K) :
    mixedRadialTheta K I (1 / t) u =
      (t : ℂ) * mixedRadialTheta K (traceDualIdealUnit K I) t (-u) := by
  unfold mixedRadialTheta
  rw [fractionalShapeIdealTheta_poissonSummation,
    covolume_shapeIdealLattice_mixedThetaShape K I (1 / t) (one_div_pos.mpr ht) u]
  have hq := centeredShape_inverse K I t u
  simp_rw [hq]
  simp [NNReal.smul_def, Real.toNNReal_of_nonneg (le_of_lt (one_div_pos.mpr ht)),
    max_eq_left (le_of_lt (inv_pos.mpr ht)), ht.ne']

theorem mixedAngularAverage_poisson
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ) (ht : 0 < t) :
    mixedAngularAverage K I (1 / t) =
      (t : ℂ) * mixedNegAngularAverage K (traceDualIdealUnit K I) t := by
  unfold mixedAngularAverage mixedNegAngularAverage
  simp_rw [mixedRadialTheta_poisson K I t ht]
  exact integral_const_mul _ _

end DedekindZetaZeroFree.AbelianQuotient.Theta

end
end

/- Upstream module DedekindZetaZeroFree.Theta.Profiles.MixedThetaFunctionalEquationPair -/
section

noncomputable section

open Classical NumberField
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

theorem mixedThetaPair_primal_integrable (K : Type) [Field K] [NumberField K] :
    MeasureTheory.LocallyIntegrableOn (fun t ↦ (alpha K : ℂ) *
      ∑ C : ClassGroup (𝓞 K), mixedAngularAverage K
        (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C)) t) (Set.Ioi 0) := by
  apply (MeasureTheory.locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).mpr
  intro s hs hsc
  apply MeasureTheory.Integrable.const_mul
  apply MeasureTheory.integrable_finsetSum
  intro C _
  exact (locallyIntegrableOn_mixedAngularAverage K
    (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C))).integrableOn_compact_subset
      hs hsc

theorem mixedThetaPair_dual_integrable (K : Type) [Field K] [NumberField K] :
    MeasureTheory.LocallyIntegrableOn (fun t ↦ (alpha K : ℂ) *
      ∑ C : ClassGroup (𝓞 K), mixedNegAngularAverage K
        (traceDualIdealUnit K
          (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C))) t) (Set.Ioi 0) := by
  apply (MeasureTheory.locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).mpr
  intro s hs hsc
  apply MeasureTheory.Integrable.const_mul
  apply MeasureTheory.integrable_finsetSum
  intro C _
  exact (locallyIntegrableOn_mixedNegAngularAverage K
    (traceDualIdealUnit K
      (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C)))).integrableOn_compact_subset
        hs hsc

def mixedThetaPair (K : Type) [Field K] [NumberField K] : WeakFEPair ℂ where
  f := fun t ↦ (alpha K : ℂ) *
    ∑ C : ClassGroup (𝓞 K),
      mixedAngularAverage K
        (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C)) t
  g := fun t ↦ (alpha K : ℂ) *
    ∑ C : ClassGroup (𝓞 K),
      mixedNegAngularAverage K
        (traceDualIdealUnit K
          (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C))) t
  k := 1
  ε := 1
  f₀ := (alpha K : ℂ) * (Fintype.card (ClassGroup (𝓞 K)) : ℂ)
  g₀ := (alpha K : ℂ) * (Fintype.card (ClassGroup (𝓞 K)) : ℂ)
  hk := by norm_num
  hε := by norm_num
  hf_int := mixedThetaPair_primal_integrable K
  hg_int := mixedThetaPair_dual_integrable K
  h_feq := by
    intro x hx
    simp only [Real.rpow_one, one_mul, smul_eq_mul]
    simp_rw [mixedAngularAverage_poisson K _ x hx]
    rw [← Finset.mul_sum]
    ring
  hf_top := by
    intro r
    have h := (Asymptotics.IsBigO.sum (s := Finset.univ)
      (fun C _ ↦ mixedAngularAverage_isBigO_rpow K
        (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C)) r)).const_mul_left
          (alpha K : ℂ)
    simpa only [Finset.sum_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, mul_sub] using h
  hg_top := by
    intro r
    have h := (Asymptotics.IsBigO.sum (s := Finset.univ)
      (fun C _ ↦ mixedNegAngularAverage_isBigO_rpow K
        (traceDualIdealUnit K
          (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C))) r)).const_mul_left
            (alpha K : ℂ)
    simpa only [Finset.sum_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, mul_sub] using h

@[simp] theorem mixedThetaPair_k (K : Type) [Field K] [NumberField K] :
    (mixedThetaPair K).k = 1 := rfl

end DedekindZetaZeroFree.AbelianQuotient.Theta

end
end

/- Upstream module DedekindZetaZeroFree.LFunctions.Dedekind.MixedThetaPairMellin -/
section

noncomputable section

open Classical NumberField
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

private lemma mixedThetaPair_f (K : Type) [Field K] [NumberField K] :
    (mixedThetaPair K).f = fun t => (alpha K : ℂ) *
      ∑ C : ClassGroup (𝓞 K),
        mixedAngularAverage K
          (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C)) t := rfl

private lemma mixedThetaPair_f0 (K : Type) [Field K] [NumberField K] :
    (mixedThetaPair K).f₀ = (alpha K : ℂ) * (Fintype.card (ClassGroup (𝓞 K)) : ℂ) := rfl

private lemma hasMellin_finset_sum {s : ℂ} {ι : Type*} (t : Finset ι)
    (f : ι → ℝ → ℂ) (m : ι → ℂ)
    (h : ∀ i ∈ t, HasMellin (f i) s (m i)) :
    HasMellin (fun x => ∑ i ∈ t, f i x) s (∑ i ∈ t, m i) := by
  classical
  induction t using Finset.induction with
  | empty =>
      constructor
      · show MeasureTheory.IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • (0 : ℂ)) (Set.Ioi 0)
        simpa using (MeasureTheory.integrableOn_zero
          (f := fun _ : ℝ => (0 : ℂ)) (s := Set.Ioi 0) (μ := volume))
      · simp [mellin]
  | insert a t ha ih =>
      have hfa := h a (Finset.mem_insert_self a t)
      have hft : ∀ i ∈ t, HasMellin (f i) s (m i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
      have ih' := ih hft
      have hadd := hasMellin_add hfa.1 ih'.1
      rw [hfa.2, ih'.2] at hadd
      convert hadd using 2
      · exact Finset.sum_insert ha
      · exact Finset.sum_insert ha

theorem hasMellin_mixedThetaPair (K : Type) [Field K] [NumberField K]
    {s : ℂ} (hs : 1 < s.re) :
    HasMellin (fun t : ℝ ↦ (mixedThetaPair K).f t - (mixedThetaPair K).f₀)
      s (zetaGammaFactor K s * NumberField.dedekindZeta K s) := by

  have hfun : (fun t : ℝ ↦ (mixedThetaPair K).f t - (mixedThetaPair K).f₀) =
      (fun t => ∑ C : ClassGroup (𝓞 K), (alpha K : ℂ) *
        (mixedAngularAverage K
          (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C)) t - 1)) := by
    rw [mixedThetaPair_f, mixedThetaPair_f0]
    funext t
    conv_rhs => rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    ring
  rw [hfun]

  have h := hasMellin_finset_sum (Finset.univ : Finset (ClassGroup (𝓞 K)))
    (fun C t => (alpha K : ℂ) *
      (mixedAngularAverage K
        (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C)) t - 1))
    (fun C => zetaGammaFactor K s * partialDedekindZeta K C s)
    (fun C _ => hasMellin_classTheta K C hs)

  rw [show (∑ C : ClassGroup (𝓞 K), zetaGammaFactor K s * partialDedekindZeta K C s)
      = zetaGammaFactor K s * NumberField.dedekindZeta K s by
    rw [← Finset.mul_sum, sum_partialDedekindZeta K hs]] at h
  exact h

end DedekindZetaZeroFree.AbelianQuotient.Theta

end
end

/- Upstream module DedekindZetaZeroFree.LFunctions.Dedekind.MixedThetaMellinModel -/
section

namespace DedekindZetaZeroFree.AbelianQuotient

theorem zeta_mixedThetaModel (K : Type) [Field K] [NumberField K] :
    ∃ P : WeakFEPair ℂ, P.k = 1 ∧
      ∀ s : ℂ, 1 < s.re →
        HasMellin (fun t : ℝ => P.f t - P.f₀) s
          (zetaGammaFactor K s * NumberField.dedekindZeta K s) := by
  refine ⟨Theta.mixedThetaPair K, Theta.mixedThetaPair_k K, ?_⟩
  intro s hs
  exact Theta.hasMellin_mixedThetaPair K hs

end DedekindZetaZeroFree.AbelianQuotient
end

/- Upstream module DedekindZetaZeroFree.Nonvanishing.Mellin.WeakFunctionalEquationUncompletion -/
section

namespace DedekindZetaZeroFree.AbelianQuotient

theorem weakFE_uncompletion (P : WeakFEPair ℂ) (hk : P.k = 1)
    (q u : ℂ → ℂ) (hq : Differentiable ℂ q) (hu : Differentiable ℂ u)
    (hqu : ∀ s : ℂ, q s = s * u s) :
    let f : ℂ → ℂ := fun s =>
      q s * P.Λ₀ s - u s * P.f₀ - q s * (P.ε / (1 - s)) * P.g₀
    DifferentiableOn ℂ f ({1}ᶜ : Set ℂ) ∧
      ∀ s : ℂ, s ≠ 0 → s ≠ 1 → f s = q s * P.Λ s := by
  have hd : DifferentiableOn ℂ (fun s : ℂ => P.ε / (1 - s)) ({1}ᶜ : Set ℂ) := by
    refine DifferentiableOn.div ?_ ?_ ?_
    · exact differentiableOn_const P.ε
    · exact (differentiableOn_const 1).sub differentiableOn_id
    · intro x hx
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
      exact fun h => hx (sub_eq_zero.mp h).symm
  have h1 : DifferentiableOn ℂ (fun s => q s * P.Λ₀ s) ({1}ᶜ : Set ℂ) :=
    (hq.differentiableOn.mono (Set.subset_univ _)).mul
      (P.differentiable_Λ₀.differentiableOn.mono (Set.subset_univ _))
  have h2 : DifferentiableOn ℂ (fun s => u s * P.f₀) ({1}ᶜ : Set ℂ) :=
    (hu.differentiableOn.mono (Set.subset_univ _)).mul_const _
  have h3 : DifferentiableOn ℂ (fun s => q s * (P.ε / (1 - s)) * P.g₀) ({1}ᶜ : Set ℂ) :=
    ((hq.differentiableOn.mono (Set.subset_univ _)).mul hd).mul_const _
  constructor
  · exact (h1.sub h2).sub h3
  · intro s hs0 hs1
    dsimp only
    rw [WeakFEPair.Λ, hk]
    simp only [smul_eq_mul]
    push_cast
    have hqs : q s * (1 / s) = u s := by rw [hqu s]; field_simp
    rw [mul_sub, mul_sub]
    have e2 : q s * (1 / s * P.f₀) = u s * P.f₀ := by rw [← mul_assoc, hqs]
    have e3 : q s * (P.ε / (1 - s) * P.g₀) = q s * (P.ε / (1 - s)) * P.g₀ := by
      rw [mul_assoc]
    rw [e2, e3]

end DedekindZetaZeroFree.AbelianQuotient
end

/- Upstream module DedekindZetaZeroFree.LFunctions.Dedekind.HolomorphicContinuation -/
section

namespace DedekindZetaZeroFree.AbelianQuotient

end DedekindZetaZeroFree.AbelianQuotient
end

/-!
The local logarithm inequality and boundary argument adapt the proof of
DirichletCharacter.LFunction_ne_zero_of_re_eq_one from Mathlib's
Mathlib/NumberTheory/LSeries/Nonvanishing.lean at the pinned revision.
-/
namespace PisanoMoree.Dedekind

open Complex Filter Asymptotics NumberField IsDedekindDomain DedekindZetaZeroFree.Odlyzko
open scoped Topology

private lemma re_log_comb_nonneg {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1)
    {z : ℂ} (hz : ‖z‖ = 1) :
    0 ≤ 3 * (-log (1 - a)).re + 4 * (-log (1 - a * z)).re +
      (-log (1 - a * z ^ 2)).re := by
  have hac₀ : ‖(a : ℂ)‖ < 1 := by simp only [Complex.norm_of_nonneg ha₀, ha₁]
  have hac₁ : ‖a * z‖ < 1 := by rwa [norm_mul, hz, mul_one]
  have hac₂ : ‖a * z ^ 2‖ < 1 := by rwa [norm_mul, norm_pow, hz, one_pow, mul_one]
  rw [← ((hasSum_re <| hasSum_taylorSeries_neg_log hac₀).mul_left 3).add
    ((hasSum_re <| hasSum_taylorSeries_neg_log hac₁).mul_left 4) |>.add
    (hasSum_re <| hasSum_taylorSeries_neg_log hac₂) |>.tsum_eq]
  refine tsum_nonneg fun n ↦ ?_
  simp only [← ofReal_pow, div_natCast_re, ofReal_re, mul_pow, mul_re, ofReal_im, zero_mul,
    sub_zero]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · simp only [← mul_div_assoc, ← add_div]
    refine div_nonneg ?_ n.cast_nonneg
    rw [← pow_mul, pow_mul', sq, mul_re, ← sq, ← sq, ← sq_norm_sub_sq_re, norm_pow, hz]
    convert! (show 0 ≤ 2 * a ^ n * ((z ^ n).re + 1) ^ 2 by positivity) using 1
    ring

private lemma norm_local_product_ge_one (n : ℕ) (hn : 1 < n)
    (u : ℝ) (hu : 1 < u) (y : ℝ) :
    1 ≤ ‖DedekindZetaZeroFree.Odlyzko.localFactor n u ^ 3 *
      DedekindZetaZeroFree.Odlyzko.localFactor n (u + I * y) ^ 4 *
      DedekindZetaZeroFree.Odlyzko.localFactor n (u + 2 * I * y)‖ := by
  let a := (n : ℝ) ^ (-u)
  let z := (n : ℂ) ^ (-(I * y))
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hn).ne'
  have hnR : (1 : ℝ) < n := by exact_mod_cast hn
  have ha : 0 ≤ a := by positivity
  have ha1 : a < 1 := by
    dsimp only [a]
    rw [Real.rpow_neg (Nat.cast_nonneg n), inv_lt_one_iff₀]
    exact Or.inr (Real.one_lt_rpow hnR (by linarith))
  have hz : ‖z‖ = 1 := by
    dsimp only [z]
    rw [norm_natCast_cpow_of_pos (Nat.zero_lt_of_lt hn)]
    simp [mul_re]
  have h0 : inverseNormPower n u = a := by
    rw [inverseNormPower, ← ofReal_neg, ofReal_cpow (Nat.cast_nonneg n), ofReal_natCast]
  have h1 : inverseNormPower n (u + I * y) = a * z := by
    rw [inverseNormPower, neg_add, cpow_add _ _ hn0]
    exact congrArg (· * z) h0
  have h2 : inverseNormPower n (u + 2 * I * y) = a * z ^ 2 := by
    rw [inverseNormPower, neg_add, cpow_add _ _ hn0,
      show -(2 * I * (y : ℂ)) = (2 : ℕ) * -(I * y) by ring, cpow_nat_mul]
    exact congrArg (· * z ^ 2) h0
  have hexp (w : ℂ) (hw : ‖w‖ < 1) : ‖(1 - w)⁻¹‖ = Real.exp (-log (1 - w)).re := by
    have hne : 1 - w ≠ 0 := by
      intro h
      have : w = 1 := (sub_eq_zero.mp h).symm
      simp [this] at hw
    rw [← norm_exp, exp_neg, exp_log hne]
  unfold localFactor
  rw [h0, h1, h2, norm_mul, norm_mul, norm_pow, norm_pow, hexp, hexp, hexp,
    ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add,
    Real.one_le_exp_iff]
  · exact re_log_comb_nonneg ha ha1 hz
  · rwa [norm_mul, norm_pow, hz, one_pow, mul_one, Complex.norm_of_nonneg ha]
  · rwa [norm_mul, hz, mul_one, Complex.norm_of_nonneg ha]
  · rwa [Complex.norm_of_nonneg ha]

theorem norm_zeta_product_ge_one (K : Type*) [Field K] [NumberField K]
    {u : ℝ} (hu : 1 < u) (y : ℝ) :
    1 ≤ ‖dedekindZeta K u ^ 3 * dedekindZeta K (u + I * y) ^ 4 *
      dedekindZeta K (u + 2 * I * y)‖ := by
  have h₀ : 1 < (u : ℂ).re := by simpa using hu
  have h₁ : 1 < ((u : ℂ) + I * y).re := by simpa [mul_re] using hu
  have h₂ : 1 < ((u : ℂ) + 2 * I * y).re := by simpa [mul_re] using hu
  have hp := ((dedekindZeta_primeIdeal_eulerProduct_hasProd K h₀).pow 3).mul
    ((dedekindZeta_primeIdeal_eulerProduct_hasProd K h₁).pow 4) |>.mul
    (dedekindZeta_primeIdeal_eulerProduct_hasProd K h₂)
  refine ge_of_tendsto' (continuous_norm.continuousAt.tendsto.comp hp) fun s => ?_
  simp only [Function.comp_apply, norm_prod]
  exact Finset.one_le_prod fun P _ => norm_local_product_ge_one _ (one_lt_primeIdealNorm K P) u hu y

private theorem zeta_near_one_bigO (K : Type*) [Field K] [NumberField K]
    {f : ℂ → ℂ} (hmatch : ∀ s : ℂ, 1 < s.re → f s = dedekindZeta K s) :
    (fun x : ℝ ↦ f (1 + x)) =O[𝓝[>] 0] fun x ↦ (1 : ℂ) / x := by
  have htranslate : Tendsto (fun x : ℝ => 1 + x) (𝓝[>] 0) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun x : ℝ => 1 + x) := by fun_prop
      simpa using hc.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using hx
  have h := (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K).comp htranslate
  have h' : Tendsto (fun x : ℝ => (x : ℂ) * f (1 + x)) (𝓝[>] 0)
      (𝓝 (dedekindZeta_residue K : ℂ)) := by
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0 < x := hx
    simp only [Function.comp_apply, ofReal_add, ofReal_one, add_sub_cancel_left]
    rw [hmatch _ (by simpa using hx')]
  exact (isBigO_mul_iff_isBigO_div (by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact ofReal_ne_zero.mpr (show 0 < x from hx).ne')).mp
    (by simpa only [mul_comm] using h'.isBigO_one ℂ)

theorem continuation_ne_zero_on_one_line (K : Type*) [Field K] [NumberField K]
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f ({1}ᶜ : Set ℂ))
    (hmatch : ∀ s : ℂ, 1 < s.re → f s = dedekindZeta K s)
    {s : ℂ} (hs : s.re = 1) (hs1 : s ≠ 1) : f s ≠ 0 := by
  have ht (y : ℝ) (hy : y ≠ 0) : 1 + I * (y : ℂ) ≠ 1 := by
    simp [hy]
  have hrepr : s = 1 + I * s.im := by
    conv_lhs => rw [← re_add_im s, hs, ofReal_one, mul_comm]
  let y := s.im
  change s = 1 + I * (y : ℂ) at hrepr
  have hy : y ≠ 0 := by intro h; simp [h] at hrepr; exact hs1 hrepr
  intro hzero
  have hz : f (1 + I * (y : ℂ)) = 0 := hrepr ▸ hzero
  have hd (t : ℝ) (ht0 : t ≠ 0) : DifferentiableAt ℂ f (1 + I * (t : ℂ)) :=
    hf.differentiableAt (isOpen_compl_singleton.mem_nhds (ht t ht0))
  have H₁ : (fun x : ℝ ↦ f (1 + x + I * (y : ℂ))) =O[𝓝[>] 0] fun x ↦ (x : ℂ) := by
    simp_rw [add_comm (1 : ℂ), add_assoc]
    have hd0 : HasDerivAt f (deriv f (1 + I * (y : ℂ))) (0 + (1 + I * (y : ℂ))) := by
      simpa only [zero_add] using (hd y hy).hasDerivAt
    simpa only [zero_add, hz, sub_zero] using
      (Complex.isBigO_comp_ofReal_nhds
        (hd0.comp_add_const 0 _).differentiableAt.isBigO_sub) |>.mono nhdsWithin_le_nhds
  have H₂ : (fun x : ℝ ↦ f (1 + x + 2 * I * (y : ℂ))) =O[𝓝[>] 0] fun _ ↦ (1 : ℂ) := by
    have hne : 1 + 2 * I * (y : ℂ) ≠ 1 := by simp [hy]
    have hc := (hf.differentiableAt (isOpen_compl_singleton.mem_nhds hne)).continuousAt
    have hk : Continuous (fun x : ℝ => (1 : ℂ) + x + 2 * I * (y : ℂ)) := by fun_prop
    have hlim : Tendsto (fun x : ℝ => (1 : ℂ) + x + 2 * I * (y : ℂ))
        (𝓝 0) (𝓝 (1 + 2 * I * (y : ℂ))) := by
      simpa only [ofReal_zero, add_zero] using (hk.continuousAt (x := (0 : ℝ))).tendsto
    exact (hc.tendsto.comp hlim).isBigO_one ℂ |>.mono nhdsWithin_le_nhds
  have hcancel (x : ℝ) : ((1 / x) ^ 3 * x ^ 4 * 1 : ℂ) = x := by
    rcases eq_or_ne x 0 with rfl | h
    · simp
    · field_simp [ofReal_ne_zero.mpr h]
      <;> ring
  have H := ((zeta_near_one_bigO K hmatch).pow 3).mul ((H₁.pow 4).mul H₂)
  simp only [← mul_assoc, hcancel] at H
  have H₀ : (fun _ : ℝ ↦ (1 : ℝ)) =O[𝓝[>] 0]
      fun x ↦ f (1 + x) ^ 3 * (f (1 + x + I * (y : ℂ)) ^ 4 *
        f (1 + x + 2 * I * (y : ℂ))) := by
    apply IsBigO.of_bound'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0 < x := hx
    have hreal : 1 < (1 + x : ℝ) := by linarith
    have h₀ : 1 < (1 + (x : ℂ)).re := by simpa
    have h₁ : 1 < (1 + (x : ℂ) + I * y).re := by simpa [mul_re]
    have h₂ : 1 < (1 + (x : ℂ) + 2 * I * y).re := by simpa [mul_re]
    rw [norm_one, hmatch _ h₀, hmatch _ h₁, hmatch _ h₂, ← mul_assoc]
    simpa only [ofReal_add, ofReal_one] using norm_zeta_product_ge_one K hreal y
  have H' := (H₀.trans (by simpa only [mul_assoc] using H)).norm_right
  simp only [norm_real] at H'
  exact isLittleO_irrefl (.of_forall (fun _ ↦ one_ne_zero)) <|
    H'.of_norm_right.trans_isLittleO <| isLittleO_id_one.mono nhdsWithin_le_nhds

end PisanoMoree.Dedekind

namespace PisanoMoree.Dedekind

open Complex Filter NumberField
open scoped Topology
open DedekindZetaZeroFree.AbelianQuotient

/-- The continued function and its pole-cancelled entire function. The Mellin
formula used here is the one in the upstream `zetaContinuation` proof. -/
theorem exists_zeta_with_simple_pole (K : Type) [Field K] [NumberField K] :
    ∃ f g : ℂ → ℂ, DifferentiableOn ℂ f ({1}ᶜ : Set ℂ) ∧ Differentiable ℂ g ∧
      (∀ s, 1 < s.re → f s = dedekindZeta K s) ∧
      (∀ s, s ≠ 1 → g s = (s - 1) * f s) ∧
      g 1 = (dedekindZeta_residue K : ℂ) := by
  obtain ⟨P, hk, hP⟩ := zeta_mixedThetaModel K
  obtain ⟨u, hu, hqu⟩ := entire_division_at_zero (zetaGammaReciprocal K)
    (zetaGammaReciprocal_differentiable K) (zetaGammaReciprocal_zero K)
  let q : ℂ → ℂ := zetaGammaReciprocal K
  have hq : Differentiable ℂ q := zetaGammaReciprocal_differentiable K
  let f : ℂ → ℂ := fun s => q s * P.Λ₀ s - u s * P.f₀ - q s * (P.ε / (1 - s)) * P.g₀
  let g : ℂ → ℂ := fun s => (s - 1) * (q s * P.Λ₀ s - u s * P.f₀) + q s * P.ε * P.g₀
  have hfe := weakFE_uncompletion P hk q u hq hu hqu
  have hf : DifferentiableOn ℂ f ({1}ᶜ : Set ℂ) := hfe.1
  have hg : Differentiable ℂ g :=
    (((differentiable_id.sub (differentiable_const _)).mul
      ((hq.mul P.differentiable_Λ₀).sub (hu.mul_const _)))).add ((hq.mul_const _).mul_const _)
  have heq (s : ℂ) (hs : s ≠ 1) : g s = (s - 1) * f s := by
    have hn : 1 - s ≠ 0 := sub_ne_zero.mpr hs.symm
    dsimp only [g, f]
    field_simp [hn]
    ring
  have hmatch (s : ℂ) (hs : 1 < s.re) : f s = dedekindZeta K s := by
    have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
    have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
    change f s = _
    rw [show f s = q s * P.Λ s from hfe.2 s hs0 hs1]
    have hPm : P.Λ s = zetaGammaFactor K s * dedekindZeta K s := by
      have h1 := (P.hasMellin (s := s) (by rw [hk]; exact hs)).2
      exact h1.symm.trans (hP s hs).2
    rw [hPm, ← mul_assoc, show q s * zetaGammaFactor K s = 1 from
      zetaGammaReciprocal_mul_factor K s hs, one_mul]
  refine ⟨f, g, hf, hg, hmatch, heq, ?_⟩
  have hcontinuous : Continuous (fun x : ℝ => g x) := hg.continuous.comp Complex.continuous_ofReal
  have hlim : Tendsto (fun x : ℝ => g x) (𝓝[>] 1) (𝓝 (g 1)) := by
    simpa only [ofReal_one] using hcontinuous.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (1 : ℝ)) (s := Set.Ioi 1))
  have hres : Tendsto (fun x : ℝ => g x) (𝓝[>] 1) (𝓝 (dedekindZeta_residue K : ℂ)) := by
    refine (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 1 < x := hx
    have hn : (x : ℂ) ≠ 1 := by exact_mod_cast hx'.ne'
    rw [heq _ hn, hmatch _ (by simpa using hx')]
  exact tendsto_nhds_unique hlim hres

theorem exists_regularized_negative_logDeriv (K : Type) [Field K] [NumberField K] :
    ∃ G : ℂ → ℂ, ContinuousOn G {s | 1 ≤ s.re} ∧
      ∀ s, 1 < s.re →
        G s = -deriv (dedekindZeta K) s / dedekindZeta K s - 1 / (s - 1) := by
  obtain ⟨f, g, hf, hg, hmatch, heq, hres⟩ := exists_zeta_with_simple_pole K
  have hfnz (z : ℂ) (hz : 1 ≤ z.re) (hz1 : z ≠ 1) : f z ≠ 0 := by
    rcases hz.eq_or_lt with h | h
    · exact continuation_ne_zero_on_one_line K hf hmatch h.symm hz1
    · rw [hmatch _ h]
      intro hzero
      have hre : z = (z.re : ℂ) + I * z.im := by
        conv_lhs => rw [← re_add_im z, mul_comm]
      have hb := norm_zeta_product_ge_one K h z.im
      rw [← hre, hzero, zero_pow (by decide), mul_zero, zero_mul, norm_zero] at hb
      norm_num at hb
  have hgnz (z : ℂ) (hz : 1 ≤ z.re) : g z ≠ 0 := by
    by_cases he : z = 1
    · rw [he, hres]
      exact ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K)
    · rw [heq z he]
      exact mul_ne_zero (sub_ne_zero.mpr he) (hfnz z hz he)
  refine ⟨fun z => -deriv g z / g z, ?_, ?_⟩
  · have hg' : AnalyticOnNhd ℂ g Set.univ :=
      hg.differentiableOn.analyticOnNhd isOpen_univ
    exact ((hg'.deriv.continuousOn.mono (Set.subset_univ _)).neg).div
      hg.continuous.continuousOn fun z hz => hgnz z hz
  · intro z hz
    have hz1 : z ≠ 1 := by rintro rfl; norm_num at hz
    have hfd := hf.differentiableAt (isOpen_compl_singleton.mem_nhds hz1)
    have hfg : (fun s => (s - 1) * f s) =ᶠ[𝓝 z] g := by
      filter_upwards [eventually_ne_nhds hz1] with w hw using (heq w hw).symm
    have hgd : deriv g z = f z + (z - 1) * deriv f z := by
      have hd := (((hasDerivAt_id z).sub_const 1).mul hfd.hasDerivAt).congr_of_eventuallyEq hfg.symm
      simpa only [id_eq, one_mul] using hd.deriv
    have hfe : f =ᶠ[𝓝 z] dedekindZeta K := by
      filter_upwards [isOpen_lt continuous_const continuous_re |>.mem_nhds hz] with w hw
      exact hmatch w hw
    change -deriv g z / g z = _
    rw [hgd, heq _ hz1, ← hmatch _ hz, ← hfe.deriv_eq]
    field_simp [sub_ne_zero.mpr hz1, hfnz _ hz.le hz1]
    <;> ring

end PisanoMoree.Dedekind

namespace PisanoMoree.Dedekind

open Ideal Algebra NumberField ArithmeticFunction
open scoped NumberField ArithmeticFunction.vonMangoldt

private def rationalPrimeIdeal (p : ℕ) : Ideal ℤ := Ideal.span {(p : ℤ)}

noncomputable def galoisMangoldt (K : Type) [Field K] [NumberField K] (n : ℕ) : ℝ := by
  classical
  let p := n.minFac
  let P := rationalPrimeIdeal p
  let f := P.inertiaDegIn (𝓞 K)
  let g := (P.primesOver (𝓞 K)).ncard
  exact if IsPrimePow n ∧ f ∣ n.factorization p then (g * f : ℕ) * Real.log p else 0

theorem galoisMangoldt_nonneg (K : Type) [Field K] [NumberField K] (n : ℕ) :
    0 ≤ galoisMangoldt K n := by
  dsimp only [galoisMangoldt]
  split_ifs
  · exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast Nat.minFac_pos n))
  · rfl

theorem galoisMangoldt_le (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (n : ℕ) :
    galoisMangoldt K n ≤ (Module.finrank ℚ K : ℝ) * ArithmeticFunction.vonMangoldt n := by
  classical
  dsimp only [galoisMangoldt]
  split_ifs with h
  · have hPrime : n.minFac.Prime := Nat.minFac_prime h.1.ne_one
    let P := rationalPrimeIdeal n.minFac
    let _ : Fact n.minFac.Prime := ⟨hPrime⟩
    let _ : P.IsMaximal := Int.ideal_span_isMaximal_of_prime n.minFac
    let _ : P.IsPrime := Ideal.IsMaximal.isPrime (inferInstance : P.IsMaximal)
    have he : 1 ≤ P.ramificationIdxIn (𝓞 K) :=
      Nat.one_le_iff_ne_zero.mpr (Ideal.ramificationIdxIn_ne_zero Gal(K/ℚ))
    have hdeg := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn P (𝓞 K) Gal(K/ℚ)
    rw [IsGalois.card_aut_eq_finrank] at hdeg
    have hbound : (P.primesOver (𝓞 K)).ncard * P.inertiaDegIn (𝓞 K) ≤ Module.finrank ℚ K := by
      rw [← hdeg]
      calc
        _ ≤ _ * P.ramificationIdxIn (𝓞 K) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_le_iff.mp he)
        _ = _ := by ac_rfl
    rw [vonMangoldt_apply, if_pos h.1]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbound)
      (Real.log_nonneg (by exact_mod_cast Nat.minFac_pos n))
  · exact mul_nonneg (by positivity) vonMangoldt_nonneg

def completelySplit (K : Type) [Field K] [NumberField K] (p : ℕ) : Prop :=
  (rationalPrimeIdeal p).ramificationIdxIn (𝓞 K) = 1 ∧
    (rationalPrimeIdeal p).inertiaDegIn (𝓞 K) = 1

theorem galoisMangoldt_at_prime (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    {p : ℕ} (hp : p.Prime) (hdisc : (NumberField.discr K).natAbs < p) :
    galoisMangoldt K p = by classical
      exact if completelySplit K p then (Module.finrank ℚ K : ℝ) * Real.log p else 0 := by
  classical
  let P := rationalPrimeIdeal p
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : P.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  let _ : P.IsPrime := Ideal.IsMaximal.isPrime (inferInstance : P.IsMaximal)
  have hn : ¬ (p : ℤ) ∣ NumberField.discr K := by
    intro h
    have hnat : p ∣ (NumberField.discr K).natAbs := by
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h
    exact (not_le_of_gt hdisc) (Nat.le_of_dvd (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)) hnat)
  have hun : IsUnramifiedIn (𝓞 K) P :=
    (NumberField.not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) (Nat.prime_iff_prime_int.mp hp)).mp hn
  obtain ⟨J⟩ := (inferInstance : Nonempty (P.primesOver (𝓞 K)))
  let _ : J.1.IsPrime := J.2.1
  let _ : J.1.LiesOver P := J.2.2
  have he : P.ramificationIdxIn (𝓞 K) = 1 := by
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx P J Gal(K/ℚ)]
    exact hun.ramificationIdx_eq_one J.2.2
  have hdeg := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn P (𝓞 K) Gal(K/ℚ)
  rw [IsGalois.card_aut_eq_finrank, he, one_mul] at hdeg
  unfold galoisMangoldt completelySplit
  simp only [hp.minFac_eq, hp.factorization_self, hp.prime.isPrimePow, true_and, Nat.dvd_one]
  change (if P.inertiaDegIn (𝓞 K) = 1 then
    ((P.primesOver (𝓞 K)).ncard * P.inertiaDegIn (𝓞 K) : ℕ) * Real.log p else 0) = _
  rw [show (rationalPrimeIdeal p).ramificationIdxIn (𝓞 K) = 1 from he, hdeg]
  simp [P]

end PisanoMoree.Dedekind

namespace PisanoMoree.Dedekind

open Complex Ideal IsDedekindDomain NumberField DedekindZetaZeroFree.Odlyzko
open scoped NumberField ArithmeticFunction.vonMangoldt
open ArithmeticFunction

private noncomputable def primeBelow (K : Type) [Field K] [NumberField K]
    (J : HeightOneSpectrum (𝓞 K)) : Nat.Primes := by
  let _ : J.asIdeal.IsPrime := J.isPrime
  let _ : NeZero J.asIdeal := ⟨J.ne_bot⟩
  exact ⟨absNorm (J.asIdeal.under ℤ), Nat.absNorm_under_prime J.asIdeal⟩

private noncomputable def residueDegree (K : Type) [Field K] [NumberField K] (p : ℕ) : ℕ :=
  (rationalPrimeIdeal p).inertiaDegIn (𝓞 K)

private noncomputable def splitCount (K : Type) [Field K] [NumberField K] (p : ℕ) : ℕ :=
  ((rationalPrimeIdeal p).primesOver (𝓞 K)).ncard

private theorem absNorm_rationalPrimeIdeal (p : ℕ) : absNorm (rationalPrimeIdeal p) = p := by
  simp [rationalPrimeIdeal, absNorm_span_singleton, Algebra.norm_self]

private noncomputable def primeBelowFiber (K : Type) [Field K] [NumberField K] (p : Nat.Primes) :
    {J : HeightOneSpectrum (𝓞 K) // primeBelow K J = p} ≃
      ((rationalPrimeIdeal p).primesOver (𝓞 K)) where
  toFun J := ⟨J.1.asIdeal, J.1.isPrime, by
    rw [Ideal.liesOver_iff]
    have h := congrArg Subtype.val J.2
    change absNorm (J.1.asIdeal.under ℤ) = (p : ℕ) at h
    rw [rationalPrimeIdeal, ← h, Int.ideal_span_absNorm_eq_self]⟩
  invFun J := by
    let _ : J.1.LiesOver (rationalPrimeIdeal p) := J.2.2
    have hp : rationalPrimeIdeal p ≠ ⊥ := by
      exact fun h => p.prop.ne_zero (Int.natCast_eq_zero.mp
        (span_singleton_eq_bot.mp h))
    refine ⟨⟨J.1, J.2.1, ne_bot_of_liesOver_of_ne_bot hp J.1⟩, Subtype.ext ?_⟩
    change absNorm (J.1.under ℤ) = (p : ℕ)
    rw [show J.1.under ℤ = rationalPrimeIdeal p from (Ideal.over_def J.1 _).symm,
      absNorm_rationalPrimeIdeal]
  left_inv J := by
    apply Subtype.ext
    exact HeightOneSpectrum.asIdeal_injective rfl
  right_inv J := Subtype.ext rfl

private theorem primeNorm_eq_of_fiber (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (p : Nat.Primes) (J : {J : HeightOneSpectrum (𝓞 K) // primeBelow K J = p}) :
    primeIdealNorm K J = (p : ℕ) ^ residueDegree K p := by
  let P := rationalPrimeIdeal p
  let _ : Fact (p : ℕ).Prime := ⟨p.prop⟩
  let _ : P.IsMaximal := Int.ideal_span_isMaximal_of_prime (p : ℕ)
  let _ : P.IsPrime := (inferInstance : P.IsMaximal).isPrime
  let _ : J.1.asIdeal.IsPrime := J.1.isPrime
  let _ : J.1.asIdeal.LiesOver P := (primeBelowFiber K p J).2.2
  simp only [primeIdealNorm, residueDegree]
  rw [inertiaDegIn_eq_inertiaDeg P J.1.asIdeal Gal(K/ℚ)]
  let _ : J.1.asIdeal.LiesOver (Ideal.span {((p : ℕ) : ℤ)}) :=
    (primeBelowFiber K p J).2.2
  exact (Ideal.pow_inertiaDeg (p : ℕ) J.1.asIdeal).symm

private theorem eulerLog_summable (K : Type) [Field K] [NumberField K] {s : ℂ} (hs : 1 < s.re) :
    Summable (fun J : HeightOneSpectrum (𝓞 K) => -log (1 - inverseNormPower (primeIdealNorm K J) s)) := by
  have h := (summable_ideal_absNorm_rpow K hs).comp_injective HeightOneSpectrum.asIdeal_injective
  have h' : Summable fun J : HeightOneSpectrum (𝓞 K) =>
      ‖inverseNormPower (primeIdealNorm K J) s‖ :=
    h.congr fun J => (norm_inverseNormPower _ (Nat.zero_lt_of_lt (one_lt_primeIdealNorm K J)) s).symm
  exact h'.of_norm.clog_one_sub.neg

private theorem exp_eulerLog (K : Type) [Field K] [NumberField K] {s : ℂ} (hs : 1 < s.re) :
    exp (∑' J : HeightOneSpectrum (𝓞 K), -log (1 - inverseNormPower (primeIdealNorm K J) s)) =
      dedekindZeta K s := by
  have h₁ := (eulerLog_summable K hs).hasSum.cexp
  have hP : HasProd (fun J : HeightOneSpectrum (𝓞 K) => primeIdealFactor K J s) _ :=
    h₁.congr_fun fun J => by
      have hsm : ‖inverseNormPower (primeIdealNorm K J) s‖ < 1 := by
        have hlt := one_lt_primeIdealNorm K J
        rw [norm_inverseNormPower _ (Nat.zero_lt_of_lt hlt)]
        exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hlt) (by linarith)
      have hn : 1 - inverseNormPower (primeIdealNorm K J) s ≠ 0 := by
        intro he
        rw [← sub_eq_zero.mp he, norm_one] at hsm
        exact (lt_irrefl _) hsm
      simp [Function.comp_apply, exp_neg, exp_log hn, primeIdealFactor, localFactor]
  exact hP.unique (dedekindZeta_primeIdeal_eulerProduct_hasProd K hs)

private theorem eulerLog_grouped (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    {s : ℂ} (hs : 1 < s.re) :
    (∑' J : HeightOneSpectrum (𝓞 K), -log (1 - inverseNormPower (primeIdealNorm K J) s)) =
      ∑' p : Nat.Primes, (splitCount K p : ℂ) *
        (-log (1 - inverseNormPower ((p : ℕ) ^ residueDegree K p) s)) := by
  have h := ((eulerLog_summable K hs).hasSum.tsum_fiberwise (primeBelow K)).tsum_eq
  rw [← h]
  apply tsum_congr
  intro p
  change (∑' J : {J : HeightOneSpectrum (𝓞 K) // primeBelow K J = p},
      -log (1 - inverseNormPower (primeIdealNorm K J) s)) = _
  simp_rw [primeNorm_eq_of_fiber K p, tsum_const, nsmul_eq_mul, splitCount,
    ← Nat.card_coe_set_eq, Nat.card_congr (primeBelowFiber K p)]

private noncomputable def zetaLogCoeff (K : Type) [Field K] [NumberField K] (n : ℕ) : ℂ :=
  ((galoisMangoldt K n / Real.log n : ℝ) : ℂ)

private theorem zetaLogCoeff_bounded (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (n : ℕ) : ‖zetaLogCoeff K n‖ ≤ Module.finrank ℚ K := by
  rcases n with _ | n
  · simp [zetaLogCoeff]
  rcases n with _ | n
  · simp [zetaLogCoeff]
  have hlog : 0 < Real.log ((n + 1 + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n + 1 + 1 by omega))
  simp only [zetaLogCoeff, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (div_nonneg (galoisMangoldt_nonneg K _) hlog.le), div_le_iff₀ hlog]
  exact (galoisMangoldt_le K _).trans
    (mul_le_mul_of_nonneg_left ArithmeticFunction.vonMangoldt_le_log (by positivity))

private theorem zetaLogCoeff_primePow (K : Type) [Field K] [NumberField K] (p : Nat.Primes)
    {j : ℕ} (hj : j ≠ 0) :
    zetaLogCoeff K ((p : ℕ) ^ j) = (by
      classical
      exact if residueDegree K (p : ℕ) ∣ j then (splitCount K p : ℂ) * residueDegree K p / j else 0) := by
  classical
  have hlog := p.prop.log_ne_zero
  unfold zetaLogCoeff galoisMangoldt
  simp only [Nat.pow_minFac hj, p.prop.minFac_eq, Nat.factorization_pow_self p.prop,
    isPrimePow_pow_iff hj, p.prop.prime.isPrimePow, true_and, Nat.cast_pow, Real.log_pow,
    residueDegree, splitCount]
  split_ifs with h
  · simp only [h, if_true]
    have hlogC : Complex.log ((p : ℕ) : ℂ) ≠ 0 := by
      rw [← ofReal_natCast, ← ofReal_log (Nat.cast_nonneg _)]
      exact ofReal_ne_zero.mpr hlog
    push_cast
    field_simp [hlogC, show (j : ℂ) ≠ 0 by exact_mod_cast hj]
  · simp [h]

private theorem local_log_eq_primePow (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (p : Nat.Primes) {s : ℂ} (hs : 1 < s.re) :
    (splitCount K p : ℂ) * (-log (1 - inverseNormPower ((p : ℕ) ^ residueDegree K p) s)) =
      ∑' k : ℕ, zetaLogCoeff K ((p : ℕ) ^ (k + 1)) *
        (((p : ℕ) ^ (k + 1) : ℕ) : ℂ) ^ (-s) := by
  classical
  let f := residueDegree K p
  let P := rationalPrimeIdeal p
  let _ : Fact (p : ℕ).Prime := ⟨p.prop⟩
  let _ : P.IsMaximal := Int.ideal_span_isMaximal_of_prime (p : ℕ)
  let _ : P.IsPrime := (inferInstance : P.IsMaximal).isPrime
  have hf : 0 < f := Nat.pos_of_ne_zero (Ideal.inertiaDegIn_ne_zero Gal(K/ℚ))
  have hpow : 1 < (p : ℕ) ^ f := one_lt_pow₀ p.prop.one_lt hf.ne'
  have hsmall : ‖inverseNormPower ((p : ℕ) ^ f) s‖ < 1 := by
    rw [norm_inverseNormPower _ (Nat.zero_lt_of_lt hpow)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hpow) (by linarith)
  rw [← (hasSum_taylorSeries_neg_log' hsmall).tsum_eq, ← tsum_mul_left]
  let m : ℕ → ℕ := fun k => (k + 1) * f - 1
  have hm (k : ℕ) : m k + 1 = (k + 1) * f := by
    exact Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos k) hf)
  have hminj : Function.Injective m := by
    intro a b h
    have he : (a + 1) * f = (b + 1) * f := by rw [← hm, h, hm]
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hf he)
  let W : ℕ → ℂ := fun k => zetaLogCoeff K ((p : ℕ) ^ (k + 1)) *
        (((p : ℕ) ^ (k + 1) : ℕ) : ℂ) ^ (-s)
  have hW (k : ℕ) (hk : k ∉ Set.range m) : W k = 0 := by
    have hnf : ¬ f ∣ k + 1 := by
      rintro ⟨l, hl⟩
      cases l with
      | zero => simp at hl
      | succ l =>
          apply hk
          refine ⟨l, ?_⟩
          have heq := hm l
          rw [mul_comm f] at hl
          omega
    simp [W, zetaLogCoeff_primePow K p (Nat.succ_ne_zero k), f] at *
    simp [hnf]
  have hsupp : Function.support W ⊆ Set.range m := by
    intro k hk
    by_contra h
    exact hk (hW k h)
  change _ = ∑' k, W k
  rw [← hminj.tsum_eq hsupp]
  apply tsum_congr
  intro k
  have hd : f ∣ m k + 1 := by rw [hm]; exact dvd_mul_left _ _
  have hval := zetaLogCoeff_primePow K p (Nat.succ_ne_zero (m k))
  change zetaLogCoeff K ((p : ℕ) ^ (m k + 1)) =
      (if f ∣ m k + 1 then (splitCount K p : ℂ) * (f : ℂ) / ((m k + 1 : ℕ) : ℂ) else 0) at hval
  rw [if_pos hd] at hval
  have hpw : (inverseNormPower ((p : ℕ) ^ f) s) ^ (k + 1) =
      (((p : ℕ) ^ ((k + 1) * f) : ℕ) : ℂ) ^ (-s) := by
    rw [inverseNormPower, ← cpow_nat_mul, natCast_cpow_natCast_mul, ← Nat.cast_pow,
      ← pow_mul, mul_comm f (k + 1)]
  change (splitCount K p : ℂ) * ((inverseNormPower ((p : ℕ) ^ f) s) ^ (k + 1) /
    ((k : ℂ) + 1)) = W (m k)
  dsimp only [W]
  rw [hval, hpw, hm]
  push_cast
  field_simp [show (f : ℂ) ≠ 0 by exact_mod_cast hf.ne',
    show (k : ℂ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero k]
  <;> ring

theorem exp_LSeries_zetaLogCoeff (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    {s : ℂ} (hs : 1 < s.re) :
    exp (LSeries (zetaLogCoeff K) s) = dedekindZeta K s := by
  rw [← exp_eulerLog K hs, eulerLog_grouped K hs]
  congr 1
  simp_rw [local_log_eq_primePow K _ hs]
  rw [LSeries_def₀ (by simp [zetaLogCoeff])]
  simp only [div_eq_mul_inv, ← cpow_neg]
  symm
  let W := fun n : ℕ => zetaLogCoeff K n * ((n : ℂ) ^ (-s))
  change (∑' (p : Nat.Primes) (k : ℕ), W (p ^ (k + 1))) = ∑' n, W n
  have hsupp : Function.support W ⊆ {n | IsPrimePow n} := by
    intro n hn
    contrapose! hn
    change ¬ IsPrimePow n at hn
    simp [W, zetaLogCoeff, galoisMangoldt, hn]
  have hsum : Summable W := by
    have h₁ : LSeriesSummable (zetaLogCoeff K) s :=
      LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => zetaLogCoeff_bounded K n) hs
    apply h₁.congr
    intro n
    by_cases h : n = 0
    · subst n
      simp [W, zetaLogCoeff]
    · rw [LSeries.term_of_ne_zero h]
      simp [W, div_eq_mul_inv, cpow_neg]
  exact (tsum_eq_tsum_primes_of_support_subset_prime_powers hsum hsupp).symm

theorem galoisMangoldt_logDeriv (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (galoisMangoldt K n : ℂ)) s =
      -deriv (dedekindZeta K) s / dedekindZeta K s := by
  have habs : LSeries.abscissaOfAbsConv (zetaLogCoeff K) < s.re :=
    (LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow (x := 0) (by
      refine ⟨(Module.finrank ℚ K : ℝ), ?_⟩
      intro n hn
      simpa using zetaLogCoeff_bounded K n)).trans_lt (by simpa using (show (1 : EReal) < s.re by exact_mod_cast hs))
  have hde := (LSeries_hasDerivAt habs).cexp
  have he : (fun z => exp (LSeries (zetaLogCoeff K) z)) =ᶠ[nhds s] dedekindZeta K := by
    filter_upwards [isOpen_lt continuous_const continuous_re |>.mem_nhds hs] with z hz using
      exp_LSeries_zetaLogCoeff K hz
  rw [(hde.congr_of_eventuallyEq he.symm).deriv, exp_LSeries_zetaLogCoeff K hs]
  have hnz : dedekindZeta K s ≠ 0 :=
    exp_LSeries_zetaLogCoeff K hs ▸ exp_ne_zero _
  rw [mul_neg, neg_neg, mul_div_cancel_left₀ _ hnz]
  refine LSeries_congr (fun {n} hn => ?_) _
  by_cases hn1 : n = 1
  · subst n
    simp [galoisMangoldt]
  have hl : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
  change (galoisMangoldt K n : ℂ) =
    Complex.log (n : ℂ) * ((galoisMangoldt K n / Real.log n : ℝ) : ℂ)
  rw [← ofReal_natCast n, ← ofReal_log (Nat.cast_nonneg n), ← ofReal_mul]
  congr 1
  field_simp [hl]

end PisanoMoree.Dedekind

namespace PisanoMoree

open Filter Topology ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt

theorem hasPrimeShare_of_zeta_coefficients (K : Type) [Field K] [NumberField K]
    (Q : ℕ → Prop) (A : ℕ → ℝ) (d : ℝ) (hd : 0 < d)
    (h₀ : ∀ n, 0 ≤ A n) (hΛ : ∀ n, A n ≤ d * ArithmeticFunction.vonMangoldt n)
    (B : ℕ) (hp : ∀ p, p.Prime → B < p →
      A p = by classical exact if Q p then d * Real.log p else 0)
    (hseries : ∀ s : ℂ, 1 < s.re →
      LSeries (fun n => (A n : ℂ)) s =
        -deriv (NumberField.dedekindZeta K) s / NumberField.dedekindZeta K s) :
    HasPrimeShare Q (1 / d) := by
  classical
  obtain ⟨G, hG, hG'⟩ := Dedekind.exists_regularized_negative_logDeriv K
  have hC (n : ℕ) :
      ∑ i ∈ Finset.range n, A i ≤ (d * (Real.log 4 + 4)) * n := by
    calc
      _ ≤ ∑ i ∈ Finset.range n, d * ArithmeticFunction.vonMangoldt i := Finset.sum_le_sum fun i _ => hΛ i
      _ = d * ∑ i ∈ Finset.range n, ArithmeticFunction.vonMangoldt i := by rw [Finset.mul_sum]
      _ ≤ d * ((Real.log 4 + 4) * n) :=
        mul_le_mul_of_nonneg_left (Chebyshev.sum_range_vonMangoldt_le n) hd.le
      _ = _ := by ring
  have hG'' : Set.EqOn G (fun s =>
      LSeries (fun n => (A n : ℂ)) s - (1 : ℂ) / (s - 1)) {s | 1 < s.re} :=
    fun s hs => by
      change G s = LSeries (fun n => (A n : ℂ)) s - 1 / (s - 1)
      rw [hG' s hs, hseries s hs]
  exact hasPrimeShare_of_chebyshev_limit Q A d hd h₀ hΛ B hp
    (WienerIkehara.tendsto_sum_div hC hG hG'' h₀)

end PisanoMoree

namespace PisanoMoree

open NumberField

theorem hasPrimeShare_of_eventually_completelySplit
    (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (Q : ℕ → Prop)
    (B : ℕ) (hQ : ∀ p, p.Prime → B < p → (Q p ↔ Dedekind.completelySplit K p)) :
    HasPrimeShare Q (1 / (Module.finrank ℚ K : ℝ)) := by
  classical
  apply hasPrimeShare_of_zeta_coefficients K Q (Dedekind.galoisMangoldt K)
    (Module.finrank ℚ K) (by exact_mod_cast Module.finrank_pos)
    (Dedekind.galoisMangoldt_nonneg K) (Dedekind.galoisMangoldt_le K)
    (max B (NumberField.discr K).natAbs)
  · intro p hp ht
    have h1 : B < p := (le_max_left _ _).trans_lt ht
    have h2 : (NumberField.discr K).natAbs < p := (le_max_right _ _).trans_lt ht
    rw [Dedekind.galoisMangoldt_at_prime K hp h2, hQ p hp h1]
  · exact fun _ hs => Dedekind.galoisMangoldt_logDeriv K hs

end PisanoMoree

namespace PisanoMoree.Dedekind

open Ideal IsDedekindDomain Polynomial Algebra NumberField
open scoped NumberField

set_option maxHeartbeats 2400000 in

theorem completelySplit_iff_polynomial_splits
    (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (f : ℤ[X]) (hm : f.Monic) [IsSplittingField ℚ K (f.map (Int.castRingHom ℚ))]
    {p : ℕ} (hp : p.Prime)
    (hun : IsUnramifiedIn (𝓞 K) (rationalPrimeIdeal p))
    (hsep : (f.map (Int.castRingHom (ZMod p))).Separable) :
    completelySplit K p ↔ (f.map (Int.castRingHom (ZMod p))).Splits := by
  classical
  let P := rationalPrimeIdeal p
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : P.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  let _ : P.IsPrime := (inferInstance : P.IsMaximal).isPrime
  obtain ⟨Jsub⟩ := (inferInstance : Nonempty (P.primesOver (𝓞 K)))
  let J := Jsub.1
  let _ : J.IsPrime := Jsub.2.1
  let _ : J.LiesOver P := Jsub.2.2
  have hP : P ≠ ⊥ := by
    intro h
    exact hp.ne_zero (Int.natCast_eq_zero.mp (span_singleton_eq_bot.mp h))
  have hJ : J ≠ ⊥ := ne_bot_of_liesOver_of_ne_bot hP J
  let _ : J.IsMaximal := (inferInstance : J.IsPrime).isMaximal hJ
  let _ : Field ((𝓞 K) ⧸ J) := Ideal.Quotient.field J
  let _ : Finite ((𝓞 K) ⧸ J) := Ring.HasFiniteQuotients.finiteQuotient hJ
  let OQ := (𝓞 K) ⧸ J
  have hUnder : J.under ℤ = P := (Ideal.over_def J P).symm
  let e : ℤ ⧸ P ≃+* ZMod p := Int.quotientSpanNatEquivZMod p
  let ϕ : ZMod p →+* OQ := (Ideal.quotientMap J (algebraMap ℤ (𝓞 K)) hUnder.ge).comp e.symm
  let _ : CharP OQ p := CharP.of_ringHom_of_ne_zero ϕ p hp.ne_zero
  have hcardP : Nat.card (ℤ ⧸ J.under ℤ) = p := by
    rw [hUnder, Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card]
  have he : P.ramificationIdxIn (𝓞 K) = 1 := by
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx P J Gal(K/ℚ)]
    exact hun.ramificationIdx_eq_one (inferInstance : J.LiesOver P)
  have hcardJ : Nat.card OQ = p ^ P.inertiaDegIn (𝓞 K) := by
    rw [Ideal.inertiaDegIn_eq_inertiaDeg P J Gal(K/ℚ)]
    change Nat.card ((𝓞 K) ⧸ J) = p ^ J.inertiaDeg ℤ
    let _ : J.LiesOver (Ideal.span {(p : ℤ)}) := Jsub.2.2
    simpa only [Ideal.absNorm_apply, Submodule.cardQuot_apply] using (Ideal.pow_inertiaDeg p J).symm
  let fO := f.map (Int.castRingHom (𝓞 K))
  let fp := f.map (Int.castRingHom (ZMod p))
  let m : 𝓞 K →+* K := algebraMap (𝓞 K) K
  let π : 𝓞 K →+* OQ := Ideal.Quotient.mk J
  have hmapQ : fO.map π = fp.map ϕ := by
    simp only [fO, fp, Polynomial.map_map]
    congr 1
    exact Subsingleton.elim _ _
  let fQ := f.map (Int.castRingHom ℚ)
  have hmapK : fO.map m = fQ.map (algebraMap ℚ K) := by
    simp only [fO, fQ, Polynomial.map_map]
    congr 1
    exact Subsingleton.elim _ _
  have hsplitO : fO.Splits := by
    apply Polynomial.Splits.of_splits_map_of_injective (i := m)
      (FaithfulSMul.algebraMap_injective (𝓞 K) K) (hmapK.symm ▸ IsSplittingField.splits K fQ)
    intro z hz
    have hzR := (Polynomial.mem_roots ((hm.map _).map _).ne_zero).mp hz
    have hz0 : aeval z f = 0 := by
      change (fO.map m).eval z = 0 at hzR
      have hInt : m.comp (Int.castRingHom (𝓞 K)) = algebraMap ℤ K := Subsingleton.elim _ _
      simpa only [fO, Polynomial.map_map, hInt, Polynomial.eval_map_algebraMap] using hzR
    refine ⟨⟨z, ⟨f, hm, hz0⟩⟩, rfl⟩
  have hsepQ : (fO.map π).Separable := hmapQ.symm ▸ hsep.map
  have hprod : fO.map π = ((fO.roots.map π).map fun x => (X : OQ[X]) - C x).prod := by
    have h := congrArg (Polynomial.map π) (hsplitO.eq_prod_roots_of_monic (hm.map _))
    simpa only [Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_apply, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C] using h
  have hroots : (fO.map π).roots = fO.roots.map π := by
    rw [hprod, roots_multiset_prod_X_sub_C]
  have hnmap : (fO.roots.map π).Nodup := hroots ▸ Polynomial.nodup_roots hsepQ
  have hrootinj : ∀ x ∈ fO.roots, ∀ y ∈ fO.roots, π x = π y → x = y :=
    (Multiset.nodup_map_iff_inj_on (Multiset.Nodup.of_map π hnmap)).mp hnmap
  constructor
  · rintro ⟨_, hf⟩
    have hcard : Nat.card OQ = p := by
      rw [hcardJ, hf, pow_one]
    let _ := Fintype.ofFinite OQ
    have hsurj : Function.Surjective ϕ := by
      by_contra! h
      have hlt := Fintype.card_lt_of_injective_not_surjective ϕ ϕ.injective h
      rw [ZMod.card, ← Nat.card_eq_fintype_card, hcard] at hlt
      exact (lt_irrefl p) hlt
    apply Polynomial.Splits.of_splits_map ϕ (hmapQ ▸ hsplitO.map π)
    exact fun z _ => hsurj z
  · intro hfp
    obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(K/ℚ) J
    let σO := MulSemiringAction.toAlgHom ℤ (𝓞 K) σ
    have hσ' (x : 𝓞 K) : π (σO x) = (π x) ^ p := by
      simpa only [← map_pow, hcardP] using (AlgHom.IsArithFrobAt.mk_apply hσ x)
    have hroot (x : 𝓞 K) (hx : x ∈ fO.roots) : σO x = x := by
      have hx' := (Polynomial.mem_roots (hm.map _).ne_zero).mp hx
      have hσmap : fO.map σO.toRingHom = fO := by
        simp only [fO, Polynomial.map_map]
        congr 1
        exact Subsingleton.elim _ _
      have hyr : (fO.map σO.toRingHom).IsRoot (σO x) := hx'.map
      rw [hσmap] at hyr
      have hymem : σO x ∈ fO.roots :=
        (Polynomial.mem_roots (hm.map _).ne_zero).mpr hyr
      have hπ : (fp.map ϕ).IsRoot (π x) := hmapQ ▸ hx'.map
      obtain ⟨v, hv⟩ := hfp.mem_range_of_isRoot (hm.map _).ne_zero hπ
      have hpw : v ^ p = v := by
        simpa only [ZMod.card] using FiniteField.pow_card v
      apply hrootinj _ hymem _ hx
      rw [hσ', ← hv, ← map_pow, hpw]
    have hσ1 : σ = 1 := by
      apply AlgEquiv.ext
      intro zz
      suffices hh : σ.toAlgHom = (1 : Gal(K/ℚ)).toAlgHom from DFunLike.congr_fun hh zz
      refine AlgHom.ext_of_adjoin_eq_top (IsSplittingField.adjoin_rootSet K fQ) ?_
      intro z hz
      have hzK : (fO.map m).IsRoot z := by
        rw [hmapK]
        exact (mem_roots ((hm.map _).map _).ne_zero).mp (by simpa [rootSet_def, aroots] using hz)
      have hzr : z ∈ (fO.map m).roots := (mem_roots ((hm.map _).map _).ne_zero).mpr hzK
      rw [hsplitO.roots_map_of_injective (FaithfulSMul.algebraMap_injective (𝓞 K) K)] at hzr
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hzr
      change σ (m x) = m x
      change m (σO x) = m x
      exact congrArg m (hroot x hx)
    have hPow (x : OQ) : x ^ p = x := by
      obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective x
      simpa only [σO, hσ1, MulSemiringAction.toAlgHom_apply, one_smul] using (hσ' v).symm
    have hbot : (⊥ : Subfield OQ) = ⊤ :=
      top_unique fun x _ => (Subfield.mem_bot_iff_pow_eq_self OQ p).mpr (hPow x)
    have hpCard : Nat.card OQ = p := by
      rw [← Nat.card_congr (Subfield.topEquiv (K := OQ)).toEquiv, ← hbot, Subfield.card_bot OQ p]
    change P.ramificationIdxIn (𝓞 K) = 1 ∧ P.inertiaDegIn (𝓞 K) = 1
    refine ⟨he, ?_⟩
    apply (Nat.pow_right_inj hp.one_lt).mp
    rw [pow_one, ← hcardJ, hpCard]

end PisanoMoree.Dedekind

namespace PisanoMoree.Dedekind

open Polynomial

theorem separable_reduction_of_large_prime (f : ℤ[X]) (hm : f.Monic)
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (p : ℕ) [Fact p.Prime]
    (hp : (f.resultant f.derivative).natAbs < p) :
    (f.map (Int.castRingHom (ZMod p))).Separable := by
  by_cases hf0 : f.natDegree = 0
  · rw [eq_one_of_monic_natDegree_zero hm hf0]
    simp
  have hres : f.resultant f.derivative ≠ 0 := by
    intro h
    have hmap : (f.map (Int.castRingHom ℚ)).resultant
        (f.map (Int.castRingHom ℚ)).derivative = 0 := by
      rw [Polynomial.derivative_map, natDegree_map_eq_of_injective Int.cast_injective,
        natDegree_map_eq_of_injective Int.cast_injective, resultant_map_map, h, map_zero]
    exact (resultant_eq_zero_iff.mp hmap).2 hsep
  have hres' : (↑(f.resultant f.derivative) : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
    have hn : p ∣ (f.resultant f.derivative).natAbs := by
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
    exact (not_le_of_gt hp) (Nat.le_of_dvd (Int.natAbs_pos.mpr hres) hn)
  obtain ⟨u, v, _, _, huv⟩ := exists_mul_add_mul_eq_C_resultant f f.derivative
    le_rfl le_rfl (Or.inl hf0)
  have hUV := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) huv
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    ← Polynomial.derivative_map] at hUV
  let R : (ZMod p)[X] := C ((↑(f.resultant f.derivative) : ZMod p)⁻¹)
  change IsCoprime _ _
  refine ⟨R * u.map (Int.castRingHom (ZMod p)), R * v.map (Int.castRingHom (ZMod p)), ?_⟩
  calc
    _ = R * ((f.map (Int.castRingHom (ZMod p))) * (u.map (Int.castRingHom (ZMod p))) +
        (f.map (Int.castRingHom (ZMod p))).derivative * (v.map (Int.castRingHom (ZMod p)))) := by ring
    _ = 1 := by
      rw [hUV]
      dsimp [R]
      rw [← map_mul, inv_mul_cancel₀ hres', map_one]

end PisanoMoree.Dedekind

namespace PisanoMoree

open Polynomial NumberField Algebra

noncomputable def moreePolynomial (R : Type*) [CommRing R] (a b : ℕ) : R[X] :=
  thetaPolynomial R a * (X ^ (2 ^ b : ℕ) - 1)

theorem moreePolynomial_map {R S : Type*} [CommRing R] [CommRing S] (i : R →+* S)
    (a b : ℕ) : (moreePolynomial R a b).map i = moreePolynomial S a b := by
  simp [moreePolynomial, thetaPolynomial, map_ofNat]

theorem thetaPolynomial_monic (R : Type*) [CommRing R] [Nontrivial R] (a : ℕ) :
    (thetaPolynomial R a).Monic := by
  have hpos : 0 < (2 : ℕ) ^ a := by positivity
  apply monic_X_pow_add
  refine (degree_add_le _ _).trans_lt ?_
  apply max_lt
  · refine degree_le_natDegree.trans_lt ?_
    have hle := natDegree_C_mul_le (3 : R) (X ^ (2 ^ a : ℕ))
    rw [natDegree_X_pow] at hle
    exact_mod_cast (show (C (3 : R) * X ^ (2 ^ a : ℕ)).natDegree < 2 ^ a * 2 by omega)
  · simpa using (show (0 : WithBot ℕ) < (2 ^ a * 2 : ℕ) by exact_mod_cast (by omega : 0 < 2 ^ a * 2))

theorem moreePolynomial_monic (R : Type*) [CommRing R] [Nontrivial R] (a b : ℕ) :
    (moreePolynomial R a b).Monic :=
  (thetaPolynomial_monic R a).mul (PisanoDensityCompat.monic_X_pow_sub_one (by positivity))

private theorem coprime_of_dvd_sub_const {F : Type*} [Field F] {P Q : F[X]} {c : F}
    (hc : c ≠ 0) (h : P ∣ Q - C c) : IsCoprime P Q := by
  obtain ⟨T, hT⟩ := h
  have he : Q = P * T + C c := sub_eq_iff_eq_add.mp hT
  refine ⟨-C c⁻¹ * T, C c⁻¹, ?_⟩
  rw [he]
  calc
    _ = C c⁻¹ * C c := by ring
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hc, map_one]

theorem moreePolynomial_separable_rat {a b : ℕ} (hab : a ≤ b) :
    (moreePolynomial ℚ a b).Separable := by
  apply (Polynomial.separable_map (algebraMap ℚ ℝ)).mp
  rw [moreePolynomial_map]
  let m := (2 : ℕ) ^ a
  let l := (2 : ℕ) ^ (b - a)
  have hm : m ≠ 0 := by positivity
  have hl : l ≠ 0 := by positivity
  have hb : (2 : ℕ) ^ b = m * l := by
    dsimp [m, l]
    rw [← pow_add, Nat.add_sub_of_le hab]
  let s : ℝ := Real.sqrt 5
  have hs : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : s ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  let u : ℝ := -(3 + s) / 2
  let v : ℝ := -(3 - s) / 2
  have huv : u * v = 1 := by
    dsimp [u, v]
    nlinarith only [hs]
  have hsuv : u + v = -3 := by dsimp [u, v]; ring
  have hne : u ≠ v := by intro h; exact hs0 (by dsimp [u, v] at h; linarith)
  have hu : u ^ 2 + 3 * u + 1 = 0 := by dsimp [u]; nlinarith only [hs]
  have hv : v ^ 2 + 3 * v + 1 = 0 := by dsimp [v]; nlinarith only [hs]
  have hnotRootOfUnity (x : ℝ) (hx : x ^ 2 + 3 * x + 1 = 0) : x ^ l ≠ 1 := by
    intro h
    have habs : |x| ^ l = 1 := by rw [← abs_pow, h, abs_one]
    have habs' := (pow_eq_one_iff_of_nonneg (abs_nonneg x) hl).mp habs
    rcases le_or_gt 0 x with h₀ | h₀
    · rw [abs_of_nonneg h₀] at habs'
      rw [habs'] at hx
      norm_num at hx
    · rw [abs_of_neg h₀] at habs'
      have : x = -1 := by linarith
      rw [this] at hx
      norm_num at hx
  let U : ℝ[X] := X ^ m - C u
  let V : ℝ[X] := X ^ m - C v
  let W : ℝ[X] := X ^ (m * l) - 1
  have hfactor : thetaPolynomial ℝ a = U * V := by
    change X ^ (m * 2) + (C 3 * X ^ m + 1) = _
    rw [pow_mul, show (C 3 : ℝ[X]) = -(C u + C v) by rw [← map_add, hsuv, map_neg, neg_neg],
      show (1 : ℝ[X]) = C u * C v by rw [← map_mul, huv, map_one]]
    dsimp [U, V]
    ring
  have hU : U.Separable := separable_X_pow_sub_C u (by exact_mod_cast hm)
    (left_ne_zero_of_mul_eq_one huv)
  have hV : V.Separable := separable_X_pow_sub_C v (by exact_mod_cast hm)
    (right_ne_zero_of_mul_eq_one huv)
  have hUV : IsCoprime U V := by
    apply coprime_of_dvd_sub_const (c := u - v) (sub_ne_zero.mpr hne)
    have h : V - C (u - v) = U := by simp only [U, V, map_sub]; ring
    rw [h]
  have hUW (x : ℝ) (hx : x ^ 2 + 3 * x + 1 = 0) :
      IsCoprime (X ^ m - C x) W := by
    apply coprime_of_dvd_sub_const (c := x ^ l - 1) (sub_ne_zero.mpr (hnotRootOfUnity x hx))
    have he : W - C (x ^ l - 1) = (X ^ m : ℝ[X]) ^ l - (C x) ^ l := by
      simp only [W, pow_mul, map_sub, map_pow, map_one]
      ring
    rw [he]
    exact sub_dvd_pow_sub_pow _ _ _
  have hW : W.Separable := by
    simpa only [W, map_one] using
      (separable_X_pow_sub_C (1 : ℝ) (n := m * l) (by exact_mod_cast mul_ne_zero hm hl) one_ne_zero)
  rw [moreePolynomial, hfactor, hb]
  exact (hU.mul hV hUV).mul hW ((hUW u hu).mul_left (hUW v hv))

abbrev MoreeField (a b : ℕ) := (moreePolynomial ℚ a b).SplittingField

theorem hasPrimeShare_polynomialPrimeSet {a b : ℕ} (hab : a ≤ b) :
    HasPrimeShare (polynomialPrimeSet a b)
      (1 / (Module.finrank ℚ (MoreeField a b) : ℝ)) := by
  let K := MoreeField a b
  let _ : NumberField K := ⟨⟩
  letI : IsSplittingField ℚ K (moreePolynomial ℚ a b) :=
    Polynomial.IsSplittingField.splittingField (moreePolynomial ℚ a b)
  let _ : IsGalois ℚ K :=
    IsGalois.of_separable_splitting_field (moreePolynomial_separable_rat hab)
  let f := moreePolynomial ℤ a b
  have hmap : f.map (Int.castRingHom ℚ) = moreePolynomial ℚ a b := moreePolynomial_map _ a b
  let _ : IsSplittingField ℚ K (f.map (Int.castRingHom ℚ)) := hmap.symm ▸ inferInstance
  apply hasPrimeShare_of_eventually_completelySplit K _
    (max 5 (max (NumberField.discr K).natAbs (f.resultant f.derivative).natAbs))
  intro p hp ht
  let _ : Fact p.Prime := ⟨hp⟩
  have h₀ : 5 < p := (le_max_left _ _).trans_lt ht
  have h₁ : (NumberField.discr K).natAbs < p := by omega
  have h₂ : (f.resultant f.derivative).natAbs < p := by omega
  have hnd : ¬ (p : ℤ) ∣ NumberField.discr K := by
    intro h
    have hn : p ∣ (NumberField.discr K).natAbs := by
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h
    exact h₁.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)) hn)
  have hun : IsUnramifiedIn (𝓞 K) (Dedekind.rationalPrimeIdeal p) :=
    (NumberField.not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) (Nat.prime_iff_prime_int.mp hp)).mp hnd
  have hfs := Dedekind.separable_reduction_of_large_prime f (moreePolynomial_monic ℤ a b)
    (hmap.symm ▸ moreePolynomial_separable_rat hab) p h₂
  rw [Dedekind.completelySplit_iff_polynomial_splits K f (moreePolynomial_monic ℤ a b) hp hun hfs,
    moreePolynomial_map, moreePolynomial, splits_mul (thetaPolynomial_monic _ _).ne_zero
      (PisanoDensityCompat.monic_X_pow_sub_one (by positivity)).ne_zero]
  exact ⟨fun h => h.2.2, fun h => ⟨by omega, by omega, h⟩⟩

end PisanoMoree

namespace PisanoMoree

private theorem inverse_pow_two_sub (j k : ℕ) (hk : k ≤ 2 * j) :
    (1 : ℝ) / 2 ^ (2 * j - k) = 2 ^ k * (1 / 4 : ℝ) ^ j := by
  rw [div_pow, one_pow, show (4 : ℝ) ^ j = 2 ^ (2 * j) by rw [pow_mul]; norm_num]
  have h : (2 : ℝ) ^ (2 * j) = 2 ^ (2 * j - k) * 2 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  rw [h]
  field_simp

/-- Moree's field degree statements suffice for the five immutable targets. -/
theorem anchors_of_moree_field_degrees
    (h : ∀ j, 2 ≤ j →
      Module.finrank ℚ (MoreeField j j) = 2 ^ (2 * j - 1) ∧
      Module.finrank ℚ (MoreeField j (j + 1)) = 2 ^ (2 * j) ∧
      Module.finrank ℚ (MoreeField (j - 1) j) = 2 ^ (2 * j - 2) ∧
      Module.finrank ℚ (MoreeField (j - 1) (j + 1)) = 2 ^ (2 * j - 1)) :
    R015718Anchor.density_1_9_1 ∧ R015718Anchor.density_1_9_2 ∧ R015718Anchor.density_1_9_4 ∧
      R015718Anchor.density_21_29_1 ∧ R015718Anchor.density_21_29_4 := by
  apply anchors_of_polynomialCounts
  intro j hj
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h j hj
  have H₁ := hasPrimeShare_polynomialPrimeSet (a := j) (b := j) le_rfl
  have H₂ := hasPrimeShare_polynomialPrimeSet (a := j) (b := j + 1) (Nat.le_succ j)
  have H₃ := hasPrimeShare_polynomialPrimeSet (a := j - 1) (b := j) (Nat.sub_le j 1)
  have H₄ := hasPrimeShare_polynomialPrimeSet (a := j - 1) (b := j + 1) (by omega)
  rw [h₁, Nat.cast_pow, Nat.cast_ofNat, inverse_pow_two_sub j 1 (by omega), pow_one] at H₁
  rw [h₂, Nat.cast_pow, Nat.cast_ofNat, ← Nat.sub_zero (2 * j),
    inverse_pow_two_sub j 0 (by omega), pow_zero, one_mul] at H₂
  rw [h₃, Nat.cast_pow, Nat.cast_ofNat, inverse_pow_two_sub j 2 (by omega)] at H₃
  rw [h₄, Nat.cast_pow, Nat.cast_ofNat, inverse_pow_two_sub j 1 (by omega), pow_one] at H₄
  exact ⟨H₁, H₂, by norm_num at H₃; exact H₃, H₄⟩

end PisanoMoree

namespace PisanoMoree

open Polynomial Complex

private theorem golden_minpoly (r : ℝ) (hr : r ^ 2 = r + 1)
    (hi : Irrational r) :
    minpoly ℚ (r : ℂ) = (X ^ 2 - (X + 1) : ℚ[X]) := by
  let f : ℚ[X] := X ^ 2 - (X + 1)
  have hdegLin : (X + (1 : ℚ[X])).degree = 1 := by
    simpa only [map_one] using degree_X_add_C (1 : ℚ)
  have hf : f.Monic := monic_X_pow_sub (by rw [hdegLin]; norm_num)
  have hz : aeval (r : ℂ) f = 0 := by
    simp only [f, map_sub, map_add, map_one, map_pow, aeval_X]
    norm_cast
    linarith [hr]
  have fint : IsIntegral ℚ (r : ℂ) := ⟨f, hf, hz⟩
  have hnQ : (r : ℂ) ∉ (algebraMap ℚ ℂ).range := by
    rintro ⟨q, hq⟩
    exact hi ⟨q, by simpa using congrArg Complex.re hq⟩
  have hnatDegreeLin : (X + (1 : ℚ[X])).natDegree = 1 := by
    simpa only [map_one] using natDegree_X_add_C (1 : ℚ)
  have hnatDegreePow : (X ^ 2 : ℚ[X]).natDegree = 2 := natDegree_X_pow 2
  have hde : f.natDegree = 2 := by
    apply (natDegree_sub_eq_left_of_natDegree_lt ?_).trans hnatDegreePow
    rw [hnatDegreeLin, hnatDegreePow]
    decide
  have hlow : 2 ≤ (minpoly ℚ (r : ℂ)).natDegree :=
    (minpoly.two_le_natDegree_iff fint).mpr hnQ
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic fint) hf
    (minpoly.dvd _ _ hz) (hde.trans_le hlow)).symm

/-- The positive golden ratio has no square root in a finite abelian
subextension of `ℂ/ℚ`. -/
theorem no_goldenRatio_square_in_abelian
    (E : IntermediateField ℚ ℂ) [hE : IsAbelianGalois ℚ E] (x : E) :
    (x : ℂ) ^ 2 ≠ (Real.goldenRatio : ℂ) := by
  intro hx
  have hre := congrArg Complex.re hx
  have him := congrArg Complex.im hx
  simp only [sq, mul_re, mul_im, ofReal_re, ofReal_im] at hre him
  have hxI : (x : ℂ).im = 0 := by
    by_contra h
    have hzero : (x : ℂ).re = 0 := by
      have hprod : (x : ℂ).re * (x : ℂ).im = 0 := by linarith
      exact (mul_eq_zero.mp hprod).resolve_right h
    rw [hzero, zero_mul, zero_sub] at hre
    nlinarith [Real.goldenRatio_pos, sq_nonneg (x : ℂ).im]
  let F := IntermediateField.adjoin ℚ ({(x : ℂ)} : Set ℂ)
  have hFE : F ≤ E := IntermediateField.adjoin_le_iff.mpr
    (Set.singleton_subset_iff.mpr x.2)
  letI : IsAbelianGalois ℚ F :=
    @IsAbelianGalois.of_algHom ℚ F E _ _ _ _ _ (IntermediateField.inclusion hFE) hE
  let realMap := IsScalarTower.toAlgHom ℚ ℝ ℂ
  have hFR : F ≤ realMap.fieldRange := by
    apply IntermediateField.adjoin_le_iff.mpr
    refine Set.singleton_subset_iff.mpr ⟨(x : ℂ).re, ?_⟩
    change ((x : ℂ).re : ℂ) = (x : ℂ)
    exact Complex.ext rfl (by simpa using hxI.symm)
  let u : F := ⟨x, IntermediateField.mem_adjoin_simple_self ℚ (x : ℂ)⟩
  let α : F := u ^ 2
  let β : F := 1 - α
  have hα : (α : ℂ) = (Real.goldenRatio : ℂ) := hx
  have hβ : (β : ℂ) = (Real.goldenConj : ℂ) := by
    change 1 - (α : ℂ) = _
    rw [hα, ← ofReal_one, ← ofReal_sub, Real.one_sub_goldenConj]
  have hmin : IsConjRoot ℚ β α := by
    change minpoly ℚ β = minpoly ℚ α
    calc
      minpoly ℚ β = minpoly ℚ (β : ℂ) :=
        (minpoly.algHom_eq F.val F.val.injective β).symm
      _ = minpoly ℚ (α : ℂ) := by
        rw [hβ, hα, golden_minpoly _ Real.goldenConj_sq Real.goldenConj_irrational,
          golden_minpoly _ Real.goldenRatio_sq Real.goldenRatio_irrational]
      _ = minpoly ℚ α := minpoly.algHom_eq F.val F.val.injective α
  obtain ⟨σ, hσ⟩ := hmin.exists_algEquiv
  have hσpow : (σ u) ^ 2 = β := by
    rw [← map_pow]
    exact hσ
  obtain ⟨y, hy⟩ := (AlgHom.mem_fieldRange.mp (hFR (σ u).2))
  change (y : ℂ) = (σ u : ℂ) at hy
  have hc := congrArg (fun z : F => (z : ℂ)) hσpow
  change (σ u : ℂ) ^ 2 = (β : ℂ) at hc
  rw [← hy, hβ, ← ofReal_pow] at hc
  have hneg : y ^ 2 = Real.goldenConj := ofReal_injective hc
  nlinarith only [sq_nonneg y, hneg, Real.goldenConj_neg]

end PisanoMoree

namespace PisanoMoree

open scoped IntermediateField
open IntermediateField Polynomial

theorem finrank_two_power_radical (F L : Type*) [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L] (a : ℕ) {s ζ : F}
    (hζ : IsPrimitiveRoot ζ (2 ^ a)) (hs : ¬ IsSquare s) {x : L}
    (hx : x ^ (2 ^ a : ℕ) = algebraMap F L s) (hgen : F⟮x⟯ = ⊤) :
    Module.finrank F L = 2 ^ a := by
  let n := (2 : ℕ) ^ a
  have hn : n ≠ 0 := by positivity
  let _ : NeZero n := ⟨hn⟩
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hs (IsSquare.zero)
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, zero_pow hn] at hx
    exact hs0 ((algebraMap F L).injective (hx.symm.trans (map_zero _).symm))
  have hζ' : IsPrimitiveRoot (algebraMap F L ζ) n :=
    hζ.map_of_injective (algebraMap F L).injective
  let ratio (σ : Gal(L/F)) := σ x / x
  have hr (σ : Gal(L/F)) : ratio σ ^ n = 1 := by
    dsimp [ratio]
    rw [div_pow, ← map_pow, hx, AlgEquiv.commutes]
    exact div_self (by intro h; exact hs0 ((algebraMap F L).injective (by simpa using h)))
  have hfix (σ τ : Gal(L/F)) : σ (ratio τ) = ratio τ := by
    obtain ⟨i, _, hi⟩ := hζ'.eq_pow_of_pow_eq_one (hr τ)
    rw [← hi, ← map_pow, AlgEquiv.commutes]
  let ρ : Gal(L/F) →* rootsOfUnity n L :=
    { toFun := fun σ => rootsOfUnity.mkOfPowEq _ (hr σ)
      map_one' := by
        apply rootsOfUnity.coe_injective
        change x / x = 1
        exact div_self hx0
      map_mul' := by
        intro σ τ
        apply rootsOfUnity.coe_injective
        change σ (τ x) / x = ratio σ * ratio τ
        have hτ : τ x = ratio τ * x := (div_mul_cancel₀ _ hx0).symm
        rw [hτ, map_mul, hfix]
        change ratio τ * σ x / x = (σ x / x) * ratio τ
        ring }
  have hρ : Function.Injective ρ := by
    intro σ τ h
    have hr : ratio σ = ratio τ := congrArg (fun z : rootsOfUnity n L => (z.val : L)) h
    have hx' : σ x = τ x := by
      calc
        σ x = ratio σ * x := (div_mul_cancel₀ _ hx0).symm
        _ = ratio τ * x := congrArg (· * x) hr
        _ = τ x := div_mul_cancel₀ _ hx0
    apply AlgEquiv.ext
    intro zz
    suffices he : σ.toAlgHom = τ.toAlgHom from DFunLike.congr_fun he zz
    refine AlgHom.ext_of_adjoin_eq_top (Algebra.adjoin_eq_top_of_primitive_element (IsAlgebraic.of_finite F x) hgen) ?_
    intro z hz
    simpa [Set.mem_singleton_iff.mp hz] using hx'
  have hd := Subgroup.card_dvd_of_injective ρ hρ
  rw [IsGalois.card_aut_eq_finrank F L, hζ'.card_rootsOfUnity] at hd
  obtain ⟨k, hk, hrank⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have he : k = a := by
    by_contra hh
    have hlt : k < a := lt_of_le_of_ne hk hh
    have hdvd : Module.finrank F L ∣ 2 ^ (a - 1) := by
      rw [hrank]
      exact pow_dvd_pow _ (by omega)
    have hp : (2 : ℕ) ^ a = 2 ^ (a - 1) * 2 := by
      rw [← pow_succ]
      congr 1
      omega
    have hmem : x ^ (2 ^ (a - 1) : ℕ) ∈ (⊥ : IntermediateField F L) := by
      rw [IsGalois.mem_bot_iff_fixed]
      intro σ
      have hσ : σ ^ (Module.finrank F L) = 1 := by
        rw [← IsGalois.card_aut_eq_finrank F L]
        exact pow_card_eq_one' (x := σ)
      have hρσ : ρ σ ^ (Module.finrank F L) = 1 := by rw [← map_pow, hσ, map_one]
      have hpow : ratio σ ^ (2 ^ (a - 1) : ℕ) = 1 := by
        obtain ⟨t, ht⟩ := hdvd
        rw [ht, pow_mul]
        have h := congrArg (fun z : rootsOfUnity n L => (z.val : L)) hρσ
        change ratio σ ^ (Module.finrank F L) = 1 at h
        rw [h, one_pow]
      change σ (x ^ _) = x ^ _
      rw [map_pow, show σ x = ratio σ * x from (div_mul_cancel₀ _ hx0).symm, mul_pow,
        hpow, one_mul]
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp hmem
    apply hs
    refine ⟨y, ?_⟩
    apply (algebraMap F L).injective
    rw [← sq, map_pow, hy, ← pow_mul, ← hp, hx]
  simpa only [he] using hrank

end PisanoMoree

namespace PisanoMoree

open Complex IntermediateField Polynomial
open scoped IntermediateField

noncomputable def complexZeta (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)

theorem complexZeta_isPrimitiveRoot (n : ℕ) (hn : n ≠ 0) :
    IsPrimitiveRoot (complexZeta n) n := Complex.isPrimitiveRoot_exp n hn

noncomputable def complexCyclo (n : ℕ) : IntermediateField ℚ ℂ := ℚ⟮complexZeta n⟯

instance complexCyclo_cyclotomic (n : ℕ) [NeZero n] :
    IsCyclotomicExtension {n} ℚ (complexCyclo n) :=
  (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin n ℚ ℂ
    (complexCyclo n) (complexZeta_isPrimitiveRoot n (NeZero.ne n))).mpr rfl

theorem complexCyclo_ab (n : ℕ) [NeZero n] :
    IsAbelianGalois ℚ (complexCyclo n) := IsCyclotomicExtension.isAbelianGalois {n} ℚ _

theorem pow_eq_one_mem_complexCyclo {n : ℕ} [NeZero n] {z : ℂ} (h : z ^ n = 1) :
    z ∈ complexCyclo n := by
  obtain ⟨i, _, rfl⟩ := (complexZeta_isPrimitiveRoot n (NeZero.ne n)).eq_pow_of_pow_eq_one h
  exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ _) _

noncomputable def goldenField : IntermediateField ℚ ℂ := ℚ⟮(Real.goldenRatio : ℂ)⟯

theorem goldenField_le_cyclo5 : goldenField ≤ complexCyclo 5 := by
  let z := complexZeta 5
  let C := complexCyclo 5
  have hz : z ∈ C := IntermediateField.mem_adjoin_simple_self ℚ z
  have hp := complexZeta_isPrimitiveRoot 5 (by decide : (5 : ℕ) ≠ 0)
  change IsPrimitiveRoot z 5 at hp
  let t := 1 + z + z ^ 4
  have ht : t ∈ C := add_mem (add_mem (one_mem C) hz) (pow_mem hz _)
  have hsum := hp.geom_sum_eq_zero (by decide : 1 < (5 : ℕ))
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hsum
  have hz5 := hp.pow_eq_one
  have hz8 : z ^ 8 = z ^ 3 := by
    rw [show (8 : ℕ) = 5 + 3 by decide, pow_add, hz5, one_mul]
  have ht2 : t ^ 2 - t - 1 = 0 := by
    dsimp [t]
    linear_combination (norm := ring_nf) hsum + 2 * (hz5 : z ^ 5 = 1) + hz8
  have hg : ((Real.goldenRatio : ℂ) + (Real.goldenConj : ℂ)) = 1 := by
    exact_mod_cast Real.goldenRatio_add_goldenConj
  have hm : ((Real.goldenRatio : ℂ) * (Real.goldenConj : ℂ)) = -1 := by
    exact_mod_cast Real.goldenRatio_mul_goldenConj
  have hh : (t - (Real.goldenRatio : ℂ)) * (t - (Real.goldenConj : ℂ)) = 0 := by
    linear_combination ht2 - t * hg + hm
  apply IntermediateField.adjoin_le_iff.mpr
  apply Set.singleton_subset_iff.mpr
  rcases mul_eq_zero.mp hh with h | h
  · exact sub_eq_zero.mp h ▸ ht
  · have hc : (Real.goldenConj : ℂ) ∈ C := sub_eq_zero.mp h ▸ ht
    have hcc : (1 : ℂ) - (Real.goldenConj : ℂ) = (Real.goldenRatio : ℂ) := by
      rw [← ofReal_one, ← ofReal_sub, Real.one_sub_goldenRatio]
    exact hcc ▸ sub_mem (one_mem C) hc

theorem goldenField_finrank : Module.finrank ℚ goldenField = 2 := by
  let f : ℚ[X] := X ^ 2 - (X + 1)
  have h := (golden_minpoly _ Real.goldenRatio_sq Real.goldenRatio_irrational)
  have hdegLin : (X + (1 : ℚ[X])).degree = 1 := by
    simpa only [map_one] using degree_X_add_C (1 : ℚ)
  have hnatDegreeLin : (X + (1 : ℚ[X])).natDegree = 1 := by
    simpa only [map_one] using natDegree_X_add_C (1 : ℚ)
  have hnatDegreePow : (X ^ 2 : ℚ[X]).natDegree = 2 := natDegree_X_pow 2
  have hf : f.Monic := monic_X_pow_sub (by rw [hdegLin]; norm_num)
  have hi : IsIntegral ℚ (Real.goldenRatio : ℂ) := by
    apply minpoly.ne_zero_iff.mp
    rw [h]
    exact hf.ne_zero
  rw [goldenField, IntermediateField.adjoin.finrank hi, h]
  apply (natDegree_sub_eq_left_of_natDegree_lt ?_).trans hnatDegreePow
  rw [hnatDegreeLin, hnatDegreePow]
  decide

noncomputable def moreeBase (b : ℕ) : IntermediateField ℚ ℂ := goldenField ⊔ complexCyclo (2 ^ b)

theorem moreeBase_finrank {b : ℕ} (hb : 1 ≤ b) :
    Module.finrank ℚ (moreeBase b) = 2 ^ b := by
  let n := (2 : ℕ) ^ b
  let _ : NeZero n := ⟨by positivity⟩
  let C₁ := complexCyclo 5
  let C₂ := complexCyclo n
  letI hC₁ : IsCyclotomicExtension {5} ℚ C₁ := complexCyclo_cyclotomic 5
  letI hC₂ : IsCyclotomicExtension {n} ℚ C₂ := complexCyclo_cyclotomic n
  have hcop : Nat.Coprime 5 n := (by decide : Nat.Coprime 5 2).pow_right b
  let _ : FiniteDimensional ℚ C₁ := IsCyclotomicExtension.finite_of_singleton 5 ℚ _
  let _ : FiniteDimensional ℚ C₂ := IsCyclotomicExtension.finite_of_singleton n ℚ _
  let _ : NeZero (Nat.lcm 5 n) := ⟨Nat.lcm_ne_zero (by decide) (NeZero.ne n)⟩
  let _ : IsCyclotomicExtension {Nat.lcm 5 n} ℚ (C₁ ⊔ C₂ : IntermediateField ℚ ℂ) :=
    @IntermediateField.isCyclotomicExtension_lcm_sup ℚ ℂ _ _ _ 5 n C₁ C₂
      hC₁ hC₂ inferInstance inferInstance
  have h₁ := IsCyclotomicExtension.finrank C₁ (cyclotomic.irreducible_rat (by decide : 0 < 5))
  have h₂ := IsCyclotomicExtension.finrank C₂ (cyclotomic.irreducible_rat (NeZero.pos n))
  have h₃ := IsCyclotomicExtension.finrank (C₁ ⊔ C₂ : IntermediateField ℚ ℂ)
    (cyclotomic.irreducible_rat (NeZero.pos (Nat.lcm 5 n)))
  have hld : C₁.LinearDisjoint C₂ := by
    apply IntermediateField.LinearDisjoint.of_finrank_sup
    rw [h₁, h₂, h₃, hcop.lcm_eq_mul, Nat.totient_mul hcop]
  change Module.finrank ℚ ↥(goldenField ⊔ C₂) = 2 ^ b
  rw [(hld.of_le goldenField_le_cyclo5 le_rfl).finrank_sup, goldenField_finrank, h₂]
  dsimp [n]
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
  rw [Nat.totient_prime_pow_succ Nat.prime_two, pow_succ]
  ring

end PisanoMoree

namespace PisanoMoree

open Complex IntermediateField Polynomial
open scoped IntermediateField

theorem complexCyclo_mono_dvd {n m : ℕ} [NeZero m] (h : n ∣ m) :
    complexCyclo n ≤ complexCyclo m := by
  apply IntermediateField.adjoin_le_iff.mpr
  apply Set.singleton_subset_iff.mpr
  obtain ⟨k, rfl⟩ := h
  have hn : n ≠ 0 := by
    intro hn
    exact NeZero.ne (n * k) (by simp [hn])
  apply pow_eq_one_mem_complexCyclo
  rw [pow_mul, (complexZeta_isPrimitiveRoot n hn).pow_eq_one, one_pow]

theorem moreeBase_mono {b c : ℕ} (h : b ≤ c) : moreeBase b ≤ moreeBase c :=
  sup_le_sup_left (complexCyclo_mono_dvd (pow_dvd_pow 2 h)) _

theorem moreeBase_ab (b : ℕ) : IsAbelianGalois ℚ (moreeBase b) := by
  have h₁ : 5 ∣ 5 * 2 ^ b := dvd_mul_right 5 _
  have h₂ : 2 ^ b ∣ 5 * 2 ^ b := dvd_mul_left _ 5
  let _ : NeZero (5 * 2 ^ b : ℕ) := ⟨by positivity⟩
  letI hAb : IsAbelianGalois ℚ (complexCyclo (5 * 2 ^ b)) := complexCyclo_ab (5 * 2 ^ b)
  have hle : moreeBase b ≤ complexCyclo (5 * 2 ^ b) :=
    sup_le (goldenField_le_cyclo5.trans (complexCyclo_mono_dvd h₁)) (complexCyclo_mono_dvd h₂)
  exact @IsAbelianGalois.of_algHom ℚ (moreeBase b) (complexCyclo (5 * 2 ^ b))
    _ _ _ _ _ (IntermediateField.inclusion hle) hAb

theorem goldenRatio_mem_moreeBase (b : ℕ) : (Real.goldenRatio : ℂ) ∈ moreeBase b :=
  (le_sup_left : goldenField ≤ moreeBase b)
    (IntermediateField.mem_adjoin_simple_self ℚ (Real.goldenRatio : ℂ))

theorem pow_two_eq_one_mem_moreeBase {b c : ℕ} (hbc : c ≤ b) {z : ℂ}
    (hz : z ^ (2 ^ c : ℕ) = 1) : z ∈ moreeBase b :=
  (le_sup_right : complexCyclo (2 ^ b) ≤ moreeBase b)
    (complexCyclo_mono_dvd (pow_dvd_pow 2 hbc) (pow_eq_one_mem_complexCyclo hz))

theorem complexZeta_pow_half (a : ℕ) :
    complexZeta (2 ^ (a + 1)) ^ (2 ^ a : ℕ) = -1 := by
  apply IsPrimitiveRoot.eq_neg_one_of_two_right
  have h := (complexZeta_isPrimitiveRoot (2 ^ (a + 1)) (by positivity)).pow_of_dvd
    (p := 2 ^ a) (by positivity) (by rw [pow_succ]; exact dvd_mul_right _ 2)
  have he : (2 : ℕ) ^ (a + 1) / 2 ^ a = 2 := by
    rw [pow_succ, Nat.mul_div_cancel_left _ (by positivity)]
  rwa [he] at h

private theorem exists_moree_radical {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) :
    ∃ (s : moreeBase b) (x : ℂ), ¬ IsSquare s ∧ x ^ (2 ^ (a - 1) : ℕ) = (s : ℂ) ∧
      x ^ (2 ^ a : ℕ) = -((Real.goldenRatio : ℂ) ^ 2) := by
  let φ : moreeBase b := ⟨(Real.goldenRatio : ℂ), goldenRatio_mem_moreeBase b⟩
  let z : moreeBase b := ⟨complexZeta (2 ^ 2), pow_two_eq_one_mem_moreeBase hb
    (complexZeta_isPrimitiveRoot (2 ^ 2) (by positivity)).pow_eq_one⟩
  let s := z * φ
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (s : ℂ) (n := 2 ^ (a - 1)) (by positivity)
  refine ⟨s, x, ?_, hx, ?_⟩
  · rintro ⟨v, hv⟩
    let B := moreeBase (max b 3)
    let _ := moreeBase_ab (max b 3)
    let u := complexZeta (2 ^ 3)
    have hu : u ^ 2 = complexZeta (2 ^ 2) := by
      unfold u complexZeta
      rw [pow_two, ← Complex.exp_add]
      push_cast
      congr 1
      ring
    have huM : u ∈ B := pow_two_eq_one_mem_moreeBase (le_max_right b 3)
      (complexZeta_isPrimitiveRoot (2 ^ 3) (by positivity)).pow_eq_one
    have hu0 : u ≠ 0 := Complex.exp_ne_zero _
    have hvM : (v : ℂ) ∈ B := moreeBase_mono (le_max_left b 3) v.2
    apply no_goldenRatio_square_in_abelian B ⟨(v : ℂ) / u, div_mem hvM huM⟩
    have hv' : (v : ℂ) ^ 2 = complexZeta (2 ^ 2) * (Real.goldenRatio : ℂ) := by
      rw [sq]
      exact congrArg (fun w : moreeBase b => (w : ℂ)) hv.symm
    change ((v : ℂ) / u) ^ 2 = _
    rw [div_pow, hv', ← hu, mul_div_cancel_left₀ _ (pow_ne_zero _ hu0)]
  · have hexp : (2 : ℕ) ^ a = 2 ^ (a - 1) * 2 := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hexp, pow_mul, hx]
    change (complexZeta (2 ^ 2) * (Real.goldenRatio : ℂ)) ^ 2 = _
    rw [mul_pow, show complexZeta (2 ^ 2) ^ 2 = -1 from complexZeta_pow_half 1, neg_one_mul]

end PisanoMoree

namespace PisanoMoree

open Complex IntermediateField Polynomial
open scoped IntermediateField

private theorem radical_finrank {b c : ℕ} (hcb : c ≤ b) {s : moreeBase b} {x : ℂ}
    (hs : ¬ IsSquare s) (hx : x ^ (2 ^ c : ℕ) = (s : ℂ)) :
    Module.finrank (moreeBase b) ((moreeBase b)⟮x⟯ : IntermediateField (moreeBase b) ℂ) =
      2 ^ c := by
  let B := moreeBase b
  let E := B⟮x⟯
  let n := (2 : ℕ) ^ c
  let P : B[X] := X ^ n - C s
  have hn : n ≠ 0 := by positivity
  have hP : P.Monic := monic_X_pow_sub_C s hn
  have hsplit : (P.map (algebraMap B ℂ)).Splits := IsAlgClosed.splits _
  have hroot (w : ℂ) : w ∈ P.rootSet ℂ ↔ w ^ n = (s : ℂ) := by
    rw [hP.mem_rootSet]
    simp [P, sub_eq_zero, show algebraMap B ℂ s = (s : ℂ) from rfl]
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, zero_pow hn] at hx
    have hs0 : s = 0 := Subtype.ext hx.symm
    exact hs (hs0 ▸ IsSquare.zero)
  have hxE : x ∈ E := IntermediateField.mem_adjoin_simple_self B x
  have hE : E = IntermediateField.adjoin B (P.rootSet ℂ) := by
    apply le_antisymm
    · exact IntermediateField.adjoin_le_iff.mpr
        (Set.singleton_subset_iff.mpr (IntermediateField.subset_adjoin B _ ((hroot x).mpr hx)))
    · apply IntermediateField.adjoin_le_iff.mpr
      intro w hw
      have hr : (w / x) ^ n = 1 := by
        rw [div_pow, (hroot w).mp hw, ← hx, div_self (pow_ne_zero _ hx0)]
      have hrB := pow_two_eq_one_mem_moreeBase hcb hr
      have hrE : w / x ∈ E := E.algebraMap_mem (⟨w / x, hrB⟩ : B)
      exact (div_mul_cancel₀ w hx0) ▸ mul_mem hrE hxE
  let _ : IsSplittingField B E P := hE.symm ▸ IntermediateField.adjoin_rootSet_isSplittingField hsplit
  let _ : FiniteDimensional B E := IsSplittingField.finiteDimensional E P
  let _ : IsGalois B E := IsGalois.of_separable_splitting_field (p := P)
    (separable_X_pow_sub_C s (by exact_mod_cast hn) (by
      intro h
      exact hs (h ▸ IsSquare.zero)))
  let ζ : B := ⟨complexZeta n, pow_two_eq_one_mem_moreeBase hcb
    (complexZeta_isPrimitiveRoot n hn).pow_eq_one⟩
  have hζ : IsPrimitiveRoot ζ n :=
    (complexZeta_isPrimitiveRoot n hn : IsPrimitiveRoot (B.val ζ) n).of_map_of_injective
      B.val.injective
  let t : E := ⟨x, hxE⟩
  have ht : t ^ n = algebraMap B E s := Subtype.ext hx
  have hgen : B⟮t⟯ = ⊤ := by
    apply (IntermediateField.map_injective (f := E.val))
    change IntermediateField.lift B⟮t⟯ = IntermediateField.lift (⊤ : IntermediateField B E)
    rw [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top] <;> rfl
  exact finrank_two_power_radical B E c hζ hs ht hgen

private theorem moreePolynomial_rootSet_iff (a b : ℕ) (z : ℂ) :
    z ∈ (moreePolynomial ℚ a b).rootSet ℂ ↔
      z ^ (2 ^ a : ℕ) = -((Real.goldenRatio : ℂ) ^ 2) ∨
      z ^ (2 ^ a : ℕ) = -((Real.goldenConj : ℂ) ^ 2) ∨ z ^ (2 ^ b : ℕ) = 1 := by
  rw [(moreePolynomial_monic ℚ a b).mem_rootSet]
  let φ := (Real.goldenRatio : ℂ)
  let ψ := (Real.goldenConj : ℂ)
  let w := z ^ (2 ^ a : ℕ)
  have hφ : φ ^ 2 = φ + 1 := by dsimp [φ]; exact_mod_cast Real.goldenRatio_sq
  have hψ : ψ ^ 2 = ψ + 1 := by dsimp [ψ]; exact_mod_cast Real.goldenConj_sq
  have hsum : φ + ψ = 1 := by dsimp [φ, ψ]; exact_mod_cast Real.goldenRatio_add_goldenConj
  have hprod : φ * ψ = -1 := by dsimp [φ, ψ]; exact_mod_cast Real.goldenRatio_mul_goldenConj
  have hsum' : φ ^ 2 + ψ ^ 2 = 3 := by linear_combination hφ + hψ + hsum
  have hprod' : φ ^ 2 * ψ ^ 2 = 1 := by rw [← mul_pow, hprod]; norm_num
  have hf : w ^ 2 + (3 * w + 1) = (w + φ ^ 2) * (w + ψ ^ 2) := by
    linear_combination -w * hsum' - hprod'
  simp only [moreePolynomial, thetaPolynomial, map_mul, map_add, map_sub,
    map_pow, map_one, aeval_X, aeval_C]
  rw [pow_mul]
  change ((w ^ 2 + (3 * w + 1)) * (z ^ (2 ^ b : ℕ) - 1) = 0) ↔ _
  rw [hf, mul_eq_zero, mul_eq_zero, or_assoc]
  simp only [sub_eq_zero, add_eq_zero_iff_eq_neg, w, φ, ψ]

theorem moreeField_finrank {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) (hab : a ≤ b) :
    Module.finrank ℚ (MoreeField a b) = 2 ^ (a + b - 1) := by
  obtain ⟨s, x, hs, hx, htheta⟩ := exists_moree_radical ha hb
  let B := moreeBase b
  let E : IntermediateField B ℂ := B⟮x⟯
  let F := E.restrictScalars ℚ
  let P := moreePolynomial ℚ a b
  let R := IntermediateField.adjoin ℚ (P.rootSet ℂ)
  have hsplit : (P.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  let φ := (Real.goldenRatio : ℂ)
  let ψ := (Real.goldenConj : ℂ)
  have hxF : x ∈ F := IntermediateField.mem_adjoin_simple_self B x
  have hR : F = R := by
    apply le_antisymm
    · have hxR : x ∈ R := IntermediateField.subset_adjoin ℚ _
        ((moreePolynomial_rootSet_iff a b x).mpr (Or.inl htheta))
      have hζR : complexZeta (2 ^ b) ∈ R := IntermediateField.subset_adjoin ℚ _
        ((moreePolynomial_rootSet_iff a b _).mpr
          (Or.inr (Or.inr (complexZeta_isPrimitiveRoot (2 ^ b) (by positivity)).pow_eq_one)))
      have hφ : φ ^ 2 = φ + 1 := by dsimp [φ]; exact_mod_cast Real.goldenRatio_sq
      have hφeq : φ = -(x ^ (2 ^ a : ℕ)) - 1 := by
        change x ^ (2 ^ a : ℕ) = -(φ ^ 2) at htheta
        rw [htheta, hφ]
        ring
      have hφR : φ ∈ R := hφeq ▸ sub_mem (neg_mem (pow_mem hxR _)) (one_mem R)
      have hBR : B ≤ R := sup_le
        (adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hφR))
        (adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hζR))
      have hER : E ≤ extendScalars hBR :=
        adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hxR)
      exact hER
    · apply IntermediateField.adjoin_le_iff.mpr
      intro z hz
      have hp : φ * ψ = -1 := by dsimp [φ, ψ]; exact_mod_cast Real.goldenRatio_mul_goldenConj
      have hφ0 : φ ≠ 0 := left_ne_zero_of_mul_eq_one (by
        calc
          φ * (-ψ) = -(φ * ψ) := by ring
          _ = 1 := by rw [hp, neg_neg])
      have hx0 : x ≠ 0 := by
        intro h
        rw [h, zero_pow (by positivity)] at htheta
        exact pow_ne_zero _ hφ0 (neg_eq_zero.mp htheta.symm)
      have hi : (x⁻¹) ^ (2 ^ a : ℕ) = -(ψ ^ 2) := by
        rw [inv_pow, htheta]
        change (-(φ ^ 2))⁻¹ = -(ψ ^ 2)
        apply inv_eq_of_mul_eq_one_left
        rw [neg_mul_neg, ← mul_pow, mul_comm ψ φ, hp]
        norm_num
      have hdiv (y : ℂ) (hyF : y ∈ F) (hy0 : y ≠ 0)
          (hzy : z ^ (2 ^ a : ℕ) = y ^ (2 ^ a : ℕ)) : z ∈ F := by
        have hrat : (z / y) ^ (2 ^ a : ℕ) = 1 := by rw [div_pow, hzy, div_self (pow_ne_zero _ hy0)]
        have hbmem := pow_two_eq_one_mem_moreeBase hab hrat
        have hFmem : z / y ∈ F := E.algebraMap_mem (⟨z / y, hbmem⟩ : B)
        exact (div_mul_cancel₀ z hy0) ▸ mul_mem hFmem hyF
      rcases (moreePolynomial_rootSet_iff a b z).mp hz with h | h | h
      · exact hdiv x hxF hx0 (h.trans htheta.symm)
      · exact hdiv x⁻¹ (inv_mem hxF) (inv_ne_zero hx0) (h.trans hi.symm)
      · exact E.algebraMap_mem (⟨z, pow_two_eq_one_mem_moreeBase le_rfl h⟩ : B)
  let _ : IsSplittingField ℚ F P := hR.symm ▸ IntermediateField.adjoin_rootSet_isSplittingField hsplit
  let e := IsSplittingField.algEquiv F P
  change Module.finrank ℚ P.SplittingField = _
  rw [← e.toLinearEquiv.finrank_eq]
  change Module.finrank ℚ E = _
  rw [← Module.finrank_mul_finrank ℚ B E, moreeBase_finrank (show 1 ≤ b by omega),
    radical_finrank (show a - 1 ≤ b by omega) hs hx, ← pow_add]
  congr 1
  omega

end PisanoMoree

/-!
The specialization follows Moree, Counting Divisors of Lucas Numbers (1998),
Section 3 and Table 1, with the Fibonacci zero-count cases from Vinson (1963)
as formalized by Corcholog. The two residue-pair calculations follow
@tczyzycki's Left to Solve activity note of November 28, 2026.
-/

namespace PisanoMoree

theorem all_five_densities :
    R015718Anchor.density_1_9_1 ∧ R015718Anchor.density_1_9_2 ∧ R015718Anchor.density_1_9_4 ∧
      R015718Anchor.density_21_29_1 ∧ R015718Anchor.density_21_29_4 := by
  apply anchors_of_moree_field_degrees
  intro j hj
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [moreeField_finrank (by omega) hj le_rfl]
    congr 1
    omega
  · rw [moreeField_finrank (by omega) (by omega) (Nat.le_succ j)]
    congr 1
    omega
  · rw [moreeField_finrank (by omega) hj (Nat.sub_le j 1)]
    congr 1
    omega
  · rw [moreeField_finrank (by omega) (by omega) (show j - 1 ≤ j + 1 by omega)]
    congr 1
    omega

end PisanoMoree

theorem OMA.solution : type_of% @OMA.S_oeis_a001176.main :=
  PisanoMoree.all_five_densities
