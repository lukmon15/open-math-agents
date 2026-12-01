import FormalConjectures.Wikipedia.HasseWeil
import Mathlib

-- Reduction HasseWeil.exists_hasMeromorphicContinuation.R2 of The Hasse--Weil conjecture for elliptic curves — exists hasMeromorphicContinuation
-- Credit: @Deathtr0yer

/-!
# Universe-descent and meromorphic completed-L-function reduction for Hasse--Weil

Reduces the universe-polymorphic HasseWeil.exists_hasMeromorphicContinuation (for elliptic curves
over number fields K : Type u) to two Type 0 hypotheses without strengthening meromorphicity
to entirety:
- H1: analyticity of E.LSeries on the half-plane of absolute convergence Re s > 3/2;
- H2: existence of a meromorphic completed Hasse--Weil L-function Λ : ℂ → ℂ, analytic on
  Re s > 3/2, matching c ^ (-x) * Γ(x) ^ [K : ℚ] * E.LSeries x on the real ray x > 2
  for some positive scale c.

main performs two reductions in one step:
1. Universe descent K : Type u → Shrink.{0} K : Type via invariance of WeierstrassCurve.LFunction
   under arbitrary field isomorphisms e : K ≃+* K' (Silverman Prop. VII.1.3(b) in all
   characteristics, minimal-model invariance of reduction data and split-multiplicative quadratic,
   and transport of HeightOneSpectrum, dicCompletion, and eulerProduct);
2. Division of the meromorphic completed L-function Λ by c ^ (-z) * Γ(z) ^ [K : ℚ] (using
   entirety of 1 / Γ), preserving global meromorphicity and analyticity on Re s > 3/2,
   followed by the identity principle from the real ray x > 2 to Re s > 3/2.
-/

namespace OMA.R_HasseWeil_exists_hasMeromorphicContinuation_R2

open WeierstrassCurve HasseWeil NumberField IsDedekindDomain
open scoped WithZero Topology

/-- Analyticity of E.LSeries on Re s > 3/2 over Type 0 number fields. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic],
    AnalyticOnNhd ℂ E.LSeries {s | (3 / 2 : ℝ) < s.re}

/-- Existence of a meromorphic completed Hasse--Weil L-function, analytic on Re s > 3/2,
matching c^(-x) Γ(x)^d L(E, x) on the real ray x > 2 (with d = [K : ℚ]) over Type 0
number fields. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic],
    ∃ (c : ℝ) (Λ : ℂ → ℂ), 0 < c ∧ Meromorphic Λ ∧
      AnalyticOnNhd ℂ Λ {s | (3 / 2 : ℝ) < s.re} ∧
      ∀ x : ℝ, 2 < x →
        Λ x = (c : ℂ) ^ (-(x : ℂ)) * Complex.Gamma x ^ Module.finrank ℚ K * E.LSeries x

/- ### Part 2: Silverman Prop. VII.1.3(b) over any ValuationRing -/

lemma variableChange_integral_of_unit_u {R : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [IsIntegral R W]
    (C : WeierstrassCurve.VariableChange K) [IsIntegral R (C • W)]
    (hu : ValuationRing.valuation R K C.u = 1) :
    ValuationRing.valuation R K C.r ≤ 1 ∧
      ValuationRing.valuation R K C.s ≤ 1 ∧
      ValuationRing.valuation R K C.t ≤ 1 := by
  let v := ValuationRing.valuation R K
  have hv_int : ∀ x : R, v (algebraMap R K x) ≤ 1 := fun x ↦
    (ValuationRing.mem_integer_iff R K (algebraMap R K x)).mpr ⟨x, rfl⟩
  have hWa1 : v W.a₁ ≤ 1 := by rw [← integralModel_a₁_eq R W]; exact hv_int _
  have hWa2 : v W.a₂ ≤ 1 := by rw [← integralModel_a₂_eq R W]; exact hv_int _
  have hWa3 : v W.a₃ ≤ 1 := by rw [← integralModel_a₃_eq R W]; exact hv_int _
  have hWa4 : v W.a₄ ≤ 1 := by rw [← integralModel_a₄_eq R W]; exact hv_int _
  have hWa6 : v W.a₆ ≤ 1 := by rw [← integralModel_a₆_eq R W]; exact hv_int _
  have hCa1 : v (C • W).a₁ ≤ 1 := by rw [← integralModel_a₁_eq R (C • W)]; exact hv_int _
  have hCa2 : v (C • W).a₂ ≤ 1 := by rw [← integralModel_a₂_eq R (C • W)]; exact hv_int _
  have hCa3 : v (C • W).a₃ ≤ 1 := by rw [← integralModel_a₃_eq R (C • W)]; exact hv_int _
  have hCa4 : v (C • W).a₄ ≤ 1 := by rw [← integralModel_a₄_eq R (C • W)]; exact hv_int _
  have hCa6 : v (C • W).a₆ ≤ 1 := by rw [← integralModel_a₆_eq R (C • W)]; exact hv_int _
  have hu' : v (C.u : K) = 1 := hu
  have hu0 : (C.u : K) ≠ 0 := C.u.ne_zero
  have ha1_eq : 2 * C.s = (C.u : K) * (C • W).a₁ - W.a₁ := by
    have h := W.variableChange_a₁ C
    rw [Units.val_inv_eq_inv_val] at h
    rw [h]; field_simp [hu0]; ring
  have hv2s : v (2 * C.s) ≤ 1 := by
    rw [ha1_eq]
    refine (v.map_sub _ _).trans (max_le ?_ hWa1)
    rw [map_mul, hu', one_mul]
    exact hCa1
  have ha2_eq : C.s ^ 2 = W.a₂ - C.s * W.a₁ + 3 * C.r - (C.u : K) ^ 2 * (C • W).a₂ := by
    have h := W.variableChange_a₂ C
    rw [Units.val_inv_eq_inv_val] at h
    rw [h]; field_simp [hu0]; ring
  have ha3_eq : 2 * C.t = (C.u : K) ^ 3 * (C • W).a₃ - W.a₃ - C.r * W.a₁ := by
    have h := W.variableChange_a₃ C
    rw [Units.val_inv_eq_inv_val] at h
    rw [h]; field_simp [hu0]; ring
  have ha4_eq : 3 * C.r ^ 2 = (C.u : K) ^ 4 * (C • W).a₄ - W.a₄ + C.s * W.a₃ -
      2 * C.r * W.a₂ + C.t * W.a₁ + C.r * C.s * W.a₁ + 2 * C.s * C.t := by
    have h := W.variableChange_a₄ C
    rw [Units.val_inv_eq_inv_val] at h
    rw [h]; field_simp [hu0]; ring
  have ha6_eq : C.r ^ 3 - C.t ^ 2 = (C.u : K) ^ 6 * (C • W).a₆ - W.a₆ - C.r * W.a₄ -
      C.r ^ 2 * W.a₂ + C.t * W.a₃ + C.r * C.t * W.a₁ := by
    have h := W.variableChange_a₆ C
    rw [Units.val_inv_eq_inv_val] at h
    rw [h]; field_simp [hu0]; ring
  have hv_nat : ∀ n : ℕ, v (n : K) ≤ 1 := fun n ↦ by
    have h : (n : K) = algebraMap R K (n : R) := by simp
    rw [h]; exact hv_int _
  have hv_u_pow : ∀ k : ℕ, v ((C.u : K) ^ k) = 1 := fun k ↦ by rw [map_pow, hu', one_pow]
  -- Step 1: v C.r ≤ 1.
  have hvr_le : v C.r ≤ 1 := by
    by_contra hr_gt
    push Not at hr_gt
    have hr_pos : 0 < v C.r := zero_le.trans_lt hr_gt
    have hr2 : v C.r < v (C.r ^ 2) := by
      rw [map_pow, sq]; exact lt_mul_of_one_lt_right hr_pos hr_gt
    have hr2_pos : 0 < v (C.r ^ 2) := hr_pos.trans hr2
    have hr3 : v (C.r ^ 2) < v (C.r ^ 3) := by
      rw [map_pow, map_pow, pow_succ]; exact lt_mul_of_one_lt_right (pow_pos hr_pos 2) hr_gt
    have hr3_gt1 : 1 < v (C.r ^ 3) := hr_gt.trans (hr2.trans hr3)
    have hrt_eq : v (C.r ^ 3) = v (C.t ^ 2) := by
      rcases lt_trichotomy (v (C.r ^ 3)) (v (C.t ^ 2)) with hlt | heq | hgt
      · exfalso
        have h_lhs : v (C.r ^ 3 - C.t ^ 2) = v (C.t ^ 2) := v.map_sub_eq_of_lt_right hlt
        have ht_gt1 : 1 < v C.t := by
          by_contra ht_le; push Not at ht_le
          have : v (C.t ^ 2) ≤ 1 := by rw [map_pow]; exact pow_le_one' ht_le 2
          exact (hr3_gt1.trans hlt).not_ge this
        have ht_pos : 0 < v C.t := zero_le.trans_lt ht_gt1
        have hrt_lt : v C.r * v C.t < v (C.t ^ 2) := by
          by_contra hge; push Not at hge
          have h1 : v (C.t ^ 2) ^ 3 ≤ (v C.r * v C.t) ^ 3 := pow_le_pow_left' hge 3
          have h2 : (v C.r * v C.t) ^ 3 = v (C.r ^ 3) * (v C.t) ^ 3 := by
            rw [mul_pow, map_pow]
          have h3 : v (C.t ^ 2) ^ 3 = v (C.t ^ 2) * (v C.t) ^ 4 := by
            rw [map_pow, ← pow_mul, ← pow_add]
          have ht3_pos : 0 < (v C.t) ^ 3 := pow_pos ht_pos 3
          have h4 : (v C.t) ^ 3 < (v C.t) ^ 4 := by
            rw [pow_succ]; exact lt_mul_of_one_lt_right ht3_pos ht_gt1
          have h5a : v (C.r ^ 3) * (v C.t) ^ 3 < v (C.t ^ 2) * (v C.t) ^ 3 :=
            (mul_lt_mul_iff_left₀ ht3_pos).mpr hlt
          have h5b : v (C.t ^ 2) * (v C.t) ^ 3 < v (C.t ^ 2) * (v C.t) ^ 4 :=
            (mul_lt_mul_iff_right₀ (zero_le.trans_lt (hr3_gt1.trans hlt))).mpr h4
          rw [h2, h3] at h1
          exact (h5a.trans h5b).not_ge h1
        have h_rhs : v ((C.u : K) ^ 6 * (C • W).a₆ - W.a₆ - C.r * W.a₄ -
            C.r ^ 2 * W.a₂ + C.t * W.a₃ + C.r * C.t * W.a₁) < v (C.t ^ 2) := by
          refine v.map_add_lt ?_ ?_
          · refine v.map_add_lt ?_ ?_
            · refine v.map_sub_lt ?_ ?_
              · refine v.map_sub_lt ?_ ?_
                · refine v.map_sub_lt ?_ ?_
                  · rw [map_mul, hv_u_pow, one_mul]; exact hCa6.trans_lt (hr3_gt1.trans hlt)
                  · exact hWa6.trans_lt (hr3_gt1.trans hlt)
                · rw [map_mul]; exact (mul_le_of_le_one_right zero_le hWa4).trans_lt
                    ((hr2.trans hr3).trans hlt)
              · rw [map_mul]; exact (mul_le_of_le_one_right zero_le hWa2).trans_lt (hr3.trans hlt)
            · rw [map_mul]; refine (mul_le_of_le_one_right zero_le hWa3).trans_lt ?_
              rw [map_pow, sq]; exact lt_mul_of_one_lt_right ht_pos ht_gt1
          · rw [map_mul, map_mul]; exact (mul_le_of_le_one_right zero_le hWa1).trans_lt hrt_lt
        rw [ha6_eq] at h_lhs
        exact h_rhs.ne h_lhs
      · exact heq
      · exfalso
        have h_lhs : v (C.r ^ 3 - C.t ^ 2) = v (C.r ^ 3) := v.map_sub_eq_of_lt_left hgt
        have hrt_lt : v C.r * v C.t < v (C.r ^ 3) := by
          by_contra hge; push Not at hge
          have h1 : v (C.r ^ 3) ^ 2 ≤ (v C.r * v C.t) ^ 2 := pow_le_pow_left' hge 2
          have h2 : (v C.r * v C.t) ^ 2 = (v C.r) ^ 2 * v (C.t ^ 2) := by
            rw [mul_pow, map_pow]
          have h3 : v (C.r ^ 3) ^ 2 = (v C.r) ^ 3 * v (C.r ^ 3) := by
            rw [map_pow, ← pow_mul, ← pow_add]
          have h4 : (v C.r) ^ 2 < (v C.r) ^ 3 := by
            rw [← map_pow, ← map_pow]; exact hr3
          have h5a : (v C.r) ^ 2 * v (C.t ^ 2) < (v C.r) ^ 2 * v (C.r ^ 3) :=
            (mul_lt_mul_iff_right₀ (pow_pos hr_pos 2)).mpr hgt
          have h5b : (v C.r) ^ 2 * v (C.r ^ 3) < (v C.r) ^ 3 * v (C.r ^ 3) :=
            (mul_lt_mul_iff_left₀ (zero_le.trans_lt hr3_gt1)).mpr h4
          rw [h2, h3] at h1
          exact (h5a.trans h5b).not_ge h1
        have ht_lt : v C.t < v (C.r ^ 3) := by
          by_cases ht1 : v C.t ≤ 1
          · exact ht1.trans_lt hr3_gt1
          · push Not at ht1
            have : v C.t < v (C.t ^ 2) := by
              rw [map_pow, sq]; exact lt_mul_of_one_lt_right (zero_le.trans_lt ht1) ht1
            exact this.trans hgt
        have h_rhs : v ((C.u : K) ^ 6 * (C • W).a₆ - W.a₆ - C.r * W.a₄ -
            C.r ^ 2 * W.a₂ + C.t * W.a₃ + C.r * C.t * W.a₁) < v (C.r ^ 3) := by
          refine v.map_add_lt ?_ ?_
          · refine v.map_add_lt ?_ ?_
            · refine v.map_sub_lt ?_ ?_
              · refine v.map_sub_lt ?_ ?_
                · refine v.map_sub_lt ?_ ?_
                  · rw [map_mul, hv_u_pow, one_mul]; exact hCa6.trans_lt hr3_gt1
                  · exact hWa6.trans_lt hr3_gt1
                · rw [map_mul]; exact (mul_le_of_le_one_right zero_le hWa4).trans_lt (hr2.trans hr3)
              · rw [map_mul]; exact (mul_le_of_le_one_right zero_le hWa2).trans_lt hr3
            · rw [map_mul]; exact (mul_le_of_le_one_right zero_le hWa3).trans_lt ht_lt
          · rw [map_mul, map_mul]; exact (mul_le_of_le_one_right zero_le hWa1).trans_lt hrt_lt
        rw [ha6_eq] at h_lhs
        exact h_rhs.ne h_lhs
    -- Split on whether v 2 = 1 or v 2 < 1.
    have hv2_le : v (2 : K) ≤ 1 := hv_nat 2
    rcases hv2_le.eq_or_lt with hv2_eq | hv2_lt
    · -- Residue char != 2: a3 gives v t <= v r, contradicting v (r^3) = v (t^2).
      have hvt_le : v C.t ≤ v C.r := by
        have h2t : v (2 * C.t) ≤ v C.r := by
          rw [ha3_eq]
          refine (v.map_sub _ _).trans (max_le ?_ ?_)
          · refine (v.map_sub _ _).trans (max_le ?_ (hWa3.trans hr_gt.le))
            rw [map_mul, hv_u_pow, one_mul]; exact hCa3.trans hr_gt.le
          · rw [map_mul]; exact mul_le_of_le_one_right zero_le hWa1
        rwa [map_mul, hv2_eq, one_mul] at h2t
      have h1 : v (C.t ^ 2) ≤ v (C.r ^ 2) := by
        rw [map_pow, map_pow]; exact pow_le_pow_left' hvt_le 2
      exact (h1.trans_lt hr3).ne hrt_eq.symm
    · -- Residue char = 2: v 3 = 1, v s < v r, v t < v (r^2), contradicting a4.
      have hv3_eq : v (3 : K) = 1 := by
        have h3 : (3 : K) = 2 + 1 := by norm_num
        rw [h3, v.map_add_eq_of_lt_right (by simpa using hv2_lt), map_one]
      have hvs_lt : v C.s < v C.r := by
        by_contra hs_ge; push Not at hs_ge
        have hs_gt1 : 1 < v C.s := hr_gt.trans_le hs_ge
        have hs2 : v C.s < v (C.s ^ 2) := by
          rw [map_pow, sq]; exact lt_mul_of_one_lt_right (zero_le.trans_lt hs_gt1) hs_gt1
        have h_rhs : v (W.a₂ - C.s * W.a₁ + 3 * C.r - (C.u : K) ^ 2 * (C • W).a₂) < v (C.s ^ 2) := by
          refine v.map_sub_lt ?_ ?_
          · refine v.map_add_lt ?_ ?_
            · refine v.map_sub_lt (hWa2.trans_lt (hs_gt1.trans hs2)) ?_
              rw [map_mul]; exact (mul_le_of_le_one_right zero_le hWa1).trans_lt hs2
            · rw [map_mul, hv3_eq, one_mul]; exact hs_ge.trans_lt hs2
          · rw [map_mul, hv_u_pow, one_mul]; exact hCa2.trans_lt (hs_gt1.trans hs2)
        rw [← ha2_eq] at h_rhs
        exact h_rhs.ne rfl
      have hvt_lt_r2 : v C.t < v (C.r ^ 2) := by
        by_contra hge; push Not at hge
        have h1 : v (C.r ^ 2) ^ 2 ≤ v C.t ^ 2 := pow_le_pow_left' hge 2
        have h2 : v (C.r ^ 2) ^ 2 = v (C.r ^ 3) * v C.r := by
          rw [map_pow, map_pow, ← pow_mul, ← pow_succ]
        have h3 : v (C.r ^ 3) < v (C.r ^ 3) * v C.r :=
          lt_mul_of_one_lt_right (zero_le.trans_lt hr3_gt1) hr_gt
        rw [h2, ← map_pow] at h1
        exact (h3.trans_le h1).ne hrt_eq
      have h_lhs : v (3 * C.r ^ 2) = v (C.r ^ 2) := by rw [map_mul, hv3_eq, one_mul]
      have h_rhs : v ((C.u : K) ^ 4 * (C • W).a₄ - W.a₄ + C.s * W.a₃ -
          2 * C.r * W.a₂ + C.t * W.a₁ + C.r * C.s * W.a₁ + 2 * C.s * C.t) < v (C.r ^ 2) := by
        refine v.map_add_lt ?_ ?_
        · refine v.map_add_lt ?_ ?_
          · refine v.map_add_lt ?_ ?_
            · refine v.map_sub_lt ?_ ?_
              · refine v.map_add_lt ?_ ?_
                · refine v.map_sub_lt ?_ ?_
                  · rw [map_mul, hv_u_pow, one_mul]; exact hCa4.trans_lt (hr_gt.trans hr2)
                  · exact hWa4.trans_lt (hr_gt.trans hr2)
                · rw [map_mul]; exact (mul_le_of_le_one_right zero_le hWa3).trans_lt (hvs_lt.trans hr2)
              · rw [map_mul, map_mul]
                exact (mul_le_of_le_one_right zero_le hWa2).trans_lt
                  ((mul_le_of_le_one_left zero_le hv2_le).trans_lt hr2)
            · rw [map_mul]; exact (mul_le_of_le_one_right zero_le hWa1).trans_lt hvt_lt_r2
          · rw [map_mul, map_mul]
            refine (mul_le_of_le_one_right zero_le hWa1).trans_lt ?_
            rw [map_pow, sq]
            exact (mul_lt_mul_iff_right₀ hr_pos).mpr hvs_lt
        · rw [map_mul]
          exact (mul_le_of_le_one_left zero_le hv2s).trans_lt hvt_lt_r2
      rw [← ha4_eq, h_lhs] at h_rhs
      exact h_rhs.ne rfl
  -- Step 2: v C.s ≤ 1 from a2.
  have hvs_le : v C.s ≤ 1 := by
    by_contra hs_gt; push Not at hs_gt
    have hs2 : v C.s < v (C.s ^ 2) := by
      rw [map_pow, sq]; exact lt_mul_of_one_lt_right (zero_le.trans_lt hs_gt) hs_gt
    have h_rhs : v (W.a₂ - C.s * W.a₁ + 3 * C.r - (C.u : K) ^ 2 * (C • W).a₂) < v (C.s ^ 2) := by
      refine v.map_sub_lt ?_ ?_
      · refine v.map_add_lt ?_ ?_
        · refine v.map_sub_lt (hWa2.trans_lt (hs_gt.trans hs2)) ?_
          rw [map_mul]; exact (mul_le_of_le_one_right zero_le hWa1).trans_lt hs2
        · rw [map_mul]; exact (mul_le_one' (hv_nat 3) hvr_le).trans_lt (hs_gt.trans hs2)
      · rw [map_mul, hv_u_pow, one_mul]; exact hCa2.trans_lt (hs_gt.trans hs2)
    rw [← ha2_eq] at h_rhs
    exact h_rhs.ne rfl
  -- Step 3: v C.t ≤ 1 from a6.
  have hvt_le : v C.t ≤ 1 := by
    by_contra ht_gt; push Not at ht_gt
    have ht2 : v C.t < v (C.t ^ 2) := by
      rw [map_pow, sq]; exact lt_mul_of_one_lt_right (zero_le.trans_lt ht_gt) ht_gt
    have ht2_eq : C.t ^ 2 = W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
        C.r * C.t * W.a₁ - (C.u : K) ^ 6 * (C • W).a₆ := by
      linear_combination -ha6_eq
    have h_rhs : v (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
        C.r * C.t * W.a₁ - (C.u : K) ^ 6 * (C • W).a₆) < v (C.t ^ 2) := by
      refine v.map_sub_lt ?_ ?_
      · refine v.map_sub_lt ?_ ?_
        · refine v.map_sub_lt ?_ ?_
          · refine v.map_add_lt ?_ ?_
            · refine v.map_add_lt ?_ ?_
              · refine v.map_add_lt (hWa6.trans_lt (ht_gt.trans ht2)) ?_
                rw [map_mul]; exact (mul_le_one' hvr_le hWa4).trans_lt (ht_gt.trans ht2)
              · rw [map_mul, map_pow]; exact (mul_le_one' (pow_le_one' hvr_le 2) hWa2).trans_lt (ht_gt.trans ht2)
            · rw [map_pow]; exact (pow_le_one' hvr_le 3).trans_lt (ht_gt.trans ht2)
          · rw [map_mul]; exact (mul_le_of_le_one_right zero_le hWa3).trans_lt ht2
        · rw [map_mul, map_mul]
          exact (mul_le_of_le_one_right zero_le hWa1).trans_lt
            ((mul_le_of_le_one_left zero_le hvr_le).trans_lt ht2)
      · rw [map_mul, hv_u_pow, one_mul]; exact hCa6.trans_lt (ht_gt.trans ht2)
    rw [← ht2_eq] at h_rhs
    exact h_rhs.ne rfl
  exact ⟨hvr_le, hvs_le, hvt_le⟩

/- ### Part 3: Local polynomial invariance under minimal-model variable change and DVR isomorphisms -/

lemma split_poly_variableChange {F : Type*} [Field F] (W : WeierstrassCurve F)
    (C : WeierstrassCurve.VariableChange F) :
    Polynomial.C (C • W).c₄ * Polynomial.X ^ 2 +
      Polynomial.C ((C • W).a₁ * (C • W).c₄) * Polynomial.X -
      Polynomial.C (54 * (C • W).b₆ - 3 * (C • W).b₂ * (C • W).b₄ + (C • W).a₂ * (C • W).c₄) =
    Polynomial.C ((C.u⁻¹ : F) ^ 6) *
      (Polynomial.C W.c₄ * Polynomial.X ^ 2 + Polynomial.C (W.a₁ * W.c₄) * Polynomial.X -
        Polynomial.C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)).comp
        (Polynomial.C (C.u : F) * Polynomial.X + Polynomial.C C.s) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.X_comp, Polynomial.pow_comp]
  have h0 : 54 * (C • W).b₆ - 3 * (C • W).b₂ * (C • W).b₄ + (C • W).a₂ * (C • W).c₄ =
      (C.u⁻¹ : F) ^ 6 * (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄ -
        W.a₁ * W.c₄ * C.s - W.c₄ * C.s ^ 2) := by
    rw [WeierstrassCurve.variableChange_a₂, WeierstrassCurve.variableChange_b₂,
      WeierstrassCurve.variableChange_b₄, WeierstrassCurve.variableChange_b₆,
      WeierstrassCurve.variableChange_c₄]
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      Units.val_inv_eq_inv_val]
    field_simp [hu]; ring
  have h1 : (C • W).a₁ * (C • W).c₄ =
      (C.u⁻¹ : F) ^ 6 * (2 * W.c₄ * (C.u : F) * C.s + W.a₁ * W.c₄ * (C.u : F)) := by
    simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_c₄,
      Units.val_inv_eq_inv_val]
    field_simp [hu]; ring
  have h2 : (C • W).c₄ = (C.u⁻¹ : F) ^ 6 * (W.c₄ * (C.u : F) ^ 2) := by
    simp only [WeierstrassCurve.variableChange_c₄, Units.val_inv_eq_inv_val]
    field_simp [hu]
  rw [h0, h1, h2]
  simp only [Polynomial.C_mul, Polynomial.C_add, Polynomial.C_sub, Polynomial.C_pow,
    Polynomial.C_ofNat]
  ring

lemma splits_variableChange_iff {F : Type*} [Field F] (W : WeierstrassCurve F)
    (C : WeierstrassCurve.VariableChange F) :
    (Polynomial.C (C • W).c₄ * Polynomial.X ^ 2 +
      Polynomial.C ((C • W).a₁ * (C • W).c₄) * Polynomial.X -
      Polynomial.C (54 * (C • W).b₆ - 3 * (C • W).b₂ * (C • W).b₄ + (C • W).a₂ * (C • W).c₄)).Splits ↔
    (Polynomial.C W.c₄ * Polynomial.X ^ 2 + Polynomial.C (W.a₁ * W.c₄) * Polynomial.X -
      Polynomial.C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)).Splits := by
  have fwd : ∀ (W₀ : WeierstrassCurve F) (C₀ : WeierstrassCurve.VariableChange F),
      (Polynomial.C W₀.c₄ * Polynomial.X ^ 2 + Polynomial.C (W₀.a₁ * W₀.c₄) * Polynomial.X -
        Polynomial.C (54 * W₀.b₆ - 3 * W₀.b₂ * W₀.b₄ + W₀.a₂ * W₀.c₄)).Splits →
      (Polynomial.C (C₀ • W₀).c₄ * Polynomial.X ^ 2 +
        Polynomial.C ((C₀ • W₀).a₁ * (C₀ • W₀).c₄) * Polynomial.X -
        Polynomial.C (54 * (C₀ • W₀).b₆ - 3 * (C₀ • W₀).b₂ * (C₀ • W₀).b₄ + (C₀ • W₀).a₂ * (C₀ • W₀).c₄)).Splits := by
    intro W₀ C₀ hS
    rw [split_poly_variableChange W₀ C₀]
    refine (hS.comp_of_natDegree_le_one ?_).C_mul _
    compute_degree!
  refine ⟨fun h ↦ ?_, fwd W C⟩
  simpa using fwd (C • W) C⁻¹ h

lemma card_affinePoint_variableChange {F : Type*} [Field F] (W : WeierstrassCurve F)
    [hW : W.IsElliptic] (C : WeierstrassCurve.VariableChange F) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  have hEllC : (C • W).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.variableChange_Δ]
    exact (C.u⁻¹.isUnit.pow 12).mul (W.isElliptic_iff.mp hW)
  have hEq_iff : ∀ (W₀ : WeierstrassCurve F) (C₀ : WeierstrassCurve.VariableChange F) (x y : F),
      W₀.toAffine.Equation x y →
      (C₀ • W₀).toAffine.Equation ((C₀.u⁻¹ : F) ^ 2 * (x - C₀.r))
        ((C₀.u⁻¹ : F) ^ 3 * (y - C₀.s * (x - C₀.r) - C₀.t)) := by
    intro W₀ C₀ x y hxy
    rw [WeierstrassCurve.Affine.equation_iff'] at hxy ⊢
    simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆, Units.val_inv_eq_inv_val]
    have hu0 : (C₀.u : F) ≠ 0 := C₀.u.ne_zero
    field_simp [hu0]
    linear_combination hxy
  have hNs : ∀ (W₀ : WeierstrassCurve F) [W₀.IsElliptic] (C₀ : WeierstrassCurve.VariableChange F)
      [(C₀ • W₀).IsElliptic] (x y : F),
      W₀.toAffine.Nonsingular x y →
      (C₀ • W₀).toAffine.Nonsingular ((C₀.u⁻¹ : F) ^ 2 * (x - C₀.r))
        ((C₀.u⁻¹ : F) ^ 3 * (y - C₀.s * (x - C₀.r) - C₀.t)) := by
    intro W₀ _ C₀ _ x y hxy
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular] at hxy ⊢
    exact hEq_iff W₀ C₀ x y hxy
  have hu0 : (C.u : F) ≠ 0 := C.u.ne_zero
  refine Nat.card_congr
    { toFun := fun P ↦ match P with
        | .zero => .zero
        | .some x y h => .some ((C.u : F) ^ 2 * x + C.r)
            ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) (by
              have h1 := hNs (C • W) C⁻¹ x y h
              have hc : C⁻¹ • (C • W) = W := inv_smul_smul C W
              have hx : (((C⁻¹).u⁻¹ : F) ^ 2 * (x - (C⁻¹).r)) = (C.u : F) ^ 2 * x + C.r := by
                rw [WeierstrassCurve.VariableChange.inv_def]
                simp only [inv_inv, Units.val_inv_eq_inv_val]
                field_simp [hu0]; ring
              have hy : (((C⁻¹).u⁻¹ : F) ^ 3 * (y - (C⁻¹).s * (x - (C⁻¹).r) - (C⁻¹).t)) =
                  (C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t := by
                rw [WeierstrassCurve.VariableChange.inv_def]
                simp only [inv_inv, Units.val_inv_eq_inv_val]
                field_simp [hu0]; ring
              rw [hc, hx, hy] at h1
              exact h1)
      invFun := fun P ↦ match P with
        | .zero => .zero
        | .some x y h => .some ((C.u⁻¹ : F) ^ 2 * (x - C.r))
            ((C.u⁻¹ : F) ^ 3 * (y - C.s * (x - C.r) - C.t)) (hNs W C x y h)
      left_inv := fun P ↦ by
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [WeierstrassCurve.Affine.Point.some.injEq]
          constructor <;> (field_simp [hu0]; ring)
      right_inv := fun P ↦ by
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [WeierstrassCurve.Affine.Point.some.injEq]
          constructor <;> (field_simp [hu0]; ring) }

lemma dvr_prime_eq_maximalIdeal {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (I : Ideal R) (hpr : I.IsPrime) (hne : I ≠ ⊥) :
    I = (IsDiscreteValuationRing.maximalIdeal R).asIdeal :=
  IsLocalRing.eq_maximalIdeal (hpr.isMaximal hne)

open scoped Classical in
lemma localPolynomial_eq_of_isMinimal_variableChange {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W₁ : WeierstrassCurve K) [h1 : IsMinimal R W₁] [hEll : W₁.IsElliptic]
    (C : WeierstrassCurve.VariableChange K) [h2 : IsMinimal R (C • W₁)] :
    (letI q : ℤ := Nat.card (IsLocalRing.ResidueField R)
     letI a : ℤ := q + 1 - (Nat.card (W₁.reduction R).toAffine.Point)
     if W₁.HasGoodReduction R then 1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2
     else if W₁.HasSplitMultiplicativeReduction R then 1 - Polynomial.X
     else if W₁.HasMultiplicativeReduction R then 1 + Polynomial.X
     else 1) =
    (letI q : ℤ := Nat.card (IsLocalRing.ResidueField R)
     letI a : ℤ := q + 1 - (Nat.card ((C • W₁).reduction R).toAffine.Point)
     if (C • W₁).HasGoodReduction R then 1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2
     else if (C • W₁).HasSplitMultiplicativeReduction R then 1 - Polynomial.X
     else if (C • W₁).HasMultiplicativeReduction R then 1 + Polynomial.X
     else 1) := by
  have hΔ_le1 : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) (C • W₁).Δ ≤
      IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) W₁.Δ := by
    by_contra hlt; push Not at hlt
    have hm := h1.val_Δ_maximal.2 (show IsIntegral R (C • W₁) from inferInstance)
    have haux : WeierstrassCurve.valuation_Δ_aux R ((1 : WeierstrassCurve.VariableChange K) • W₁) ≤
        WeierstrassCurve.valuation_Δ_aux R (C • W₁) := by
      rw [one_smul]; change (WeierstrassCurve.valuation_Δ_aux R W₁).1 ≤
        (WeierstrassCurve.valuation_Δ_aux R (C • W₁)).1
      rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral,
        WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral]
      exact hlt.le
    have hge := hm haux
    dsimp only at hge
    rw [one_smul] at hge
    have hge' : (WeierstrassCurve.valuation_Δ_aux R (C • W₁)).1 ≤
        (WeierstrassCurve.valuation_Δ_aux R W₁).1 := hge
    rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral,
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral] at hge'
    exact hlt.not_ge hge'
  have hΔ_le2 : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) W₁.Δ ≤
      IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) (C • W₁).Δ := by
    by_contra hlt; push Not at hlt
    have hIntInv : IsIntegral R (C⁻¹ • (C • W₁)) := by rw [inv_smul_smul]; exact inferInstance
    have hm := h2.val_Δ_maximal.2 hIntInv
    have haux : WeierstrassCurve.valuation_Δ_aux R ((1 : WeierstrassCurve.VariableChange K) • (C • W₁)) ≤
        WeierstrassCurve.valuation_Δ_aux R (C⁻¹ • (C • W₁)) := by
      rw [one_smul, inv_smul_smul]
      change (WeierstrassCurve.valuation_Δ_aux R (C • W₁)).1 ≤
        (WeierstrassCurve.valuation_Δ_aux R W₁).1
      rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral,
        WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral]
      exact hlt.le
    have hge := hm haux
    dsimp only at hge
    rw [one_smul, inv_smul_smul] at hge
    have hge' : (WeierstrassCurve.valuation_Δ_aux R W₁).1 ≤
        (WeierstrassCurve.valuation_Δ_aux R (C • W₁)).1 := hge
    rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral,
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral] at hge'
    exact hlt.not_ge hge'
  have hΔ_eq : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) (C • W₁).Δ =
      IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) W₁.Δ := le_antisymm hΔ_le1 hΔ_le2
  have hΔne : W₁.Δ ≠ 0 := (W₁.isElliptic_iff.mp hEll).ne_zero
  have huinv_dvr : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) (C.u⁻¹ : Kˣ) = 1 := by
    have h1' := hΔ_eq
    rw [WeierstrassCurve.variableChange_Δ, map_mul, map_pow] at h1'
    have hΔv0 : IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) W₁.Δ ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr hΔne
    have hpow : (IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) (C.u⁻¹ : Kˣ)) ^ 12 = 1 :=
      mul_right_cancel₀ hΔv0 (by simpa using h1')
    rcases lt_trichotomy (IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) (C.u⁻¹ : Kˣ)) 1 with hlt | heq | hgt
    · exact absurd hpow (pow_lt_one₀ zero_le hlt (by norm_num)).ne
    · exact heq
    · exact absurd hpow (one_lt_pow₀ hgt (by norm_num)).ne'
  have hu_dvr : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) = 1 := by
    have : IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) ((C.u : K) * (C.u⁻¹ : Kˣ)) = 1 := by
      rw [Units.mul_inv, map_one]
    rwa [map_mul, huinv_dvr, mul_one] at this
  have hu_vr : ValuationRing.valuation R K C.u = 1 := by
    have hle1 : (C.u : K) ∈ (algebraMap R K).range := by
      refine IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (R := R) (K := K) _
        fun p ↦ ?_
      have hp : p = IsDiscreteValuationRing.maximalIdeal R := by
        ext1; exact dvr_prime_eq_maximalIdeal p.asIdeal p.isPrime p.ne_bot
      rw [hp, hu_dvr]
    have hle2 : ((C.u⁻¹ : Kˣ) : K) ∈ (algebraMap R K).range := by
      refine IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (R := R) (K := K) _
        fun p ↦ ?_
      have hp : p = IsDiscreteValuationRing.maximalIdeal R := by
        ext1; exact dvr_prime_eq_maximalIdeal p.asIdeal p.isPrime p.ne_bot
      rw [hp, huinv_dvr]
    have hv1 : ValuationRing.valuation R K (C.u : K) ≤ 1 :=
      (ValuationRing.mem_integer_iff R K _).mpr hle1
    have hv2 : ValuationRing.valuation R K ((C.u⁻¹ : Kˣ) : K) ≤ 1 :=
      (ValuationRing.mem_integer_iff R K _).mpr hle2
    refine le_antisymm hv1 ?_
    have hmul : ValuationRing.valuation R K (C.u : K) *
        ValuationRing.valuation R K ((C.u⁻¹ : Kˣ) : K) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    by_contra hlt; push Not at hlt
    exact ((mul_le_of_le_one_right zero_le hv2).trans_lt hlt).ne hmul
  obtain ⟨hvr, hvs, hvt⟩ := variableChange_integral_of_unit_u W₁ C hu_vr
  obtain ⟨uR, huR⟩ := (ValuationRing.mem_integer_iff R K (C.u : K)).mp hu_vr.le
  obtain ⟨uRinv, huRinv⟩ := (ValuationRing.mem_integer_iff R K ((C.u⁻¹ : Kˣ) : K)).mp (by
    have hmul : ValuationRing.valuation R K (C.u : K) *
        ValuationRing.valuation R K ((C.u⁻¹ : Kˣ) : K) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [hu_vr, one_mul] at hmul; exact hmul.le)
  obtain ⟨rR, hrR⟩ := (ValuationRing.mem_integer_iff R K C.r).mp hvr
  obtain ⟨sR, hsR⟩ := (ValuationRing.mem_integer_iff R K C.s).mp hvs
  obtain ⟨tR, htR⟩ := (ValuationRing.mem_integer_iff R K C.t).mp hvt
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  let uUnit : Rˣ := ⟨uR, uRinv, hinj (by rw [map_mul, map_one, huR, huRinv, Units.mul_inv]),
    hinj (by rw [map_mul, map_one, huRinv, huR, Units.inv_mul])⟩
  let CR : WeierstrassCurve.VariableChange R := ⟨uUnit, rR, sR, tR⟩
  have hCR_map : CR.map (algebraMap R K) = C := by
    ext
    · exact huR
    · exact hrR
    · exact hsR
    · exact htR
  have hInt_eq : CR • integralModel R W₁ = integralModel R (C • W₁) := by
    have hK : (CR • integralModel R W₁).map (algebraMap R K) =
        (integralModel R (C • W₁)).map (algebraMap R K) := by
      rw [← WeierstrassCurve.map_variableChange, hCR_map]
      exact (congrArg (C • ·) (baseChange_integralModel_eq R W₁)).trans
        (baseChange_integralModel_eq R (C • W₁)).symm
    ext
    · exact hinj (congrArg WeierstrassCurve.a₁ hK)
    · exact hinj (congrArg WeierstrassCurve.a₂ hK)
    · exact hinj (congrArg WeierstrassCurve.a₃ hK)
    · exact hinj (congrArg WeierstrassCurve.a₄ hK)
    · exact hinj (congrArg WeierstrassCurve.a₆ hK)
  let Ck : WeierstrassCurve.VariableChange (IsLocalRing.ResidueField R) :=
    CR.map (IsLocalRing.residue R)
  have hRed_eq : Ck • W₁.reduction R = (C • W₁).reduction R := by
    simp only [WeierstrassCurve.reduction, Ck, WeierstrassCurve.map_variableChange, hInt_eq]
  have hGood : W₁.HasGoodReduction R ↔ (C • W₁).HasGoodReduction R := by
    rw [WeierstrassCurve.hasGoodReduction_iff, WeierstrassCurve.hasGoodReduction_iff, hΔ_eq]
    simp [h1, h2]
  have hc4_eq : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) (C • W₁).c₄ =
      IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) W₁.c₄ := by
    rw [WeierstrassCurve.variableChange_c₄, map_mul, map_pow, huinv_dvr, one_pow, one_mul]
  have hMult : W₁.HasMultiplicativeReduction R ↔ (C • W₁).HasMultiplicativeReduction R := by
    rw [WeierstrassCurve.hasMultiplicativeReduction_iff,
      WeierstrassCurve.hasMultiplicativeReduction_iff, hΔ_eq, hc4_eq]
    simp [h1, h2]
  have hSplit : W₁.HasSplitMultiplicativeReduction R ↔
      (C • W₁).HasSplitMultiplicativeReduction R := by
    have hmap_poly : ∀ (W₀ : WeierstrassCurve K) [IsMinimal R W₀],
        Polynomial.map (algebraMap R (IsLocalRing.ResidueField R))
          (Polynomial.C (W₀.integralModel R).c₄ * Polynomial.X ^ 2 +
            Polynomial.C ((W₀.integralModel R).a₁ * (W₀.integralModel R).c₄) * Polynomial.X -
            Polynomial.C (54 * (W₀.integralModel R).b₆ -
              3 * (W₀.integralModel R).b₂ * (W₀.integralModel R).b₄ +
              (W₀.integralModel R).a₂ * (W₀.integralModel R).c₄)) =
        Polynomial.C (W₀.reduction R).c₄ * Polynomial.X ^ 2 +
          Polynomial.C ((W₀.reduction R).a₁ * (W₀.reduction R).c₄) * Polynomial.X -
          Polynomial.C (54 * (W₀.reduction R).b₆ -
            3 * (W₀.reduction R).b₂ * (W₀.reduction R).b₄ +
            (W₀.reduction R).a₂ * (W₀.reduction R).c₄) := by
      intro W₀ _
      have halg : algebraMap R (IsLocalRing.ResidueField R) = IsLocalRing.residue R := rfl
      rw [halg]
      simp [WeierstrassCurve.reduction, map_ofNat]
    constructor
    · intro hS
      have hM2 := hMult.mp hS.toHasMultiplicativeReduction
      refine @WeierstrassCurve.HasSplitMultiplicativeReduction.mk _ _ _ _ _ _ _ _ _ hM2 ?_
      have hs1 := hS.splitMultiplicativeReduction
      rw [hmap_poly W₁] at hs1
      rw [hmap_poly (C • W₁), ← hRed_eq]
      exact (splits_variableChange_iff (W₁.reduction R) Ck).mpr hs1
    · intro hS
      have hM1 := hMult.mpr hS.toHasMultiplicativeReduction
      refine @WeierstrassCurve.HasSplitMultiplicativeReduction.mk _ _ _ _ _ _ _ _ _ hM1 ?_
      have hs2 := hS.splitMultiplicativeReduction
      rw [hmap_poly (C • W₁), ← hRed_eq] at hs2
      rw [hmap_poly W₁]
      exact (splits_variableChange_iff (W₁.reduction R) Ck).mp hs2
  by_cases hg : W₁.HasGoodReduction R
  · have hg' : (C • W₁).HasGoodReduction R := hGood.mp hg
    rw [if_pos hg, if_pos hg']
    have _ : (W₁.reduction R).IsElliptic := (hasGoodReduction_iff_isElliptic_reduction R).mp hg
    have hcard : Nat.card ((C • W₁).reduction R).toAffine.Point =
        Nat.card (W₁.reduction R).toAffine.Point := by
      rw [← hRed_eq]
      exact card_affinePoint_variableChange (W₁.reduction R) Ck
    rw [hcard]
  · have hg' : ¬ (C • W₁).HasGoodReduction R := fun h ↦ hg (hGood.mpr h)
    rw [if_neg hg, if_neg hg']
    by_cases hs : W₁.HasSplitMultiplicativeReduction R
    · rw [if_pos hs, if_pos (hSplit.mp hs)]
    · rw [if_neg hs, if_neg (fun h ↦ hs (hSplit.mpr h))]
      by_cases hm : W₁.HasMultiplicativeReduction R
      · rw [if_pos hm, if_pos (hMult.mp hm)]
      · rw [if_neg hm, if_neg (fun h ↦ hm (hMult.mpr h))]

open scoped Classical in
lemma localEulerFactor_eq_of_ringEquiv {R₁ R₂ : Type*} [CommRing R₁] [IsDomain R₁]
    [IsDiscreteValuationRing R₁] [CommRing R₂] [IsDomain R₂] [IsDiscreteValuationRing R₂]
    {L₁ L₂ : Type*} [Field L₁] [Algebra R₁ L₁] [IsFractionRing R₁ L₁]
    [Field L₂] [Algebra R₂ L₂] [IsFractionRing R₂ L₂]
    (eR : R₁ ≃+* R₂) (eL : L₁ ≃+* L₂)
    (hcomm : ∀ r : R₁, eL (algebraMap R₁ L₁ r) = algebraMap R₂ L₂ (eR r))
    (W : WeierstrassCurve L₁) [hEllW : W.IsElliptic] :
    W.localEulerFactor R₁ = (W.map eL.toRingHom).localEulerFactor R₂ := by
  let heRes : IsLocalRing.ResidueField R₁ ≃+* IsLocalRing.ResidueField R₂ :=
    IsLocalRing.ResidueField.mapEquiv eR
  have hq : Nat.card (IsLocalRing.ResidueField R₁) = Nat.card (IsLocalRing.ResidueField R₂) :=
    Nat.card_congr heRes.toEquiv
  suffices hpoly : W.localPolynomial R₁ = (W.map eL.toRingHom).localPolynomial R₂ by
    unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
    rw [hq, hpoly]
  let W₁ := W.minimal R₁
  let W₁' := W₁.map eL.toRingHom
  have hmax : Ideal.map eR.toRingHom (IsDiscreteValuationRing.maximalIdeal R₁).asIdeal =
      (IsDiscreteValuationRing.maximalIdeal R₂).asIdeal := by
    have hne : Ideal.map eR.toRingHom (IsDiscreteValuationRing.maximalIdeal R₁).asIdeal ≠ ⊥ := by
      intro hbot
      obtain ⟨x, hx, hx0⟩ :=
        Submodule.exists_mem_ne_zero_of_ne_bot (IsDiscreteValuationRing.maximalIdeal R₁).ne_bot
      have hx' := Ideal.mem_map_of_mem eR.toRingHom hx
      rw [hbot, Ideal.mem_bot] at hx'
      exact hx0 (eR.injective (by simpa using hx'))
    exact dvr_prime_eq_maximalIdeal _ (Ideal.map_isPrime_of_equiv eR) hne
  have heR_symm_comp : eR.symm.toRingHom.comp eR.toRingHom = RingHom.id R₁ := by ext; simp
  have heL_symm_comp : eL.symm.toRingHom.comp eL.toRingHom = RingHom.id L₁ := by ext; simp
  have hintVal : ∀ r : R₁,
      (IsDiscreteValuationRing.maximalIdeal R₂).intValuation (eR r) =
      (IsDiscreteValuationRing.maximalIdeal R₁).intValuation r := by
    intro r
    by_cases hr : r = 0
    · simp [hr]
    · have hr' : eR r ≠ 0 := fun h ↦ hr (eR.injective (by simpa using h))
      have hle_iff : ∀ n : ℕ,
          (IsDiscreteValuationRing.maximalIdeal R₂).intValuation (eR r) ≤ WithZero.exp (-(n : ℤ)) ↔
          (IsDiscreteValuationRing.maximalIdeal R₁).intValuation r ≤ WithZero.exp (-(n : ℤ)) := by
        intro n
        rw [IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem,
          IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem, ← hmax,
          ← Ideal.map_pow]
        exact ⟨fun h ↦ by
          have := Ideal.mem_map_of_mem eR.symm.toRingHom h
          rw [Ideal.map_map, heR_symm_comp, Ideal.map_id] at this
          simpa using this,
          fun h ↦ Ideal.mem_map_of_mem eR.toRingHom h⟩
      rw [IsDedekindDomain.HeightOneSpectrum.intValuation_if_neg _ hr',
        IsDedekindDomain.HeightOneSpectrum.intValuation_if_neg _ hr] at hle_iff ⊢
      set a := (Associates.mk (IsDiscreteValuationRing.maximalIdeal R₂).asIdeal).count
        (Associates.mk (Ideal.span {eR r} : Ideal R₂)).factors
      set b := (Associates.mk (IsDiscreteValuationRing.maximalIdeal R₁).asIdeal).count
        (Associates.mk (Ideal.span {r} : Ideal R₁)).factors
      have hab : a = b := by
        have h1 : b ≤ a := by
          have h' := (hle_iff b).mpr le_rfl
          rw [WithZero.exp_le_exp] at h'; omega
        have h2 : a ≤ b := by
          have h' := (hle_iff a).mp le_rfl
          rw [WithZero.exp_le_exp] at h'; omega
        omega
      rw [hab]
  have hval : ∀ x : L₁,
      (IsDiscreteValuationRing.maximalIdeal R₂).valuation L₂ (eL.toRingHom x) =
      (IsDiscreteValuationRing.maximalIdeal R₁).valuation L₁ x := by
    intro x
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R₁) x
    change (IsDiscreteValuationRing.maximalIdeal R₂).valuation L₂
        (eL (algebraMap R₁ L₁ a / algebraMap R₁ L₁ b)) = _
    rw [map_div₀, hcomm a, hcomm b, map_div₀, map_div₀,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      hintVal a, hintVal b]
  have hInt_iff : ∀ W₀ : WeierstrassCurve L₁,
      IsIntegral R₁ W₀ ↔ IsIntegral R₂ (W₀.map eL.toRingHom) := by
    intro W₀
    constructor
    · rintro ⟨Wi, hWi⟩
      refine ⟨Wi.map eR.toRingHom, ?_⟩
      rw [hWi, WeierstrassCurve.baseChange, WeierstrassCurve.baseChange,
        WeierstrassCurve.map_map, WeierstrassCurve.map_map]
      congr 1; ext r; exact hcomm r
    · rintro ⟨Wi, hWi⟩
      refine ⟨Wi.map eR.symm.toRingHom, ?_⟩
      have hcomm' : ∀ r : R₂, eL.symm (algebraMap R₂ L₂ r) = algebraMap R₁ L₁ (eR.symm r) := by
        intro r; apply eL.injective; rw [RingEquiv.apply_symm_apply, hcomm, RingEquiv.apply_symm_apply]
      have h1 := congrArg (WeierstrassCurve.map · eL.symm.toRingHom) hWi
      rw [WeierstrassCurve.map_map, heL_symm_comp, WeierstrassCurve.map_id] at h1
      rw [h1, WeierstrassCurve.baseChange, WeierstrassCurve.baseChange,
        WeierstrassCurve.map_map, WeierstrassCurve.map_map]
      congr 1; ext r; exact hcomm' r
  have hMin1' : IsMinimal R₂ W₁' := by
    have hIntW1' : IsIntegral R₂ W₁' := (hInt_iff W₁).mp inferInstance
    refine ⟨⟨by simpa using hIntW1', ?_⟩⟩
    intro C₂ hC₂ hle
    let C₁ : WeierstrassCurve.VariableChange L₁ := C₂.map eL.symm.toRingHom
    have hC₁_map : C₁.map eL.toRingHom = C₂ := by ext <;> simp [C₁]
    have hC₁W : (C₁ • W₁).map eL.toRingHom = C₂ • W₁' := by
      rw [← WeierstrassCurve.map_variableChange, hC₁_map]
    have hInt1 : IsIntegral R₁ (C₁ • W₁) := (hInt_iff (C₁ • W₁)).mpr (hC₁W.symm ▸ hC₂)
    have hInt2 : IsIntegral R₂ (C₂ • W₁') := hC₂
    have hle1 : WeierstrassCurve.valuation_Δ_aux R₁ ((1 : WeierstrassCurve.VariableChange L₁) • W₁) ≤
        WeierstrassCurve.valuation_Δ_aux R₁ (C₁ • W₁) := by
      change (WeierstrassCurve.valuation_Δ_aux R₁ ((1 : WeierstrassCurve.VariableChange L₁) • W₁)).1 ≤
        (WeierstrassCurve.valuation_Δ_aux R₁ (C₁ • W₁)).1
      rw [one_smul, WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral,
        WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral]
      have hle' : (WeierstrassCurve.valuation_Δ_aux R₂ ((1 : WeierstrassCurve.VariableChange L₂) • W₁')).1 ≤
          (WeierstrassCurve.valuation_Δ_aux R₂ (C₂ • W₁')).1 := hle
      rw [one_smul, WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral,
        WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral, ← hC₁W,
        WeierstrassCurve.map_Δ, WeierstrassCurve.map_Δ, hval, hval] at hle'
      exact hle'
    have hge1 := (inferInstance : IsMinimal R₁ W₁).val_Δ_maximal.2 hInt1 hle1
    have hge1' : (WeierstrassCurve.valuation_Δ_aux R₁ (C₁ • W₁)).1 ≤
        (WeierstrassCurve.valuation_Δ_aux R₁ ((1 : WeierstrassCurve.VariableChange L₁) • W₁)).1 := hge1
    rw [one_smul, WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral,
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral] at hge1'
    change (WeierstrassCurve.valuation_Δ_aux R₂ (C₂ • W₁')).1 ≤
      (WeierstrassCurve.valuation_Δ_aux R₂ ((1 : WeierstrassCurve.VariableChange L₂) • W₁')).1
    rw [one_smul, WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral,
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral, ← hC₁W,
      WeierstrassCurve.map_Δ, WeierstrassCurve.map_Δ, hval, hval]
    exact hge1'
  obtain ⟨Cw, hCw⟩ : ∃ Cw : WeierstrassCurve.VariableChange L₁, W₁ = Cw • W :=
    ⟨(W.exists_isMinimal R₁).choose, rfl⟩
  obtain ⟨Cw2, hCw2⟩ : ∃ Cw2 : WeierstrassCurve.VariableChange L₂,
      (W.map eL.toRingHom).minimal R₂ = Cw2 • (W.map eL.toRingHom) :=
    ⟨((W.map eL.toRingHom).exists_isMinimal R₂).choose, rfl⟩
  let Cdiff : WeierstrassCurve.VariableChange L₂ := Cw2 * (Cw.map eL.toRingHom)⁻¹
  have hDiff_eq : Cdiff • W₁' = (W.map eL.toRingHom).minimal R₂ := by
    simp only [Cdiff, W₁', hCw, ← WeierstrassCurve.map_variableChange, mul_smul, inv_smul_smul, hCw2]
  have hEll1 : W₁.IsElliptic := by
    rw [hCw, WeierstrassCurve.isElliptic_iff, WeierstrassCurve.variableChange_Δ]
    exact (Cw.u⁻¹.isUnit.pow 12).mul (W.isElliptic_iff.mp hEllW)
  have hEll1' : W₁'.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ]
    exact (W₁.isElliptic_iff.mp hEll1).map eL.toRingHom
  have hMinDiff : IsMinimal R₂ (Cdiff • W₁') := hDiff_eq.symm ▸ inferInstance
  have hStepA : W.localPolynomial R₁ =
      (letI q : ℤ := Nat.card (IsLocalRing.ResidueField R₂)
       letI a : ℤ := q + 1 - (Nat.card (W₁'.reduction R₂).toAffine.Point)
       if W₁'.HasGoodReduction R₂ then 1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2
       else if W₁'.HasSplitMultiplicativeReduction R₂ then 1 - Polynomial.X
       else if W₁'.HasMultiplicativeReduction R₂ then 1 + Polynomial.X
       else 1) := by
    unfold WeierstrassCurve.localPolynomial
    have hMin1 : IsMinimal R₁ W₁ := inferInstance
    have hG : W₁.HasGoodReduction R₁ ↔ W₁'.HasGoodReduction R₂ := by
      rw [WeierstrassCurve.hasGoodReduction_iff, WeierstrassCurve.hasGoodReduction_iff,
        WeierstrassCurve.map_Δ, hval]
      simp [hMin1, hMin1']
    have hM : W₁.HasMultiplicativeReduction R₁ ↔ W₁'.HasMultiplicativeReduction R₂ := by
      rw [WeierstrassCurve.hasMultiplicativeReduction_iff,
        WeierstrassCurve.hasMultiplicativeReduction_iff,
        WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄, hval, hval]
      simp [hMin1, hMin1']
    have hIntModel : (W₁.integralModel R₁).map eR.toRingHom = W₁'.integralModel R₂ := by
      have hinj2 : Function.Injective (algebraMap R₂ L₂) := IsFractionRing.injective R₂ L₂
      have hK : ((W₁.integralModel R₁).map eR.toRingHom).map (algebraMap R₂ L₂) =
          (W₁'.integralModel R₂).map (algebraMap R₂ L₂) := by
        rw [WeierstrassCurve.map_map]
        have heq : (algebraMap R₂ L₂).comp eR.toRingHom = eL.toRingHom.comp (algebraMap R₁ L₁) := by
          ext r; exact (hcomm r).symm
        rw [heq, ← WeierstrassCurve.map_map]
        change ((W₁.integralModel R₁)⁄L₁).map eL.toRingHom = (W₁'.integralModel R₂)⁄L₂
        rw [baseChange_integralModel_eq, baseChange_integralModel_eq]
      ext
      · exact hinj2 (congrArg WeierstrassCurve.a₁ hK)
      · exact hinj2 (congrArg WeierstrassCurve.a₂ hK)
      · exact hinj2 (congrArg WeierstrassCurve.a₃ hK)
      · exact hinj2 (congrArg WeierstrassCurve.a₄ hK)
      · exact hinj2 (congrArg WeierstrassCurve.a₆ hK)
    have hRed_map : (W₁.reduction R₁).map heRes.toRingHom = W₁'.reduction R₂ := by
      simp only [WeierstrassCurve.reduction, WeierstrassCurve.map_map, ← hIntModel]
      congr 1
    have hS : W₁.HasSplitMultiplicativeReduction R₁ ↔ W₁'.HasSplitMultiplicativeReduction R₂ := by
      have hpm1 : Polynomial.map (algebraMap R₁ (IsLocalRing.ResidueField R₁))
            (Polynomial.C (W₁.integralModel R₁).c₄ * Polynomial.X ^ 2 +
              Polynomial.C ((W₁.integralModel R₁).a₁ * (W₁.integralModel R₁).c₄) * Polynomial.X -
              Polynomial.C (54 * (W₁.integralModel R₁).b₆ -
                3 * (W₁.integralModel R₁).b₂ * (W₁.integralModel R₁).b₄ +
                (W₁.integralModel R₁).a₂ * (W₁.integralModel R₁).c₄)) =
          Polynomial.C (W₁.reduction R₁).c₄ * Polynomial.X ^ 2 +
            Polynomial.C ((W₁.reduction R₁).a₁ * (W₁.reduction R₁).c₄) * Polynomial.X -
            Polynomial.C (54 * (W₁.reduction R₁).b₆ -
              3 * (W₁.reduction R₁).b₂ * (W₁.reduction R₁).b₄ +
              (W₁.reduction R₁).a₂ * (W₁.reduction R₁).c₄) := by
        have halg : algebraMap R₁ (IsLocalRing.ResidueField R₁) = IsLocalRing.residue R₁ := rfl
        rw [halg]
        simp [WeierstrassCurve.reduction, map_ofNat]
      have hpm2 : Polynomial.map (algebraMap R₂ (IsLocalRing.ResidueField R₂))
            (Polynomial.C (W₁'.integralModel R₂).c₄ * Polynomial.X ^ 2 +
              Polynomial.C ((W₁'.integralModel R₂).a₁ * (W₁'.integralModel R₂).c₄) * Polynomial.X -
              Polynomial.C (54 * (W₁'.integralModel R₂).b₆ -
                3 * (W₁'.integralModel R₂).b₂ * (W₁'.integralModel R₂).b₄ +
                (W₁'.integralModel R₂).a₂ * (W₁'.integralModel R₂).c₄)) =
          Polynomial.map heRes.toRingHom
            (Polynomial.C (W₁.reduction R₁).c₄ * Polynomial.X ^ 2 +
              Polynomial.C ((W₁.reduction R₁).a₁ * (W₁.reduction R₁).c₄) * Polynomial.X -
              Polynomial.C (54 * (W₁.reduction R₁).b₆ -
                3 * (W₁.reduction R₁).b₂ * (W₁.reduction R₁).b₄ +
                (W₁.reduction R₁).a₂ * (W₁.reduction R₁).c₄)) := by
        have hstep : Polynomial.map (algebraMap R₂ (IsLocalRing.ResidueField R₂))
              (Polynomial.C (W₁'.integralModel R₂).c₄ * Polynomial.X ^ 2 +
                Polynomial.C ((W₁'.integralModel R₂).a₁ * (W₁'.integralModel R₂).c₄) * Polynomial.X -
                Polynomial.C (54 * (W₁'.integralModel R₂).b₆ -
                  3 * (W₁'.integralModel R₂).b₂ * (W₁'.integralModel R₂).b₄ +
                  (W₁'.integralModel R₂).a₂ * (W₁'.integralModel R₂).c₄)) =
            Polynomial.C (W₁'.reduction R₂).c₄ * Polynomial.X ^ 2 +
              Polynomial.C ((W₁'.reduction R₂).a₁ * (W₁'.reduction R₂).c₄) * Polynomial.X -
              Polynomial.C (54 * (W₁'.reduction R₂).b₆ -
                3 * (W₁'.reduction R₂).b₂ * (W₁'.reduction R₂).b₄ +
                (W₁'.reduction R₂).a₂ * (W₁'.reduction R₂).c₄) := by
          have halg : algebraMap R₂ (IsLocalRing.ResidueField R₂) = IsLocalRing.residue R₂ := rfl
          rw [halg]
          simp [WeierstrassCurve.reduction, map_ofNat]
        rw [hstep, ← hRed_map]
        simp [map_ofNat]
      constructor
      · intro hS1
        have hM2 := hM.mp hS1.toHasMultiplicativeReduction
        refine @WeierstrassCurve.HasSplitMultiplicativeReduction.mk _ _ _ _ _ _ _ _ _ hM2 ?_
        have hs1 := hS1.splitMultiplicativeReduction
        rw [hpm1] at hs1
        rw [hpm2]
        exact hs1.map heRes.toRingHom
      · intro hS2
        have hM1 := hM.mpr hS2.toHasMultiplicativeReduction
        refine @WeierstrassCurve.HasSplitMultiplicativeReduction.mk _ _ _ _ _ _ _ _ _ hM1 ?_
        have hs2 := hS2.splitMultiplicativeReduction
        rw [hpm2] at hs2
        rw [hpm1]
        have hback := hs2.map heRes.symm.toRingHom
        rwa [Polynomial.map_map, show heRes.symm.toRingHom.comp heRes.toRingHom = RingHom.id _ from
          by ext; simp, Polynomial.map_id] at hback
    have hCard : Nat.card (W₁.reduction R₁).toAffine.Point =
        Nat.card (W₁'.reduction R₂).toAffine.Point := by
      rw [← hRed_map]
      refine Nat.card_congr
        { toFun := fun P ↦ match P with
            | .zero => .zero
            | .some x y h => .some (heRes x) (heRes y)
                ((W₁.reduction R₁).toAffine.map_nonsingular heRes.injective x y |>.mpr h)
          invFun := fun P ↦ match P with
            | .zero => .zero
            | .some x y h => .some (heRes.symm x) (heRes.symm y) (by
                have h1 : ((W₁.reduction R₁).map heRes.toRingHom).toAffine.Nonsingular
                    (heRes (heRes.symm x)) (heRes (heRes.symm y)) := by simpa using h
                exact ((W₁.reduction R₁).toAffine.map_nonsingular heRes.injective _ _).mp h1)
          left_inv := fun P ↦ by cases P <;> simp
          right_inv := fun P ↦ by cases P <;> simp }
    rw [hq, hCard]
    by_cases hg : W₁.HasGoodReduction R₁
    · rw [if_pos hg, if_pos (hG.mp hg)]
    · rw [if_neg hg, if_neg (fun h ↦ hg (hG.mpr h))]
      by_cases hs : W₁.HasSplitMultiplicativeReduction R₁
      · rw [if_pos hs, if_pos (hS.mp hs)]
      · rw [if_neg hs, if_neg (fun h ↦ hs (hS.mpr h))]
        by_cases hm : W₁.HasMultiplicativeReduction R₁
        · rw [if_pos hm, if_pos (hM.mp hm)]
        · rw [if_neg hm, if_neg (fun h ↦ hm (hM.mpr h))]
  have hStepB := @localPolynomial_eq_of_isMinimal_variableChange R₂ _ _ _ L₂ _ _ _
    W₁' hMin1' hEll1' Cdiff hMinDiff
  have hStepC : (letI q : ℤ := Nat.card (IsLocalRing.ResidueField R₂)
       letI a : ℤ := q + 1 - (Nat.card ((Cdiff • W₁').reduction R₂).toAffine.Point)
       if (Cdiff • W₁').HasGoodReduction R₂ then
         1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2
       else if (Cdiff • W₁').HasSplitMultiplicativeReduction R₂ then 1 - Polynomial.X
       else if (Cdiff • W₁').HasMultiplicativeReduction R₂ then 1 + Polynomial.X
       else 1) = (W.map eL.toRingHom).localPolynomial R₂ := by
    unfold WeierstrassCurve.localPolynomial
    have haux : ∀ (A B : WeierstrassCurve L₂) [IsMinimal R₂ A] [IsMinimal R₂ B], A = B →
        (letI q : ℤ := Nat.card (IsLocalRing.ResidueField R₂)
         letI a : ℤ := q + 1 - (Nat.card (A.reduction R₂).toAffine.Point)
         if A.HasGoodReduction R₂ then
           1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2
         else if A.HasSplitMultiplicativeReduction R₂ then 1 - Polynomial.X
         else if A.HasMultiplicativeReduction R₂ then 1 + Polynomial.X
         else 1) =
        (letI q : ℤ := Nat.card (IsLocalRing.ResidueField R₂)
         letI a : ℤ := q + 1 - (Nat.card (B.reduction R₂).toAffine.Point)
         if B.HasGoodReduction R₂ then
           1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2
         else if B.HasSplitMultiplicativeReduction R₂ then 1 - Polynomial.X
         else if B.HasMultiplicativeReduction R₂ then 1 + Polynomial.X
         else 1) := by
      rintro A _ _ _ rfl; rfl
    exact @haux (Cdiff • W₁') ((W.map eL.toRingHom).minimal R₂) hMinDiff inferInstance hDiff_eq
  exact hStepA.trans (hStepB.trans hStepC)

/- ### Part 4: Transport of HeightOneSpectrum, adicCompletion, and LFunction along K ≃+* K' -/

lemma LFunction_eq_of_ringEquiv {K : Type*} {K' : Type*} [Field K] [NumberField K]
    [Field K'] [NumberField K'] (e : K ≃+* K') (E : WeierstrassCurve K) [hEllE : E.IsElliptic] :
    E.LFunction = (E.map e.toRingHom).LFunction := by
  let eO : 𝓞 K ≃+* 𝓞 K' := NumberField.RingOfIntegers.mapRingEquiv e
  have heO_symm_comp : eO.symm.toRingHom.comp eO.toRingHom = RingHom.id (𝓞 K) := by ext; simp
  have heO_comp_symm : eO.toRingHom.comp eO.symm.toRingHom = RingHom.id (𝓞 K') := by ext; simp
  have hcommO : ∀ r : 𝓞 K, e (algebraMap (𝓞 K) K r) = algebraMap (𝓞 K') K' (eO r) := fun _ ↦ rfl
  let eP : HeightOneSpectrum (𝓞 K) ≃ HeightOneSpectrum (𝓞 K') :=
    { toFun := fun p ↦
        ⟨Ideal.map eO.toRingHom p.asIdeal, Ideal.map_isPrime_of_equiv eO, fun hbot ↦ by
          apply p.ne_bot
          rw [eq_bot_iff]; intro x hx
          have hx' := Ideal.mem_map_of_mem eO.toRingHom hx
          rw [hbot] at hx'
          exact eO.injective (by simpa using hx')⟩
      invFun := fun q ↦
        ⟨Ideal.map eO.symm.toRingHom q.asIdeal, Ideal.map_isPrime_of_equiv eO.symm, fun hbot ↦ by
          apply q.ne_bot
          rw [eq_bot_iff]; intro x hx
          have hx' := Ideal.mem_map_of_mem eO.symm.toRingHom hx
          rw [hbot] at hx'
          exact eO.symm.injective (by simpa using hx')⟩
      left_inv := fun p ↦ by
        ext1; change Ideal.map eO.symm.toRingHom (Ideal.map eO.toRingHom p.asIdeal) = p.asIdeal
        rw [Ideal.map_map, heO_symm_comp, Ideal.map_id]
      right_inv := fun q ↦ by
        ext1; change Ideal.map eO.toRingHom (Ideal.map eO.symm.toRingHom q.asIdeal) = q.asIdeal
        rw [Ideal.map_map, heO_comp_symm, Ideal.map_id] }
  have hterm : ∀ p : HeightOneSpectrum (𝓞 K),
      (E.baseChange (p.adicCompletion K)).localEulerFactor (p.adicCompletionIntegers K) =
      ((E.map e.toRingHom).baseChange ((eP p).adicCompletion K')).localEulerFactor
        ((eP p).adicCompletionIntegers K') := by
    intro p
    let q := eP p
    have hintVal : ∀ r : 𝓞 K, q.intValuation (eO r) = p.intValuation r := by
      intro r
      by_cases hr : r = 0
      · simp [hr]
      · have hr' : eO r ≠ 0 := fun h ↦ hr (eO.injective (by simpa using h))
        have hle_iff : ∀ n : ℕ,
            q.intValuation (eO r) ≤ WithZero.exp (-(n : ℤ)) ↔
            p.intValuation r ≤ WithZero.exp (-(n : ℤ)) := by
          intro n
          rw [HeightOneSpectrum.intValuation_le_pow_iff_mem,
            HeightOneSpectrum.intValuation_le_pow_iff_mem]
          change eO r ∈ (Ideal.map eO.toRingHom p.asIdeal) ^ n ↔ r ∈ p.asIdeal ^ n
          rw [← Ideal.map_pow]
          exact ⟨fun h ↦ by
            have := Ideal.mem_map_of_mem eO.symm.toRingHom h
            rw [Ideal.map_map, heO_symm_comp, Ideal.map_id] at this
            simpa using this,
            fun h ↦ Ideal.mem_map_of_mem eO.toRingHom h⟩
        rw [HeightOneSpectrum.intValuation_if_neg _ hr',
          HeightOneSpectrum.intValuation_if_neg _ hr] at hle_iff ⊢
        set a := (Associates.mk q.asIdeal).count (Associates.mk (Ideal.span {eO r} : Ideal (𝓞 K'))).factors
        set b := (Associates.mk p.asIdeal).count (Associates.mk (Ideal.span {r} : Ideal (𝓞 K))).factors
        have hab : a = b := by
          have h1 : b ≤ a := by
            have h' := (hle_iff b).mpr le_rfl
            rw [WithZero.exp_le_exp] at h'; omega
          have h2 : a ≤ b := by
            have h' := (hle_iff a).mp le_rfl
            rw [WithZero.exp_le_exp] at h'; omega
          omega
        rw [hab]
    have hval : ∀ x : K, q.valuation K' (e x) = p.valuation K x := by
      intro x
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
      rw [map_div₀, hcommO a, hcommO b, map_div₀, map_div₀,
        HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
        HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
        hintVal a, hintVal b]
    let f1 : WithVal (p.valuation K) →+* WithVal (q.valuation K') :=
      (WithVal.equiv (q.valuation K')).symm.toRingHom.comp
        (e.toRingHom.comp (WithVal.equiv (p.valuation K)).toRingHom)
    let f2 : WithVal (q.valuation K') →+* WithVal (p.valuation K) :=
      (WithVal.equiv (p.valuation K)).symm.toRingHom.comp
        (e.symm.toRingHom.comp (WithVal.equiv (q.valuation K')).toRingHom)
    have hf1_val : ∀ x : WithVal (p.valuation K), Valued.v (f1 x) = Valued.v x := fun x ↦
      hval (WithVal.equiv (p.valuation K) x)
    have hf2_val : ∀ y : WithVal (q.valuation K'), Valued.v (f2 y) = Valued.v y := fun y ↦ by
      have h := hval (e.symm (WithVal.equiv (q.valuation K') y))
      change p.valuation K (e.symm (WithVal.equiv (q.valuation K') y)) =
        q.valuation K' (WithVal.equiv (q.valuation K') y)
      simpa using h.symm
    have hf1_cont : Continuous f1 := by
      refine continuous_of_continuousAt_zero f1.toAddMonoidHom ?_
      intro s hs
      rw [map_zero, Valued.mem_nhds_zero] at hs
      obtain ⟨γ, hγ⟩ := hs
      have hγne : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 :=
        fun h ↦ γ.ne_zero (MonoidWithZeroHom.ValueGroup₀.embedding_inj.mp (by simpa using h))
      obtain ⟨x₀, hx₀⟩ := p.valuation_surjective K (MonoidWithZeroHom.ValueGroup₀.embedding γ.1)
      rw [Filter.mem_map, Valued.mem_nhds_zero]
      have hx₀' : (Valued.v : Valuation (WithVal (p.valuation K)) ℤᵐ⁰).restrict
          ((WithVal.equiv (p.valuation K)).symm x₀) ≠ 0 := by
        rw [ne_eq, Valuation.restrict_eq_zero_iff]
        change p.valuation K x₀ ≠ 0
        rw [hx₀]; exact hγne
      refine ⟨Units.mk0 _ hx₀', fun x hx ↦ hγ ?_⟩
      change (Valued.v : Valuation (WithVal (q.valuation K')) ℤᵐ⁰).restrict (f1 x) < γ.1
      rw [Valuation.restrict_lt_iff_lt_embedding, hf1_val]
      change (Valued.v : Valuation (WithVal (p.valuation K)) ℤᵐ⁰).restrict x <
        (Valued.v : Valuation (WithVal (p.valuation K)) ℤᵐ⁰).restrict
          ((WithVal.equiv (p.valuation K)).symm x₀) at hx
      rw [Valuation.restrict_lt_iff] at hx
      simpa [hx₀] using hx
    have hf2_cont : Continuous f2 := by
      refine continuous_of_continuousAt_zero f2.toAddMonoidHom ?_
      intro s hs
      rw [map_zero, Valued.mem_nhds_zero] at hs
      obtain ⟨γ, hγ⟩ := hs
      have hγne : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 :=
        fun h ↦ γ.ne_zero (MonoidWithZeroHom.ValueGroup₀.embedding_inj.mp (by simpa using h))
      obtain ⟨y₀, hy₀⟩ := q.valuation_surjective K' (MonoidWithZeroHom.ValueGroup₀.embedding γ.1)
      rw [Filter.mem_map, Valued.mem_nhds_zero]
      have hy₀' : (Valued.v : Valuation (WithVal (q.valuation K')) ℤᵐ⁰).restrict
          ((WithVal.equiv (q.valuation K')).symm y₀) ≠ 0 := by
        rw [ne_eq, Valuation.restrict_eq_zero_iff]
        change q.valuation K' y₀ ≠ 0
        rw [hy₀]; exact hγne
      refine ⟨Units.mk0 _ hy₀', fun y hy ↦ hγ ?_⟩
      change (Valued.v : Valuation (WithVal (p.valuation K)) ℤᵐ⁰).restrict (f2 y) < γ.1
      rw [Valuation.restrict_lt_iff_lt_embedding, hf2_val]
      change (Valued.v : Valuation (WithVal (q.valuation K')) ℤᵐ⁰).restrict y <
        (Valued.v : Valuation (WithVal (q.valuation K')) ℤᵐ⁰).restrict
          ((WithVal.equiv (q.valuation K')).symm y₀) at hy
      rw [Valuation.restrict_lt_iff] at hy
      simpa [hy₀] using hy
    let g1 : (p.valuation K).Completion →+* (q.valuation K').Completion :=
      UniformSpace.Completion.mapRingHom f1 hf1_cont
    let g2 : (q.valuation K').Completion →+* (p.valuation K).Completion :=
      UniformSpace.Completion.mapRingHom f2 hf2_cont
    have hg1_cont : Continuous g1 := UniformSpace.Completion.continuous_extension
    have hg2_cont : Continuous g2 := UniformSpace.Completion.continuous_extension
    have hg21 : ∀ z : (p.valuation K).Completion, g2 (g1 z) = z := fun z ↦ by
      refine UniformSpace.Completion.induction_on z
        (isClosed_eq (hg2_cont.comp hg1_cont) continuous_id) fun a ↦ ?_
      simp only [g1, g2, UniformSpace.Completion.mapRingHom_coe, f1, f2, RingHom.comp_apply]
      congr 1
      apply (WithVal.equiv (p.valuation K)).injective
      simp
    have hg12 : ∀ z : (q.valuation K').Completion, g1 (g2 z) = z := fun z ↦ by
      refine UniformSpace.Completion.induction_on z
        (isClosed_eq (hg1_cont.comp hg2_cont) continuous_id) fun a ↦ ?_
      simp only [g1, g2, UniformSpace.Completion.mapRingHom_coe, f1, f2, RingHom.comp_apply]
      congr 1
      apply (WithVal.equiv (q.valuation K')).injective
      simp
    let eComp0 : (p.valuation K).Completion ≃+* (q.valuation K').Completion :=
      { toFun := g1
        invFun := g2
        left_inv := hg21
        right_inv := hg12
        map_mul' := g1.map_mul
        map_add' := g1.map_add }
    let eComp : p.adicCompletion K ≃+* q.adicCompletion K' :=
      (HeightOneSpectrum.adicCompletion.equiv K p).trans
        (eComp0.trans (HeightOneSpectrum.adicCompletion.equiv K' q).symm)
    have heComp_val : ∀ z : p.adicCompletion K, Valued.v (eComp z) = Valued.v z := by
      intro z
      rw [← HeightOneSpectrum.adicCompletion.valued_toCompletion,
        ← HeightOneSpectrum.adicCompletion.valued_toCompletion]
      change Valued.v (g1 z.toCompletion) = Valued.v z.toCompletion
      set w := z.toCompletion
      by_cases hw : w = 0
      · simp [hw]
      · have hgw : g1 w ≠ 0 := fun h ↦ hw (by simpa [h] using (hg21 w).symm)
        have hv1 : Valued.v w ≠ 0 := (Valuation.ne_zero_iff _).mpr hw
        have hv2 : Valued.v (g1 w) ≠ 0 := (Valuation.ne_zero_iff _).mpr hgw
        have hnhds1 : {u : (p.valuation K).Completion | Valued.v u = Valued.v w} ∈ nhds w :=
          Valued.locally_const hv1
        have hnhds2 : {u : (p.valuation K).Completion | Valued.v (g1 u) = Valued.v (g1 w)} ∈ nhds w :=
          hg1_cont.continuousAt.preimage_mem_nhds (Valued.locally_const hv2)
        obtain ⟨_, ⟨a, rfl⟩, ha1, ha2⟩ :=
          (UniformSpace.Completion.denseRange_coe.inter_nhds_nonempty
            (Filter.inter_mem hnhds1 hnhds2))
        have heq1 : Valued.v (a : (p.valuation K).Completion) = Valued.v w := ha1
        have heq2 : Valued.v (g1 (a : (p.valuation K).Completion)) = Valued.v (g1 w) := ha2
        rw [← heq2, ← heq1,
          show g1 (a : (p.valuation K).Completion) = (f1 a : (q.valuation K').Completion) from
            UniformSpace.Completion.mapRingHom_coe hf1_cont a,
          Valued.valuedCompletion_apply, Valued.valuedCompletion_apply]
        exact hf1_val a
    let eInt : p.adicCompletionIntegers K ≃+* q.adicCompletionIntegers K' :=
      { toFun := fun x ↦ ⟨eComp x.1, by
          rw [HeightOneSpectrum.mem_adicCompletionIntegers, heComp_val]
          exact (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).mp x.2⟩
        invFun := fun y ↦ ⟨eComp.symm y.1, by
          rw [HeightOneSpectrum.mem_adicCompletionIntegers, ← heComp_val, RingEquiv.apply_symm_apply]
          exact (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).mp y.2⟩
        left_inv := fun x ↦ Subtype.ext (eComp.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (eComp.apply_symm_apply y.1)
        map_mul' := fun x y ↦ Subtype.ext (map_mul eComp x.1 y.1)
        map_add' := fun x y ↦ Subtype.ext (map_add eComp x.1 y.1) }
    have hcommInt : ∀ r : p.adicCompletionIntegers K,
        eComp (algebraMap (p.adicCompletionIntegers K) (p.adicCompletion K) r) =
        algebraMap (q.adicCompletionIntegers K') (q.adicCompletion K') (eInt r) := fun _ ↦ rfl
    have heComp_base : ∀ x : K, eComp (algebraMap K (p.adicCompletion K) x) =
        algebraMap K' (q.adicCompletion K') (e x) := fun x ↦ by
      apply HeightOneSpectrum.adicCompletion.ext
      change g1 ((WithVal.equiv (p.valuation K)).symm x : (p.valuation K).Completion) =
        ((WithVal.equiv (q.valuation K')).symm (e x) : (q.valuation K').Completion)
      exact UniformSpace.Completion.mapRingHom_coe hf1_cont _
    have hE_eq : (E.baseChange (p.adicCompletion K)).map eComp.toRingHom =
        (E.map e.toRingHom).baseChange (q.adicCompletion K') := by
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange,
        WeierstrassCurve.map_map, WeierstrassCurve.map_map]
      congr 1; exact RingHom.ext heComp_base
    have _ : (E.baseChange (p.adicCompletion K)).IsElliptic := by
      rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
      exact (E.isElliptic_iff.mp hEllE).map _
    rw [← hE_eq]
    exact localEulerFactor_eq_of_ringEquiv eInt eComp hcommInt (E.baseChange (p.adicCompletion K))
  unfold WeierstrassCurve.LFunction ArithmeticFunction.eulerProduct
  have hfun : (fun p : HeightOneSpectrum (𝓞 K) ↦
        (E.baseChange (p.adicCompletion K)).localEulerFactor (p.adicCompletionIntegers K)) =
      fun p : HeightOneSpectrum (𝓞 K) ↦
        ((E.map e.toRingHom).baseChange ((eP p).adicCompletion K')).localEulerFactor
          ((eP p).adicCompletionIntegers K') :=
    funext hterm
  rw [hfun]
  let _ : UniformSpace (ArithmeticFunction ℤ) :=
    let _ : UniformSpace ℤ := ⊥
    .comap ((↑) : ArithmeticFunction ℤ → (ℕ → ℤ)) inferInstance
  exact eP.tprod_eq (fun q : HeightOneSpectrum (𝓞 K') ↦
    ((E.map e.toRingHom).baseChange (q.adicCompletion K')).localEulerFactor
      (q.adicCompletionIntegers K'))

/- ### Part 5: Real-ray identity principle and universe descent -/

lemma frequently_real_ray :
    ∃ᶠ z in 𝓝[≠] (3 : ℂ), ∃ x : ℝ, 2 < x ∧ z = (x : ℂ) := by
  have ht : Filter.Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[≠] (3 : ℝ)) (𝓝[≠] (3 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (Complex.continuous_ofReal.tendsto (3 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using
        (fun h : (x : ℂ) = 3 ↦ hx (by exact_mod_cast h))
  refine ht.frequently ?_
  have hev : ∀ᶠ x in 𝓝[≠] (3 : ℝ), 2 < x :=
    nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (2 : ℝ) < 3))
  exact (hev.mono fun x hx ↦ ⟨x, hx, rfl⟩).frequently

theorem main : H1 → H2 → type_of% @HasseWeil.exists_hasMeromorphicContinuation := by
  intro h1 h2 K _ _ E hE
  have _ : Small.{0} K := small_of_injective (Module.finBasis ℚ K).equivFun.injective
  let K' : Type := Shrink.{0} K
  let eqK : K ≃ K' := equivShrink K
  let _ : Field K' := eqK.symm.field
  let e : K ≃+* K' :=
    { toEquiv := eqK
      map_mul' := fun x y ↦ by
        change eqK (x * y) = eqK (eqK.symm (eqK x) * eqK.symm (eqK y))
        simp
      map_add' := fun x y ↦ by
        change eqK (x + y) = eqK (eqK.symm (eqK x) + eqK.symm (eqK y))
        simp }
  have _ : NumberField K' := by
    have _ : CharZero K' := RingHom.charZero e.symm.toRingHom
    have hfin : Module.Finite ℚ K' := by
      let eQ : K ≃ₗ[ℚ] K' :=
        { toEquiv := eqK
          map_add' := e.map_add
          map_smul' := fun q x ↦ by
            rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def]
            change e (algebraMap ℚ K q * x) = algebraMap ℚ K' q * e x
            rw [map_mul]
            exact congrArg (· * e x) (map_ratCast e q) }
      exact Module.Finite.equiv eQ
    exact { to_charZero := inferInstance, to_finiteDimensional := hfin }
  let E' : WeierstrassCurve K' := E.map e.toRingHom
  have hE' : E'.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ]
    exact (E.isElliptic_iff.mp hE).map e.toRingHom
  have hAna : AnalyticOnNhd ℂ E'.LSeries {s | (3 / 2 : ℝ) < s.re} := @h1 K' _ _ E' hE'
  obtain ⟨c, Λ, hcpos, hΛm, hΛa, hΛx⟩ := @h2 K' _ _ E' hE'
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hcpos.ne'
  set d : ℕ := Module.finrank ℚ K'
  let f : ℂ → ℂ := fun z ↦ (c : ℂ) ^ z * (Complex.Gamma z)⁻¹ ^ d
  have hfd : Differentiable ℂ f := fun z ↦
    (differentiableAt_id.const_cpow (Or.inl hc0)).mul
      ((Complex.differentiable_one_div_Gamma z).pow d)
  have hfa : ∀ z, AnalyticAt ℂ f z := fun z ↦ hfd.analyticAt z
  let L : ℂ → ℂ := fun z ↦ Λ z * f z
  have hLm : Meromorphic L := fun z ↦ (hΛm z).mul (hfa z).meromorphicAt
  have hU : AnalyticOnNhd ℂ L {z | (3 / 2 : ℝ) < z.re} := fun z hz ↦ (hΛa z hz).mul (hfa z)
  have hreal : ∀ x : ℝ, 2 < x → L x = E'.LSeries x := by
    intro x hx
    have hG : Complex.Gamma (x : ℂ) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    have hcx : (c : ℂ) ^ (x : ℂ) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h ↦ hc0 h.1
    simp only [L, f, hΛx x hx, Complex.cpow_neg]
    have hGd : Complex.Gamma (x : ℂ) ^ d ≠ 0 := pow_ne_zero d hG
    rw [inv_pow]
    field_simp [hcx, hGd]
  have hLF : E.LFunction = E'.LFunction := LFunction_eq_of_ringEquiv e E
  have hLS : ∀ s : ℂ, E.LSeries s = E'.LSeries s := fun s ↦ by
    unfold WeierstrassCurve.LSeries
    rw [hLF]
  refine ⟨L, hLm, fun s hs ↦ ?_⟩
  rw [hLS s]
  have hfreq : ∃ᶠ z in 𝓝[≠] (3 : ℂ), L z = E'.LSeries z :=
    frequently_real_ray.mono fun z ⟨x, hx, hz⟩ ↦ hz ▸ hreal x hx
  exact hU.eqOn_of_preconnected_of_frequently_eq hAna
    (convex_halfSpace_re_gt (3 / 2 : ℝ)).isPreconnected
    (show (3 : ℂ) ∈ {z : ℂ | (3 / 2 : ℝ) < z.re} by norm_num) hfreq
    (show s ∈ {z : ℂ | (3 / 2 : ℝ) < z.re} by show (3 / 2 : ℝ) < s.re; linarith)

end OMA.R_HasseWeil_exists_hasMeromorphicContinuation_R2
