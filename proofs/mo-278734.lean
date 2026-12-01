import OMAStatements.S_mo_278734
import Mathlib

/-!
Proof of the positive invariance of Omega (MathOverflow 278734).

Idea. Put p = 1 - q - r, so that p' = γ r - u p, q' = u p - δ q, r' = δ q - γ r almost everywhere:
each variable x of the three has x' ≥ - (rate) * (negative part of another variable) wherever
x < 0. A last-time argument (`neg_le_integral`) turns this into
(negative part of x)(t) ≤ ∫_0^t K * Φ, where Φ is the sum of the three negative parts and
K = γ + umax + δ. Hence Φ(t) ≤ 3 K ∫_0^t Φ, and the Gronwall lemma (`gronwall_zero`) gives Φ = 0.
-/

namespace OMA.P_mo_278734

open Set MeasureTheory

/-- Last-time argument: if `x` is absolutely continuous on `[0, T]`, starts nonnegative, and its
derivative is at least `-g` wherever `x` is negative, then `-x t ≤ ∫_0^t g`. -/
lemma neg_le_integral {x f g : ℝ → ℝ} {T : ℝ}
    (hx : AbsolutelyContinuousOnInterval x 0 T) (hx0 : 0 ≤ x 0)
    (hx' : ∀ᵐ t, t ∈ Ioo 0 T → HasDerivAt x (f t) t)
    (hg : ContinuousOn g (Icc 0 T)) (hg0 : ∀ t ∈ Icc 0 T, 0 ≤ g t)
    (hfg : ∀ t ∈ Icc 0 T, x t < 0 → -g t ≤ f t) :
    ∀ t ∈ Icc 0 T, -x t ≤ ∫ s in (0:ℝ)..t, g s := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hgint : ∀ a b, a ∈ Icc 0 T → b ∈ Icc 0 T → IntervalIntegrable g volume a b := by
    intro a b ha hb
    apply ContinuousOn.intervalIntegrable
    exact hg.mono (uIcc_subset_Icc ha hb)
  have hnn : 0 ≤ ∫ s in (0:ℝ)..t, g s :=
    intervalIntegral.integral_nonneg ht.1 (fun s hs => hg0 s ⟨hs.1, hs.2.trans ht.2⟩)
  by_cases hxt : 0 ≤ x t
  · linarith
  push Not at hxt
  have hcont : ContinuousOn x (Icc 0 t) := by
    have := hx.continuousOn
    rw [uIcc_of_le hT] at this
    exact this.mono (Icc_subset_Icc_right ht.2)
  have hSc : IsClosed (Icc 0 t ∩ x ⁻¹' (Ici 0)) :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSn : (Icc 0 t ∩ x ⁻¹' (Ici 0)).Nonempty := ⟨0, ⟨le_rfl, ht.1⟩, hx0⟩
  have hSb : BddAbove (Icc 0 t ∩ x ⁻¹' (Ici 0)) := ⟨t, fun s hs => hs.1.2⟩
  have hs0 : sSup (Icc 0 t ∩ x ⁻¹' (Ici 0)) ∈ Icc 0 t ∩ x ⁻¹' (Ici 0) := hSc.csSup_mem hSn hSb
  obtain ⟨s0, hs0def⟩ : ∃ s0, s0 = sSup (Icc 0 t ∩ x ⁻¹' (Ici 0)) := ⟨_, rfl⟩
  rw [← hs0def] at hs0
  have hxs0 : 0 ≤ x s0 := hs0.2
  have hs0t : s0 < t := by
    rcases lt_or_eq_of_le hs0.1.2 with h | h
    · exact h
    · exfalso
      rw [h] at hxs0
      linarith
  have hneg : ∀ τ ∈ Ioc s0 t, x τ < 0 := by
    intro τ hτ
    by_contra hcon
    push Not at hcon
    have hmem : τ ∈ Icc 0 t ∩ x ⁻¹' (Ici 0) := ⟨⟨hs0.1.1.trans hτ.1.le, hτ.2⟩, hcon⟩
    have := le_csSup hSb hmem
    rw [← hs0def] at this
    linarith [hτ.1]
  have hsub : uIcc s0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le hs0t.le, uIcc_of_le hT]
    exact Icc_subset_Icc hs0.1.1 ht.2
  have hac : AbsolutelyContinuousOnInterval x s0 t := hx.mono hsub
  have hFTC := hac.integral_deriv_eq_sub
  have hdi := hac.intervalIntegrable_deriv
  have hs0T : s0 ∈ Icc 0 T := ⟨hs0.1.1, hs0.1.2.trans ht.2⟩
  have hmono : ∫ s in s0..t, -g s ≤ ∫ s in s0..t, deriv x s := by
    apply intervalIntegral.integral_mono_ae_restrict hs0t.le (hgint s0 t hs0T ht).neg hdi
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    have e1 : ∀ᵐ s : ℝ, s ≠ s0 := by
      rw [ae_iff]; simp
    have e2 : ∀ᵐ s : ℝ, s ≠ t := by
      rw [ae_iff]; simp
    filter_upwards [hx', e1, e2] with s hs h1 h2 hmem
    have hs1 : s0 < s := lt_of_le_of_ne hmem.1 (Ne.symm h1)
    have hs2 : s < t := lt_of_le_of_ne hmem.2 h2
    have hsT : s ∈ Ioo 0 T := ⟨lt_of_le_of_lt hs0.1.1 hs1, lt_of_lt_of_le hs2 ht.2⟩
    rw [(hs hsT).deriv]
    exact hfg s ⟨hsT.1.le, hsT.2.le⟩ (hneg s ⟨hs1, hs2.le⟩)
  have hint : ∫ s in s0..t, g s ≤ ∫ s in (0:ℝ)..t, g s := by
    apply intervalIntegral.integral_mono_interval hs0.1.1 hs0t.le le_rfl _ (hgint 0 t ⟨le_rfl, hT⟩ ht)
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall (fun s hs => hg0 s ⟨hs.1.le, hs.2.trans ht.2⟩)
  rw [intervalIntegral.integral_neg] at hmono
  linarith

/-- An integral form of the Gronwall lemma with zero initial value. -/
lemma gronwall_zero {Φ : ℝ → ℝ} {T C : ℝ} (hΦ : ContinuousOn Φ (Icc 0 T))
    (hΦ0 : ∀ t ∈ Icc 0 T, 0 ≤ Φ t)
    (h : ∀ t ∈ Icc 0 T, Φ t ≤ C * ∫ s in (0:ℝ)..t, Φ s) : ∀ t ∈ Icc 0 T, Φ t ≤ 0 := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hΨc : Continuous (fun s => Φ (max 0 (min s T))) :=
    hΦ.comp_continuous (by fun_prop) (fun s => ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩)
  have hΨeq : ∀ s ∈ Icc 0 T, Φ (max 0 (min s T)) = Φ s := by
    intro s hs
    rw [min_eq_left hs.2, max_eq_right hs.1]
  have hGd : ∀ s, HasDerivAt (fun s => ∫ τ in (0:ℝ)..s, Φ (max 0 (min τ T)))
      (Φ (max 0 (min s T))) s :=
    fun s => (hΨc.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hGeq : ∀ s ∈ Icc 0 T,
      (∫ τ in (0:ℝ)..s, Φ (max 0 (min τ T))) = ∫ τ in (0:ℝ)..s, Φ τ := by
    intro s hs
    apply intervalIntegral.integral_congr
    intro τ hτ
    rw [uIcc_of_le hs.1] at hτ
    exact hΨeq τ ⟨hτ.1, hτ.2.trans hs.2⟩
  have hGnn : ∀ s ∈ Icc 0 T, 0 ≤ ∫ τ in (0:ℝ)..s, Φ τ := by
    intro s hs
    exact intervalIntegral.integral_nonneg hs.1 (fun τ hτ => hΦ0 τ ⟨hτ.1, hτ.2.trans hs.2⟩)
  have hz := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := fun s => ∫ τ in (0:ℝ)..s, Φ (max 0 (min τ T)))
    (f' := fun s => Φ (max 0 (min s T))) (K := C) (a := 0) (b := T)
    (fun s _ => (hGd s).continuousAt.continuousWithinAt) (fun s _ => (hGd s).hasDerivWithinAt)
    (by simp) (fun s hs => by
      have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.le⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs, hGeq s hs', abs_of_nonneg (hGnn s hs'),
        hΨeq s hs', abs_of_nonneg (hΦ0 s hs')]
      exact h s hs')
  have h1 := hz t ht
  have h2 := h t ht
  simp only [hGeq t ht] at h1
  rw [h1] at h2
  simpa using h2

end OMA.P_mo_278734

theorem OMA.solution : type_of% @OMA.S_mo_278734.main := by
  intro δ γ umax T u q r hδ hγ hu hq hr hq' hr' h0 t ht
  obtain ⟨h0q, -, h0r, -, h0s⟩ := h0
  have h0q : 0 ≤ q 0 := h0q
  have h0r : 0 ≤ r 0 := h0r
  have h0s : q 0 + r 0 ≤ 1 := h0s
  have hT : 0 ≤ T := ht.1.trans ht.2
  have humax : 0 ≤ umax := (hu 0).1.trans (hu 0).2
  -- the third variable p = 1 - q - r
  have hpac : AbsolutelyContinuousOnInterval (fun t => 1 - q t - r t) 0 T := by
    have h1 : AbsolutelyContinuousOnInterval (fun _ : ℝ => (1 : ℝ)) 0 T :=
      (contDiffOn_const (c := (1 : ℝ))).absolutelyContinuousOnInterval
    exact (h1.fun_sub hq).fun_sub hr
  have hp' : ∀ᵐ t, t ∈ Set.Ioo 0 T →
      HasDerivAt (fun t => 1 - q t - r t) (γ * r t - u t * (1 - q t - r t)) t := by
    filter_upwards [hq', hr'] with s h1 h2 hs
    have h := ((hasDerivAt_const s (1:ℝ)).sub (h1 hs)).sub (h2 hs)
    have e : 0 - (u s * (1 - q s - r s) - δ * q s) - (δ * q s - γ * r s)
        = γ * r s - u s * (1 - q s - r s) := by ring
    rw [e] at h
    exact h
  have cq : ContinuousOn q (Set.Icc 0 T) := by
    have := hq.continuousOn
    rwa [Set.uIcc_of_le hT] at this
  have cr : ContinuousOn r (Set.Icc 0 T) := by
    have := hr.continuousOn
    rwa [Set.uIcc_of_le hT] at this
  have cΦ : ContinuousOn (fun t => max (-(1 - q t - r t)) 0 + max (-q t) 0 + max (-r t) 0)
      (Set.Icc 0 T) := by
    fun_prop
  have cg : ContinuousOn (fun t => (γ + umax + δ) *
      (max (-(1 - q t - r t)) 0 + max (-q t) 0 + max (-r t) 0)) (Set.Icc 0 T) :=
    continuousOn_const.mul cΦ
  have hΦ0 : ∀ t, 0 ≤ max (-(1 - q t - r t)) 0 + max (-q t) 0 + max (-r t) 0 := by
    intro t
    have := le_max_right (-(1 - q t - r t)) 0
    have := le_max_right (-q t) 0
    have := le_max_right (-r t) 0
    linarith
  have hg0 : ∀ t ∈ Set.Icc 0 T, 0 ≤ (γ + umax + δ) *
      (max (-(1 - q t - r t)) 0 + max (-q t) 0 + max (-r t) 0) :=
    fun t _ => mul_nonneg (by linarith) (hΦ0 t)
  -- the three bounds
  have Bp := OMA.P_mo_278734.neg_le_integral hpac (by linarith) hp' cg hg0 (by
    intro s _ hlt
    have a1 := le_max_right (-(1 - q s - r s)) 0
    have a2 := le_max_right (-q s) 0
    have a3 := le_max_right (-r s) 0
    have a4 := le_max_left (-r s) 0
    nlinarith [mul_nonneg hγ a1, mul_nonneg hγ a2, mul_nonneg hγ a3, mul_nonneg humax a1,
      mul_nonneg humax a2, mul_nonneg humax a3, mul_nonneg hδ a1, mul_nonneg hδ a2,
      mul_nonneg hδ a3, mul_le_mul_of_nonneg_left a4 hγ,
      mul_nonneg (hu s).1 (neg_nonneg.mpr hlt.le)])
  have Bq := OMA.P_mo_278734.neg_le_integral hq h0q hq' cg hg0 (by
    intro s _ hlt
    have a1 := le_max_right (-(1 - q s - r s)) 0
    have a2 := le_max_right (-q s) 0
    have a3 := le_max_right (-r s) 0
    have a4 := le_max_left (-(1 - q s - r s)) 0
    nlinarith [mul_nonneg hγ a1, mul_nonneg hγ a2, mul_nonneg hγ a3, mul_nonneg humax a1,
      mul_nonneg humax a2, mul_nonneg humax a3, mul_nonneg hδ a1, mul_nonneg hδ a2,
      mul_nonneg hδ a3, mul_nonneg hδ (neg_nonneg.mpr hlt.le),
      mul_le_mul_of_nonneg_left a4 (hu s).1,
      mul_le_mul_of_nonneg_right (hu s).2 a1])
  have Br := OMA.P_mo_278734.neg_le_integral hr h0r hr' cg hg0 (by
    intro s _ hlt
    have a1 := le_max_right (-(1 - q s - r s)) 0
    have a2 := le_max_right (-q s) 0
    have a3 := le_max_right (-r s) 0
    have a4 := le_max_left (-q s) 0
    nlinarith [mul_nonneg hγ a1, mul_nonneg hγ a2, mul_nonneg hγ a3, mul_nonneg humax a1,
      mul_nonneg humax a2, mul_nonneg humax a3, mul_nonneg hδ a1, mul_nonneg hδ a2,
      mul_nonneg hδ a3, mul_nonneg hγ (neg_nonneg.mpr hlt.le),
      mul_le_mul_of_nonneg_left a4 hδ])
  have hG := OMA.P_mo_278734.gronwall_zero (C := 3 * (γ + umax + δ)) cΦ (fun t _ => hΦ0 t) (by
    intro s hs
    have b1 := Bp s hs
    have b2 := Bq s hs
    have b3 := Br s hs
    rw [intervalIntegral.integral_const_mul] at b1 b2 b3
    have hI : 0 ≤ (γ + umax + δ) * ∫ τ in (0:ℝ)..s,
        (max (-(1 - q τ - r τ)) 0 + max (-q τ) 0 + max (-r τ) 0) :=
      mul_nonneg (by linarith)
        (intervalIntegral.integral_nonneg hs.1 (fun τ _ => hΦ0 τ))
    have m1 : max (-(1 - q s - r s)) 0 ≤ (γ + umax + δ) * ∫ τ in (0:ℝ)..s,
        (max (-(1 - q τ - r τ)) 0 + max (-q τ) 0 + max (-r τ) 0) := max_le b1 hI
    have m2 : max (-q s) 0 ≤ (γ + umax + δ) * ∫ τ in (0:ℝ)..s,
        (max (-(1 - q τ - r τ)) 0 + max (-q τ) 0 + max (-r τ) 0) := max_le b2 hI
    have m3 : max (-r s) 0 ≤ (γ + umax + δ) * ∫ τ in (0:ℝ)..s,
        (max (-(1 - q τ - r τ)) 0 + max (-q τ) 0 + max (-r τ) 0) := max_le b3 hI
    linarith)
  have hfin := hG t ht
  have a1 := le_max_right (-(1 - q t - r t)) 0
  have a2 := le_max_right (-q t) 0
  have a3 := le_max_right (-r t) 0
  have a4 := le_max_left (-(1 - q t - r t)) 0
  have a5 := le_max_left (-q t) 0
  have a6 := le_max_left (-r t) 0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only <;> linarith
