import OMAStatements.S_mo_463186

open MeasureTheory

namespace OMA_mo_463186

/-! ## Section 1: Generic Finite-Atomic Probability Measures and Rényi Divergence -/

lemma bernoulli_sub {t : ℝ} (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * t ≤ (1 - t) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1 : 0 ≤ 1 - t := by linarith
    have h2 : (1 - (k : ℝ) * t) * (1 - t) ≤ (1 - t) ^ k * (1 - t) :=
      mul_le_mul_of_nonneg_right ih h1
    have h3 : 0 ≤ (k : ℝ) * t ^ 2 := by positivity
    nlinarith

lemma mul_div_rpow_eq {a t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r) :
    t * (r / t) ^ a = r ^ a * t ^ (1 - a) := by
  rw [Real.div_rpow hr ht.le, Real.rpow_sub ht, Real.rpow_one]
  have hta : t ^ a ≠ 0 := (Real.rpow_pos_of_pos ht a).ne'
  field_simp [hta]

/-- Finite weighted sum of Dirac measures. -/
noncomputable def atomicMeasure {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (pt : ι → α) (w : ι → ℝ) : Measure α :=
  ∑ b : ι, ENNReal.ofReal (w b) • Measure.dirac (pt b)

lemma atomicMeasure_isProbability {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (pt : ι → α) (w : ι → ℝ) (hw_nn : ∀ b, 0 ≤ w b) (hw_sum : ∑ b, w b = 1) :
    IsProbabilityMeasure (atomicMeasure pt w) := by
  constructor
  simp only [atomicMeasure, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => hw_nn b), hw_sum, ENNReal.ofReal_one]

lemma integral_atomicMeasure {α ι : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype ι] (pt : ι → α) (w : ι → ℝ) (hw_nn : ∀ b, 0 ≤ w b) (g : α → ℝ) :
    ∫ x, g x ∂(atomicMeasure pt w) = ∑ b : ι, w b * g (pt b) := by
  classical
  have haux : ∀ s : Finset ι,
      ∫ x, g x ∂(∑ b ∈ s, ENNReal.ofReal (w b) • Measure.dirac (pt b)) =
        ∑ b ∈ s, w b * g (pt b) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hint1 : Integrable g (ENNReal.ofReal (w a) • Measure.dirac (pt a)) := by
        refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
        exact integrable_dirac (by simp)
      have hint2 : Integrable g (∑ b ∈ s, ENNReal.ofReal (w b) • Measure.dirac (pt b)) := by
        clear hint1 ih ha a
        induction s using Finset.induction_on with
        | empty => simp
        | insert c t hc iht =>
          rw [Finset.sum_insert hc]
          exact (Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top).add_measure iht
      rw [integral_add_measure hint1 hint2, ih, integral_smul_measure, integral_dirac,
        ENNReal.toReal_ofReal (hw_nn a), smul_eq_mul]
  exact haux Finset.univ

/-- Explicit density, absolute continuity, and Rényi divergence formula for finite atomic measures
    supported on an injective family `pt : ι → α`. -/
lemma atomic_ac_and_renyiDiv {α ι : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (a : ℝ) (pt : ι → α) (hpt : Function.Injective pt)
    (w q : ι → ℝ) (hw_pos : ∀ b, 0 < w b) (hw_sum : ∑ b, w b = 1)
    (hq_nn : ∀ b, 0 ≤ q b) (hq_sum : ∑ b, q b = 1) :
    atomicMeasure pt q ≪ atomicMeasure pt w ∧
      OMA.S_mo_463186.renyiDiv a (atomicMeasure pt q) (atomicMeasure pt w) =
        (a - 1)⁻¹ * Real.log (∑ b : ι, w b * (q b / w b) ^ a) := by
  let ν := atomicMeasure pt w
  let μ := atomicMeasure pt q
  have hν_prob : IsProbabilityMeasure ν :=
    atomicMeasure_isProbability pt w (fun b => (hw_pos b).le) hw_sum
  have hμ_prob : IsProbabilityMeasure μ :=
    atomicMeasure_isProbability pt q hq_nn hq_sum
  let f : α → ENNReal := fun x => ∑ b : ι, if x = pt b then ENNReal.ofReal (q b / w b) else 0
  have hf_meas : Measurable f := by
    refine Finset.measurable_sum Finset.univ fun b _ => ?_
    exact Measurable.ite (measurableSet_singleton (pt b))
      measurable_const measurable_const
  have hf_at : ∀ b : ι, f (pt b) = ENNReal.ofReal (q b / w b) := fun b => by
    simp only [f]
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hne
      have : pt b ≠ pt b' := fun h => hne (hpt h).symm
      simp [this]
    · intro hnt; exact absurd (Finset.mem_univ b) hnt
  -- Prove `μ = ν.withDensity f`!
  have hμ_eq : μ = ν.withDensity f := by
    classical
    ext s hs
    rw [withDensity_apply _ hs]
    simp only [μ, ν, atomicMeasure, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
      smul_eq_mul]
    have hl : ∫⁻ x in s, f x ∂(∑ b : ι, ENNReal.ofReal (w b) • Measure.dirac (pt b)) =
        ∑ b : ι, ENNReal.ofReal (w b) * (f (pt b) * Measure.dirac (pt b) s) := by
      have haux : ∀ t : Finset ι,
          ∫⁻ x in s, f x ∂(∑ b ∈ t, ENNReal.ofReal (w b) • Measure.dirac (pt b)) =
            ∑ b ∈ t, ENNReal.ofReal (w b) * (f (pt b) * Measure.dirac (pt b) s) := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | insert c t hc ih =>
          rw [Finset.sum_insert hc, Finset.sum_insert hc, Measure.restrict_add,
            lintegral_add_measure, ih, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
          congr 1
          rw [← lintegral_indicator hs, lintegral_dirac' _ (hf_meas.indicator hs),
            Measure.dirac_apply' _ hs, Set.indicator_apply, Set.indicator_apply]
          by_cases hmem : pt c ∈ s <;> simp [hmem]
      exact haux Finset.univ
    rw [hl]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hf_at b, ← mul_assoc, ← ENNReal.ofReal_mul (hw_pos b).le,
      mul_div_cancel₀ (q b) (hw_pos b).ne']
  have hac : μ ≪ ν := hμ_eq ▸ withDensity_absolutelyContinuous ν f
  refine ⟨hac, ?_⟩
  -- Compute `renyiDiv a μ ν` using `Measure.rnDeriv_withDensity`!
  have hrn : μ.rnDeriv ν =ᵐ[ν] f := hμ_eq ▸ Measure.rnDeriv_withDensity ν hf_meas
  have hint_eq : ∫ x, (μ.rnDeriv ν x).toReal ^ a ∂ν = ∫ x, (f x).toReal ^ a ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [hrn] with x hx
    rw [hx]
  unfold OMA.S_mo_463186.renyiDiv
  rw [hint_eq, integral_atomicMeasure pt w (fun b => (hw_pos b).le)]
  congr 2
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hf_at b, ENNReal.toReal_ofReal (div_nonneg (hq_nn b) (hw_pos b).le)]

/-! ## Section 2: Product Measure and Marginals on `(ℝ^d)^n` -/

/-- Two-point probability measure `(1 - p) δ_{x0} + p δ_{x1}` on `Fin d → ℝ`. -/
noncomputable def bernMeasure {d : ℕ} (p : ℝ) : Measure (Fin d → ℝ) :=
  atomicMeasure (fun b : Bool => if b then (fun _ => (1 : ℝ)) else 0)
    (fun b : Bool => if b then p else 1 - p)

lemma bernMeasure_isProbability {d : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernMeasure (d := d) p) := by
  refine atomicMeasure_isProbability _ _ (fun b => by cases b <;> dsimp <;> linarith) ?_
  simp

/-- Embedding `{false, true}^n ↪ (ℝ^d)^n` via `false ↦ 0, true ↦ 1`. -/
def bitPt {n d : ℕ} (b : Fin n → Bool) : Fin n → Fin d → ℝ :=
  fun i => if b i then (fun _ => (1 : ℝ)) else 0

lemma bitPt_injective {n d : ℕ} (hd : 0 < d) : Function.Injective (bitPt (n := n) (d := d)) := by
  intro b1 b2 h
  funext i
  have hi := congrFun (congrFun h i) ⟨0, hd⟩
  cases hb1 : b1 i <;> cases hb2 : b2 i <;> simp [bitPt, hb1, hb2] at hi ⊢

/-- Product weight `∏ᵢ (if bᵢ then p else 1 - p)`. -/
def prodWeight {n : ℕ} (p : ℝ) (b : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if b i then p else 1 - p

lemma prodWeight_pos {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (b : Fin n → Bool) :
    0 < prodWeight p b :=
  Finset.prod_pos fun i _ => by cases b i <;> dsimp <;> linarith

lemma prodWeight_sum {n : ℕ} (p : ℝ) : ∑ b : Fin n → Bool, prodWeight p b = 1 := by
  have h1 : (∏ _i : Fin n, ∑ c : Bool, if c then p else 1 - p) =
      ∑ b : Fin n → Bool, prodWeight p b :=
    Fintype.prod_sum (fun (_ : Fin n) (c : Bool) => if c then p else 1 - p)
  rw [← h1]
  simp

/-- The product measure `Measure.pi (fun _ => bernMeasure p)` equals `atomicMeasure bitPt (prodWeight p)`. -/
lemma pi_bernMeasure_eq {n d : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Measure.pi (fun _ : Fin n => bernMeasure (d := d) p) =
      atomicMeasure (bitPt (n := n) (d := d)) (prodWeight p) := by
  have : ∀ _ : Fin n, IsProbabilityMeasure (bernMeasure (d := d) p) :=
    fun _ => bernMeasure_isProbability hp0.le hp1.le
  refine Measure.pi_eq (μ := fun _ : Fin n => bernMeasure (d := d) p) fun s hs => ?_
  simp only [atomicMeasure, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    smul_eq_mul]
  have hterm : ∀ b : Fin n → Bool,
      ENNReal.ofReal (prodWeight p b) * Measure.dirac (bitPt b) (Set.univ.pi s) =
        ∏ i : Fin n,
          ENNReal.ofReal (if b i then p else 1 - p) *
            Measure.dirac (if b i then (fun _ : Fin d => (1 : ℝ)) else 0) (s i) := by
    intro b
    have hprod_ofReal : ENNReal.ofReal (prodWeight p b) =
        ∏ i : Fin n, ENNReal.ofReal (if b i then p else 1 - p) := by
      simp only [prodWeight]
      rw [ENNReal.ofReal_prod_of_nonneg fun i _ => by cases b i <;> dsimp <;> linarith]
    rw [hprod_ofReal, Finset.prod_mul_distrib]
    congr 1
    by_cases hmem : bitPt b ∈ Set.univ.pi s
    · rw [Measure.dirac_apply_of_mem hmem]
      symm
      refine Finset.prod_eq_one fun i _ => ?_
      exact Measure.dirac_apply_of_mem (hmem i (Set.mem_univ i))
    · rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Set.indicator_of_notMem hmem]
      simp only [Set.mem_univ_pi, not_forall] at hmem
      obtain ⟨i0, hi0⟩ := hmem
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
      simp only [bitPt] at hi0
      rw [Measure.dirac_apply' _ (hs i0), Set.indicator_of_notMem hi0]
  simp_rw [hterm]
  have hps : (∏ i : Fin n, ∑ c : Bool,
      ENNReal.ofReal (if c then p else 1 - p) *
        Measure.dirac (if c then (fun _ : Fin d => (1 : ℝ)) else 0) (s i)) =
      ∑ b : Fin n → Bool, ∏ i : Fin n,
        ENNReal.ofReal (if b i then p else 1 - p) *
          Measure.dirac (if b i then (fun _ : Fin d => (1 : ℝ)) else 0) (s i) :=
    Fintype.prod_sum (fun (i : Fin n) (c : Bool) => ENNReal.ofReal (if c then p else 1 - p) *
      Measure.dirac (if c then (fun _ : Fin d => (1 : ℝ)) else 0) (s i))
  rw [← hps]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [bernMeasure, atomicMeasure]

/-- Marginal of `atomicMeasure bitPt q` along coordinate `i` is `atomicMeasure (false↦0, true↦1) q_marg`. -/
lemma map_atomicMeasure_bitPt {n d : ℕ} (q : (Fin n → Bool) → ℝ) (hq_nn : ∀ b, 0 ≤ q b) (i : Fin n) :
    (atomicMeasure (bitPt (n := n) (d := d)) q).map (fun x => x i) =
      atomicMeasure (fun c : Bool => if c then (fun _ : Fin d => (1 : ℝ)) else 0)
        (fun c : Bool => ∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool => b i = c), q b) := by
  classical
  have hmeas : Measurable (fun x : Fin n → Fin d → ℝ => x i) := measurable_pi_apply i
  ext s hs
  rw [Measure.map_apply hmeas hs]
  simp only [atomicMeasure, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    smul_eq_mul]
  have hsplit : (∑ b : Fin n → Bool,
      ENNReal.ofReal (q b) * Measure.dirac (bitPt b) ((fun x => x i) ⁻¹' s)) =
      ∑ c : Bool, ∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool => b i = c),
        ENNReal.ofReal (q b) * Measure.dirac (bitPt b) ((fun x => x i) ⁻¹' s) := by
    rw [Fintype.sum_bool, ← Finset.sum_union]
    · congr 1; ext b; simp
    · rw [Finset.disjoint_left]; intro b h1 h2; simp at h1 h2; rw [h1] at h2; cases h2
  rw [hsplit]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun b _ => hq_nn b), Finset.sum_mul]
  refine Finset.sum_congr rfl fun b hb => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
  congr 1
  have hmem_iff : bitPt b ∈ (fun x => x i) ⁻¹' s ↔
      (if c = true then (fun _ : Fin d => (1 : ℝ)) else 0) ∈ s := by
    simp [Set.mem_preimage, bitPt, hb]
  rw [Measure.dirac_apply' _ (hmeas hs), Measure.dirac_apply' _ hs,
    Set.indicator_apply, Set.indicator_apply, hmem_iff]
  simp

/-! ## Section 3: Explicit Counterexamples for `0 < a < 1` and `1 < a` -/

lemma counterexample_lt_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {d : ℕ} (hd : 0 < d) (c : ℝ) :
    ¬ (∀ (n : ℕ), 0 < n →
      ∀ (ν : Fin n → Measure (Fin d → ℝ)) (μ : Measure (Fin n → Fin d → ℝ)),
        (∀ i, IsProbabilityMeasure (ν i)) →
        IsProbabilityMeasure μ →
        μ ≪ Measure.pi ν →
        (∀ i, μ.map (fun x => x i) ≪ ν i) →
        ∑ i : Fin n, OMA.S_mo_463186.renyiDiv a (μ.map (fun x => x i)) (ν i) ≤
          c * OMA.S_mo_463186.renyiDiv a μ (Measure.pi ν)) := by
  intro hbound
  set C : ℝ := max c 0
  have hC_nn : 0 ≤ C := le_max_right c 0
  have hc_le : c ≤ C := le_max_left c 0
  set n : ℕ := Nat.ceil (4 * C) + 2
  have hn_pos : 0 < n := by positivity
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have hn_gt : 4 * C < (n : ℝ) := by
    have h1 : 4 * C ≤ (Nat.ceil (4 * C) : ℝ) := Nat.le_ceil _
    have h2 : (n : ℝ) = (Nat.ceil (4 * C) : ℝ) + 2 := by exact_mod_cast rfl
    linarith
  -- Choose explicit small `ε ∈ (0, 1/4]`!
  have hhalf_lt : (1 / 2 : ℝ) ^ a < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha0
  have htwo_gt : (1 : ℝ) < (2 : ℝ) ^ (a / 2) := Real.one_lt_rpow (by norm_num) (by linarith)
  have h1ma_pos : 0 < 1 - a := by linarith
  let ε : ℝ := min (1 / 4) (min ((1 - (1 / 2 : ℝ) ^ a) / (n : ℝ))
    (((2 : ℝ) ^ (a / 2) - 1) ^ (1 / (1 - a))))
  have hε_pos : 0 < ε := by
    refine lt_min (by norm_num) (lt_min ?_ ?_)
    · exact div_pos (by linarith) (by exact_mod_cast hn_pos)
    · exact Real.rpow_pos_of_pos (by linarith) _
  have hε_le_qtr : ε ≤ 1 / 4 := min_le_left _ _
  have hε_le_bern : ε ≤ (1 - (1 / 2 : ℝ) ^ a) / (n : ℝ) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hε_le_rpow : ε ≤ ((2 : ℝ) ^ (a / 2) - 1) ^ (1 / (1 - a)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  let p : ℝ := 1 - ε
  have hp0 : 0 < p := by linarith
  have hp1 : p < 1 := by linarith
  let ν : Fin n → Measure (Fin d → ℝ) := fun _ => bernMeasure (d := d) p
  let b0 : Fin n → Bool := fun _ => false
  let b1 : Fin n → Bool := fun _ => true
  have hb01 : b0 ≠ b1 := fun h => by
    have := congrFun h ⟨0, hn_pos⟩
    simp [b0, b1] at this
  let q : (Fin n → Bool) → ℝ := fun b => if b = b0 then 1 / 2 else if b = b1 then 1 / 2 else 0
  have hq_nn : ∀ b, 0 ≤ q b := fun b => by simp only [q]; split_ifs <;> norm_num
  have hq_sum : ∑ b : Fin n → Bool, q b = 1 := by
    have hsplit : ∑ b : Fin n → Bool, q b = q b0 + q b1 := by
      rw [← Finset.sum_subset (s₁ := {b0, b1}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hb01]
      · intro b _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        simp [q, hnot.1, hnot.2]
    rw [hsplit]
    simp [q, hb01.symm]
    norm_num
  let μ : Measure (Fin n → Fin d → ℝ) := atomicMeasure (bitPt (n := n) (d := d)) q
  have hν_prob : ∀ i, IsProbabilityMeasure (ν i) := fun _ => bernMeasure_isProbability hp0.le hp1.le
  have hμ_prob : IsProbabilityMeasure μ := atomicMeasure_isProbability _ q hq_nn hq_sum
  have hpi_eq : Measure.pi ν = atomicMeasure (bitPt (n := n) (d := d)) (prodWeight p) :=
    pi_bernMeasure_eq hp0 hp1
  -- Apply `atomic_ac_and_renyiDiv` to the joint distribution!
  have hjoint := atomic_ac_and_renyiDiv a (bitPt (n := n) (d := d)) (bitPt_injective hd)
    (prodWeight p) q (prodWeight_pos hp0 hp1) (prodWeight_sum p) hq_nn hq_sum
  have hac_joint : μ ≪ Measure.pi ν := hpi_eq ▸ hjoint.1
  have hR_joint : OMA.S_mo_463186.renyiDiv a μ (Measure.pi ν) =
      (a - 1)⁻¹ * Real.log ((1 / 2 : ℝ) ^ a * ((ε ^ n) ^ (1 - a) + (p ^ n) ^ (1 - a))) := by
    rw [hpi_eq, hjoint.2]
    congr 2
    have hsum2 : ∑ b : Fin n → Bool, prodWeight p b * (q b / prodWeight p b) ^ a =
        prodWeight p b0 * (q b0 / prodWeight p b0) ^ a +
        prodWeight p b1 * (q b1 / prodWeight p b1) ^ a := by
      rw [← Finset.sum_subset (s₁ := {b0, b1}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hb01]
      · intro b _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hqb : q b = 0 := by simp [q, hnot.1, hnot.2]
        rw [hqb, zero_div, Real.zero_rpow ha0.ne', mul_zero]
    rw [hsum2]
    have hwb0 : prodWeight p b0 = ε ^ n := by
      simp [prodWeight, b0, p]
    have hwb1 : prodWeight p b1 = p ^ n := by
      simp [prodWeight, b1]
    have hqb0 : q b0 = 1 / 2 := by simp [q]
    have hqb1 : q b1 = 1 / 2 := by simp [q, hb01.symm]
    rw [hwb0, hwb1, hqb0, hqb1,
      mul_div_rpow_eq (pow_pos hε_pos n) (by norm_num),
      mul_div_rpow_eq (pow_pos hp0 n) (by norm_num), ← mul_add]
  -- Compute every marginal and apply `atomic_ac_and_renyiDiv`!
  have hmarg_inj : Function.Injective (fun c : Bool => if c then (fun _ : Fin d => (1 : ℝ)) else 0) := by
    intro c1 c2 h
    have hi := congrFun h ⟨0, hd⟩
    cases c1 <;> cases c2 <;> simp at hi ⊢
  have hmarg_q : ∀ (i : Fin n) (c : Bool),
      (∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool => b i = c), q b) = 1 / 2 := by
    intro i c
    cases c
    · rw [Finset.sum_eq_single b0]
      · simp [q]
      · intro b hb hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        have hne1 : b ≠ b1 := fun h => by subst h; simp [b1] at hb
        simp [q, hne, hne1]
      · intro hnt; exact absurd (by simp [b0]) hnt
    · rw [Finset.sum_eq_single b1]
      · simp [q, hb01.symm]
      · intro b hb hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        have hne0 : b ≠ b0 := fun h => by subst h; simp [b0] at hb
        simp [q, hne, hne0]
      · intro hnt; exact absurd (by simp [b1]) hnt
  have hmarg_info : ∀ i : Fin n,
      μ.map (fun x => x i) ≪ ν i ∧
      OMA.S_mo_463186.renyiDiv a (μ.map (fun x => x i)) (ν i) =
        (a - 1)⁻¹ * Real.log ((1 / 2 : ℝ) ^ a * (ε ^ (1 - a) + p ^ (1 - a))) := by
    intro i
    have hmap : μ.map (fun x => x i) =
        atomicMeasure (fun c : Bool => if c then (fun _ : Fin d => (1 : ℝ)) else 0)
          (fun _ : Bool => 1 / 2) := by
      rw [map_atomicMeasure_bitPt q hq_nn i]
      congr 1; funext c; exact hmarg_q i c
    have hm := atomic_ac_and_renyiDiv a
      (fun c : Bool => if c then (fun _ : Fin d => (1 : ℝ)) else 0) hmarg_inj
      (fun c : Bool => if c then p else 1 - p) (fun _ : Bool => 1 / 2)
      (fun c => by cases c <;> dsimp <;> linarith) (by simp)
      (fun _ => by norm_num) (by simp)
    rw [hmap]
    refine ⟨hm.1, ?_⟩
    dsimp only [ν, bernMeasure]
    rw [hm.2]
    congr 2
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    have h1mp : 1 - p = ε := by ring
    rw [h1mp, mul_div_rpow_eq hp0 (by norm_num), mul_div_rpow_eq hε_pos (by norm_num)]
    ring
  -- Now compare the two sides using our explicit bounds!
  have hineq := hbound n hn_pos ν μ hν_prob hμ_prob hac_joint (fun i => (hmarg_info i).1)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Lower bound each marginal Rényi divergence!
  have hε_rpow_le : ε ^ (1 - a) ≤ (2 : ℝ) ^ (a / 2) - 1 := by
    calc ε ^ (1 - a)
        ≤ (((2 : ℝ) ^ (a / 2) - 1) ^ (1 / (1 - a))) ^ (1 - a) :=
          Real.rpow_le_rpow hε_pos.le hε_le_rpow h1ma_pos.le
      _ = (2 : ℝ) ^ (a / 2) - 1 := by
          rw [← Real.rpow_mul (by linarith), one_div_mul_cancel h1ma_pos.ne', Real.rpow_one]
  have hp_rpow_le : p ^ (1 - a) ≤ 1 := Real.rpow_le_one hp0.le hp1.le h1ma_pos.le
  have hIm_pos : 0 < (1 / 2 : ℝ) ^ a * (ε ^ (1 - a) + p ^ (1 - a)) :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (add_pos (Real.rpow_pos_of_pos hε_pos _) (Real.rpow_pos_of_pos hp0 _))
  have hIm_le : (1 / 2 : ℝ) ^ a * (ε ^ (1 - a) + p ^ (1 - a)) ≤ (1 / 2 : ℝ) ^ (a / 2) := by
    have h1 : (1 / 2 : ℝ) ^ a * (ε ^ (1 - a) + p ^ (1 - a)) ≤
        (1 / 2 : ℝ) ^ a * ((2 : ℝ) ^ (a / 2)) := by
      refine mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (by norm_num) _)
    have h2 : (1 / 2 : ℝ) ^ a * (2 : ℝ) ^ (a / 2) = (1 / 2 : ℝ) ^ (a / 2) := by
      rw [one_div, Real.inv_rpow (by norm_num), Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num), ← Real.rpow_neg (by norm_num),
        ← Real.rpow_add (by norm_num)]
      congr 1; ring
    linarith
  have hRm_ge : ∀ i : Fin n,
      (1 - a)⁻¹ * (a / 2 * Real.log 2) ≤ OMA.S_mo_463186.renyiDiv a (μ.map (fun x => x i)) (ν i) := by
    intro i
    rw [(hmarg_info i).2]
    have hlog_le : Real.log ((1 / 2 : ℝ) ^ a * (ε ^ (1 - a) + p ^ (1 - a))) ≤
        -(a / 2 * Real.log 2) := by
      calc Real.log ((1 / 2 : ℝ) ^ a * (ε ^ (1 - a) + p ^ (1 - a)))
          ≤ Real.log ((1 / 2 : ℝ) ^ (a / 2)) := Real.log_le_log hIm_pos hIm_le
        _ = (a / 2) * Real.log (1 / 2) := Real.log_rpow (by norm_num) _
        _ = -(a / 2 * Real.log 2) := by rw [one_div, Real.log_inv]; ring
    have hneg_inv : (a - 1)⁻¹ = -(1 - a)⁻¹ := by
      rw [show a - 1 = -(1 - a) by ring, inv_neg]
    rw [hneg_inv]
    have hinv_pos : 0 < (1 - a)⁻¹ := inv_pos.mpr h1ma_pos
    nlinarith
  -- Upper bound AND nonnegativity of the joint Rényi divergence!
  have hpn_ge : (1 / 2 : ℝ) ^ a ≤ p ^ n := by
    have h1 := bernoulli_sub hε_pos.le (by linarith) n
    have h2 : (n : ℝ) * ε ≤ 1 - (1 / 2 : ℝ) ^ a := by
      have := mul_le_mul_of_nonneg_left hε_le_bern (show (0 : ℝ) ≤ n by positivity)
      rwa [mul_div_cancel₀ _ (show (n : ℝ) ≠ 0 by exact_mod_cast hn_pos.ne')] at this
    linarith
  have hIj_pos : 0 < (1 / 2 : ℝ) ^ a * ((ε ^ n) ^ (1 - a) + (p ^ n) ^ (1 - a)) :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (add_pos (Real.rpow_pos_of_pos (pow_pos hε_pos n) _)
        (Real.rpow_pos_of_pos (pow_pos hp0 n) _))
  have hIj_ge : (1 / 2 : ℝ) ^ (2 * a) ≤ (1 / 2 : ℝ) ^ a * ((ε ^ n) ^ (1 - a) + (p ^ n) ^ (1 - a)) := by
    have h1 : (1 / 2 : ℝ) ^ a ≤ (p ^ n) ^ (1 - a) := by
      calc (1 / 2 : ℝ) ^ a
          ≤ (1 / 2 : ℝ) ^ (a * (1 - a)) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by nlinarith)
        _ = ((1 / 2 : ℝ) ^ a) ^ (1 - a) := Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2) a (1 - a)
        _ ≤ (p ^ n) ^ (1 - a) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hpn_ge h1ma_pos.le
    have h2 : (1 / 2 : ℝ) ^ (2 * a) = (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ a := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have h3 : 0 ≤ (ε ^ n) ^ (1 - a) := Real.rpow_nonneg (pow_nonneg hε_pos.le n) _
    rw [h2]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (by norm_num) _)
  have hIj_le_one : (1 / 2 : ℝ) ^ a * ((ε ^ n) ^ (1 - a) + (p ^ n) ^ (1 - a)) ≤ 1 := by
    have hεn_le : ε ^ n ≤ ε := by
      calc ε ^ n ≤ ε ^ 1 := pow_le_pow_of_le_one hε_pos.le (by linarith) hn_pos
        _ = ε := pow_one ε
    have hpn_le : p ^ n ≤ p := by
      calc p ^ n ≤ p ^ 1 := pow_le_pow_of_le_one hp0.le hp1.le hn_pos
        _ = p := pow_one p
    have hle1 : (ε ^ n) ^ (1 - a) ≤ ε ^ (1 - a) :=
      Real.rpow_le_rpow (pow_nonneg hε_pos.le n) hεn_le h1ma_pos.le
    have hle2 : (p ^ n) ^ (1 - a) ≤ p ^ (1 - a) :=
      Real.rpow_le_rpow (pow_nonneg hp0.le n) hpn_le h1ma_pos.le
    have hle3 : (1 / 2 : ℝ) ^ a * ((ε ^ n) ^ (1 - a) + (p ^ n) ^ (1 - a)) ≤
        (1 / 2 : ℝ) ^ a * (ε ^ (1 - a) + p ^ (1 - a)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (by norm_num) _)
    have hle4 : (1 / 2 : ℝ) ^ (a / 2) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by linarith)
    linarith
  have hRj_nn : 0 ≤ OMA.S_mo_463186.renyiDiv a μ (Measure.pi ν) := by
    rw [hR_joint]
    have hlog_le0 : Real.log ((1 / 2 : ℝ) ^ a * ((ε ^ n) ^ (1 - a) + (p ^ n) ^ (1 - a))) ≤ 0 :=
      Real.log_nonpos hIj_pos.le hIj_le_one
    have hinv_neg : (a - 1)⁻¹ ≤ 0 := inv_nonpos.mpr (by linarith)
    exact mul_nonneg_of_nonpos_of_nonpos hinv_neg hlog_le0
  have hRj_le : OMA.S_mo_463186.renyiDiv a μ (Measure.pi ν) ≤ (1 - a)⁻¹ * (2 * a * Real.log 2) := by
    rw [hR_joint]
    have hlog_ge : -(2 * a * Real.log 2) ≤
        Real.log ((1 / 2 : ℝ) ^ a * ((ε ^ n) ^ (1 - a) + (p ^ n) ^ (1 - a))) := by
      calc -(2 * a * Real.log 2)
          = (2 * a) * Real.log (1 / 2) := by rw [one_div, Real.log_inv]; ring
        _ = Real.log ((1 / 2 : ℝ) ^ (2 * a)) := (Real.log_rpow (by norm_num) _).symm
        _ ≤ Real.log ((1 / 2 : ℝ) ^ a * ((ε ^ n) ^ (1 - a) + (p ^ n) ^ (1 - a))) :=
            Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hIj_ge
    have hneg_inv : (a - 1)⁻¹ = -(1 - a)⁻¹ := by
      rw [show a - 1 = -(1 - a) by ring, inv_neg]
    rw [hneg_inv]
    have hinv_pos : 0 < (1 - a)⁻¹ := inv_pos.mpr h1ma_pos
    nlinarith
  have hLHS : (n : ℝ) * ((1 - a)⁻¹ * (a / 2 * Real.log 2)) ≤
      ∑ i : Fin n, OMA.S_mo_463186.renyiDiv a (μ.map (fun x => x i)) (ν i) := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hRm_ge i
    simpa [Finset.sum_const, nsmul_eq_mul] using h1
  have hRHS : c * OMA.S_mo_463186.renyiDiv a μ (Measure.pi ν) ≤
      C * ((1 - a)⁻¹ * (2 * a * Real.log 2)) :=
    (mul_le_mul_of_nonneg_right hc_le hRj_nn).trans (mul_le_mul_of_nonneg_left hRj_le hC_nn)
  have hunit_pos : 0 < (1 - a)⁻¹ * (a / 2 * Real.log 2) :=
    mul_pos (inv_pos.mpr h1ma_pos) (mul_pos (by linarith) hlog2_pos)
  have h2eq : (1 - a)⁻¹ * (2 * a * Real.log 2) = 4 * ((1 - a)⁻¹ * (a / 2 * Real.log 2)) := by ring
  rw [h2eq] at hRHS
  nlinarith

lemma counterexample_gt_one {a : ℝ} (ha1 : 1 < a) {d : ℕ} (hd : 0 < d) (c : ℝ) :
    ¬ (∀ (n : ℕ), 0 < n →
      ∀ (ν : Fin n → Measure (Fin d → ℝ)) (μ : Measure (Fin n → Fin d → ℝ)),
        (∀ i, IsProbabilityMeasure (ν i)) →
        IsProbabilityMeasure μ →
        μ ≪ Measure.pi ν →
        (∀ i, μ.map (fun x => x i) ≪ ν i) →
        ∑ i : Fin n, OMA.S_mo_463186.renyiDiv a (μ.map (fun x => x i)) (ν i) ≤
          c * OMA.S_mo_463186.renyiDiv a μ (Measure.pi ν)) := by
  intro hbound
  have ha0 : 0 < a := by linarith
  have ham1 : 0 < a - 1 := by linarith
  set C : ℝ := max c 0
  have hC_nn : 0 ≤ C := le_max_right c 0
  have hc_le : c ≤ C := le_max_left c 0
  set n : ℕ := Nat.ceil C + 2
  have hn_pos : 0 < n := by positivity
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have hn_gt : C + 1 < (n : ℝ) := by
    have h1 : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
    have h2 : (n : ℝ) = (Nat.ceil C : ℝ) + 2 := by exact_mod_cast rfl
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2n_pos : 0 < Real.log (2 * (n : ℝ)) := Real.log_pos (by linarith)
  -- Explicit large `B` and small `p`!
  let B : ℝ := (n : ℝ) * (a / (a - 1)) * Real.log (2 * (n : ℝ)) +
      C * (a / (a - 1)) * Real.log 2 + 1
  have hB_pos : 0 < B := by positivity
  let p : ℝ := min (1 / (2 * (n : ℝ))) (Real.exp (-B))
  have hp0 : 0 < p := lt_min (by positivity) (Real.exp_pos _)
  have hp_le_n : p ≤ 1 / (2 * (n : ℝ)) := min_le_left _ _
  have hp_le_exp : p ≤ Real.exp (-B) := min_le_right _ _
  have hp1 : p < 1 := by
    have h1 : 1 / (2 * (n : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hneg_log_p : B ≤ -Real.log p := by
    have h1 : Real.log p ≤ -B := by
      calc Real.log p ≤ Real.log (Real.exp (-B)) := Real.log_le_log hp0 hp_le_exp
        _ = -B := Real.log_exp (-B)
    linarith
  let ν : Fin n → Measure (Fin d → ℝ) := fun _ => bernMeasure (d := d) p
  let b0 : Fin n → Bool := fun _ => false
  let e_bit : Fin n → (Fin n → Bool) := fun k j => decide (j = k)
  have he_ne_b0 : ∀ k : Fin n, e_bit k ≠ b0 := fun k h => by
    have := congrFun h k; simp [e_bit, b0] at this
  have he_inj : Function.Injective e_bit := fun k1 k2 h => by
    have := congrFun h k1; simp [e_bit] at this; exact this
  let q : (Fin n → Bool) → ℝ := fun b =>
    if b = b0 then 1 / 2
    else if ∃ k : Fin n, b = e_bit k then 1 / (2 * (n : ℝ))
    else 0
  have hq_nn : ∀ b, 0 ≤ q b := fun b => by simp only [q]; split_ifs <;> positivity
  let S_supp : Finset (Fin n → Bool) := insert b0 (Finset.univ.image e_bit)
  have hb0_not_img : b0 ∉ Finset.univ.image e_bit := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro k hk; exact he_ne_b0 k hk
  have hq_zero_out : ∀ b ∉ S_supp, q b = 0 := fun b hb => by
    simp only [S_supp, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
      not_or, not_exists] at hb
    have hne : ¬ ∃ k : Fin n, b = e_bit k := fun ⟨k, hk⟩ => hb.2 k hk.symm
    simp [q, hb.1, hne]
  have hq_sum : ∑ b : Fin n → Bool, q b = 1 := by
    rw [← Finset.sum_subset (Finset.subset_univ S_supp) (fun b _ hb => hq_zero_out b hb)]
    rw [Finset.sum_insert hb0_not_img, Finset.sum_image (fun k1 _ k2 _ h => he_inj h)]
    have h1 : q b0 = 1 / 2 := by simp [q]
    have h2 : ∀ k : Fin n, q (e_bit k) = 1 / (2 * (n : ℝ)) := fun k => by
      simp [q, he_ne_b0 k]
    rw [h1]
    simp_rw [h2]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn_pos.ne'
    field_simp [hn_ne]
    ring
  let μ : Measure (Fin n → Fin d → ℝ) := atomicMeasure (bitPt (n := n) (d := d)) q
  have hν_prob : ∀ i, IsProbabilityMeasure (ν i) := fun _ => bernMeasure_isProbability hp0.le hp1.le
  have hμ_prob : IsProbabilityMeasure μ := atomicMeasure_isProbability _ q hq_nn hq_sum
  have hpi_eq : Measure.pi ν = atomicMeasure (bitPt (n := n) (d := d)) (prodWeight p) :=
    pi_bernMeasure_eq hp0 hp1
  have hjoint := atomic_ac_and_renyiDiv a (bitPt (n := n) (d := d)) (bitPt_injective hd)
    (prodWeight p) q (prodWeight_pos hp0 hp1) (prodWeight_sum p) hq_nn hq_sum
  have hac_joint : μ ≪ Measure.pi ν := hpi_eq ▸ hjoint.1
  -- Compute `prodWeight p (e_bit k)`!
  have hwb0 : prodWeight p b0 = (1 - p) ^ n := by simp [prodWeight, b0]
  have hwek : ∀ k : Fin n, prodWeight p (e_bit k) = p * (1 - p) ^ (n - 1) := fun k => by
    simp only [prodWeight, e_bit]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    simp only [decide_true, ↓reduceIte]
    congr 1
    have hterm : ∀ j ∈ Finset.univ.erase k,
        (if decide (j = k) then p else 1 - p) = 1 - p := fun j hj => by
      have hne : j ≠ k := (Finset.mem_erase.mp hj).1
      simp [hne]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k),
      Finset.card_univ, Fintype.card_fin]
  have hR_joint : OMA.S_mo_463186.renyiDiv a μ (Measure.pi ν) =
      (a - 1)⁻¹ * Real.log ((1 / 2 : ℝ) ^ a * ((1 - p) ^ n) ^ (1 - a) +
        (n : ℝ) * ((1 / (2 * (n : ℝ))) ^ a * (p * (1 - p) ^ (n - 1)) ^ (1 - a))) := by
    rw [hpi_eq, hjoint.2]
    congr 2
    rw [← Finset.sum_subset (Finset.subset_univ S_supp)]
    · rw [Finset.sum_insert hb0_not_img, Finset.sum_image (fun k1 _ k2 _ h => he_inj h)]
      have hqb0 : q b0 = 1 / 2 := by simp [q]
      have hqek : ∀ k : Fin n, q (e_bit k) = 1 / (2 * (n : ℝ)) := fun k => by
        simp [q, he_ne_b0 k]
      rw [hwb0, hqb0, mul_div_rpow_eq (pow_pos (by linarith) n) (by norm_num)]
      congr 1
      have hterm : ∀ k : Fin n, prodWeight p (e_bit k) * (q (e_bit k) / prodWeight p (e_bit k)) ^ a =
          (1 / (2 * (n : ℝ))) ^ a * (p * (1 - p) ^ (n - 1)) ^ (1 - a) := fun k => by
        rw [hwek k, hqek k, mul_div_rpow_eq (mul_pos hp0 (pow_pos (by linarith) _)) (by positivity)]
      simp_rw [hterm]
      simp [Finset.sum_const, nsmul_eq_mul]
    · intro b _ hb
      rw [hq_zero_out b hb, zero_div, Real.zero_rpow ha0.ne', mul_zero]
  -- Compute every marginal!
  have hmarg_inj : Function.Injective (fun c : Bool => if c then (fun _ : Fin d => (1 : ℝ)) else 0) := by
    intro c1 c2 h
    have hi := congrFun h ⟨0, hd⟩
    cases c1 <;> cases c2 <;> simp at hi ⊢
  have hmarg_true : ∀ i : Fin n,
      (∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool => b i = true), q b) = 1 / (2 * (n : ℝ)) := by
    intro i
    rw [Finset.sum_eq_single (e_bit i)]
    · simp [q, he_ne_b0 i]
    · intro b hb hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      have hne0 : b ≠ b0 := fun h => by subst h; simp [b0] at hb
      have hne_e : ¬ ∃ k : Fin n, b = e_bit k := by
        rintro ⟨k, rfl⟩
        have hki : k = i := by
          have := hb; simp [e_bit] at this; exact this.symm
        subst hki; exact hne rfl
      simp [q, hne0, hne_e]
    · intro hnt; exact absurd (by simp [e_bit]) hnt
  have hmarg_false : ∀ i : Fin n,
      (∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool => b i = false), q b) = 1 - 1 / (2 * (n : ℝ)) := by
    intro i
    have hsplit : (∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool => b i = true), q b) +
        (∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool => b i = false), q b) =
        ∑ b : Fin n → Bool, q b := by
      rw [← Finset.sum_union]
      · congr 1; ext b; simp
      · rw [Finset.disjoint_left]; intro b h1 h2; simp at h1 h2; rw [h1] at h2; cases h2
    rw [hmarg_true i, hq_sum] at hsplit
    linarith
  have hmarg_info : ∀ i : Fin n,
      μ.map (fun x => x i) ≪ ν i ∧
      OMA.S_mo_463186.renyiDiv a (μ.map (fun x => x i)) (ν i) =
        (a - 1)⁻¹ * Real.log ((1 - p) * ((1 - 1 / (2 * (n : ℝ))) / (1 - p)) ^ a +
          (1 / (2 * (n : ℝ))) ^ a * p ^ (1 - a)) := by
    intro i
    have hq_m_nn : ∀ c : Bool, 0 ≤ (if c then 1 / (2 * (n : ℝ)) else 1 - 1 / (2 * (n : ℝ))) := fun c => by
      cases c
      · dsimp
        have : 1 / (2 * (n : ℝ)) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        linarith
      · dsimp; positivity
    have hmap : μ.map (fun x => x i) =
        atomicMeasure (fun c : Bool => if c then (fun _ : Fin d => (1 : ℝ)) else 0)
          (fun c : Bool => if c then 1 / (2 * (n : ℝ)) else 1 - 1 / (2 * (n : ℝ))) := by
      rw [map_atomicMeasure_bitPt q hq_nn i]
      congr 1; funext c; cases c
      · exact hmarg_false i
      · exact hmarg_true i
    have hm := atomic_ac_and_renyiDiv a
      (fun c : Bool => if c then (fun _ : Fin d => (1 : ℝ)) else 0) hmarg_inj
      (fun c : Bool => if c then p else 1 - p)
      (fun c : Bool => if c then 1 / (2 * (n : ℝ)) else 1 - 1 / (2 * (n : ℝ)))
      (fun c => by cases c <;> dsimp <;> linarith) (by simp)
      hq_m_nn (by simp)
    rw [hmap]
    refine ⟨hm.1, ?_⟩
    dsimp only [ν, bernMeasure]
    rw [hm.2]
    congr 2
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [mul_div_rpow_eq hp0 (by positivity), add_comm]
  -- Now compare the two sides!
  have hineq := hbound n hn_pos ν μ hν_prob hμ_prob hac_joint (fun i => (hmarg_info i).1)
  -- Lower bound each marginal Rényi divergence:
  have hRm_ge : ∀ i : Fin n,
      (-Real.log p) - (a / (a - 1)) * Real.log (2 * (n : ℝ)) ≤
        OMA.S_mo_463186.renyiDiv a (μ.map (fun x => x i)) (ν i) := by
    intro i
    rw [(hmarg_info i).2]
    have hterm1_nn : 0 ≤ (1 - p) * ((1 - 1 / (2 * (n : ℝ))) / (1 - p)) ^ a := by
      have h1 : 1 / (2 * (n : ℝ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      exact mul_nonneg (by linarith) (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _)
    have hterm2_pos : 0 < (1 / (2 * (n : ℝ))) ^ a * p ^ (1 - a) :=
      mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hp0 _)
    have hlog_ge : (a - 1) * (-Real.log p) - a * Real.log (2 * (n : ℝ)) ≤
        Real.log ((1 - p) * ((1 - 1 / (2 * (n : ℝ))) / (1 - p)) ^ a +
          (1 / (2 * (n : ℝ))) ^ a * p ^ (1 - a)) := by
      calc (a - 1) * (-Real.log p) - a * Real.log (2 * (n : ℝ))
          = a * Real.log (1 / (2 * (n : ℝ))) + (1 - a) * Real.log p := by
              rw [one_div, Real.log_inv]; ring
        _ = Real.log ((1 / (2 * (n : ℝ))) ^ a) + Real.log (p ^ (1 - a)) := by
              rw [Real.log_rpow (by positivity), Real.log_rpow hp0]
        _ = Real.log ((1 / (2 * (n : ℝ))) ^ a * p ^ (1 - a)) :=
              (Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne'
                (Real.rpow_pos_of_pos hp0 _).ne').symm
        _ ≤ Real.log ((1 - p) * ((1 - 1 / (2 * (n : ℝ))) / (1 - p)) ^ a +
              (1 / (2 * (n : ℝ))) ^ a * p ^ (1 - a)) :=
              Real.log_le_log hterm2_pos (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hlog_ge (inv_nonneg.mpr ham1.le)
    have hsimp : (a - 1)⁻¹ * ((a - 1) * (-Real.log p) - a * Real.log (2 * (n : ℝ))) =
        (-Real.log p) - (a / (a - 1)) * Real.log (2 * (n : ℝ)) := by
      field_simp [ham1.ne']
    linarith
  -- Upper bound AND nonnegativity of the joint Rényi divergence!
  have h1mp_n_ge : (1 / 2 : ℝ) ≤ (1 - p) ^ n := by
    have h1 := bernoulli_sub hp0.le hp1.le n
    have h2 : (n : ℝ) * p ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hp_le_n (show (0 : ℝ) ≤ n by positivity)
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn_pos.ne'
      have heq : (n : ℝ) * (1 / (2 * (n : ℝ))) = 1 / 2 := by field_simp [hn_ne]
      linarith
    linarith
  have h1mp_nm1_ge : (1 / 2 : ℝ) ≤ (1 - p) ^ (n - 1) := by
    have h1 : (1 - p) ^ n ≤ (1 - p) ^ (n - 1) :=
      pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.sub_le n 1)
    linarith
  set Ij := (1 / 2 : ℝ) ^ a * ((1 - p) ^ n) ^ (1 - a) +
      (n : ℝ) * ((1 / (2 * (n : ℝ))) ^ a * (p * (1 - p) ^ (n - 1)) ^ (1 - a))
  have hIj_pos : 0 < Ij := by
    refine add_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (pow_pos (by linarith) n) _)) ?_
    exact mul_pos (by positivity) (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_pos_of_pos (mul_pos hp0 (pow_pos (by linarith) _)) _))
  -- Lower bound `Ij ≥ 1` so `renyiDiv a μ ν ≥ 0`!
  have hIj_ge_one : 1 ≤ Ij := by
    have hterm1_nn : 0 ≤ (1 / 2 : ℝ) ^ a * ((1 - p) ^ n) ^ (1 - a) :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (pow_nonneg (by linarith) n) _)
    have h1mp_le1 : (1 - p) ^ (n - 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hrpow_ge1 : 1 ≤ ((1 - p) ^ (n - 1)) ^ (1 - a) := by
      have := Real.rpow_le_rpow_of_nonpos (pow_pos (by linarith) (n - 1)) h1mp_le1 (by linarith : 1 - a ≤ 0)
      simpa using this
    have hterm2_ge : (1 / (2 * (n : ℝ))) ^ a * p ^ (1 - a) ≤
        (n : ℝ) * ((1 / (2 * (n : ℝ))) ^ a * (p * (1 - p) ^ (n - 1)) ^ (1 - a)) := by
      rw [Real.mul_rpow hp0.le (pow_nonneg (by linarith) _)]
      have h1 : (1 / (2 * (n : ℝ))) ^ a * p ^ (1 - a) ≤
          (1 / (2 * (n : ℝ))) ^ a * (p ^ (1 - a) * ((1 - p) ^ (n - 1)) ^ (1 - a)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
        exact le_mul_of_one_le_right (Real.rpow_nonneg hp0.le _) hrpow_ge1
      have h2 : (1 / (2 * (n : ℝ))) ^ a * (p ^ (1 - a) * ((1 - p) ^ (n - 1)) ^ (1 - a)) ≤
          (n : ℝ) * ((1 / (2 * (n : ℝ))) ^ a * (p ^ (1 - a) * ((1 - p) ^ (n - 1)) ^ (1 - a))) :=
        le_mul_of_one_le_left (by positivity) (by linarith)
      linarith
    have hlog_pos : 0 ≤ Real.log ((1 / (2 * (n : ℝ))) ^ a * p ^ (1 - a)) := by
      rw [Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne'
            (Real.rpow_pos_of_pos hp0 _).ne',
          Real.log_rpow (by positivity), Real.log_rpow hp0, one_div, Real.log_inv]
      have hB_ge : (a / (a - 1)) * Real.log (2 * (n : ℝ)) ≤ B := by
        have h1 : (1 : ℝ) * ((a / (a - 1)) * Real.log (2 * (n : ℝ))) ≤
            (n : ℝ) * ((a / (a - 1)) * Real.log (2 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h2 : 0 ≤ C * (a / (a - 1)) * Real.log 2 := by positivity
        simp only [B]; linarith
      have hmul := mul_le_mul_of_nonneg_left (hB_ge.trans hneg_log_p) ham1.le
      have hsimp : (a - 1) * ((a / (a - 1)) * Real.log (2 * (n : ℝ))) = a * Real.log (2 * (n : ℝ)) := by
        field_simp [ham1.ne']
      linarith
    have hge1 : 1 ≤ (1 / (2 * (n : ℝ))) ^ a * p ^ (1 - a) := by
      have := Real.exp_le_exp.mpr hlog_pos
      rwa [Real.exp_zero, Real.exp_log (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_pos_of_pos hp0 _))] at this
    linarith
  have hRj_nn : 0 ≤ OMA.S_mo_463186.renyiDiv a μ (Measure.pi ν) := by
    rw [hR_joint]
    exact mul_nonneg (inv_nonneg.mpr ham1.le) (Real.log_nonneg hIj_ge_one)
  -- Upper bound `Ij ≤ 2 ^ a * p ^ (1 - a)`!
  have hIj_le : Ij ≤ (2 : ℝ) ^ a * p ^ (1 - a) := by
    have h1 : ((1 - p) ^ n) ^ (1 - a) ≤ (2 : ℝ) ^ (a - 1) := by
      calc ((1 - p) ^ n) ^ (1 - a)
          ≤ (1 / 2 : ℝ) ^ (1 - a) := Real.rpow_le_rpow_of_nonpos (by norm_num) h1mp_n_ge (by linarith)
        _ = (2 : ℝ) ^ (a - 1) := by
            rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
            congr 1; ring
    have h2 : ((1 - p) ^ (n - 1)) ^ (1 - a) ≤ (2 : ℝ) ^ (a - 1) := by
      calc ((1 - p) ^ (n - 1)) ^ (1 - a)
          ≤ (1 / 2 : ℝ) ^ (1 - a) := Real.rpow_le_rpow_of_nonpos (by norm_num) h1mp_nm1_ge (by linarith)
        _ = (2 : ℝ) ^ (a - 1) := by
            rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
            congr 1; ring
    have hp_rpow_ge1 : 1 ≤ p ^ (1 - a) := by
      have := Real.rpow_le_rpow_of_nonpos hp0 hp1.le (by linarith : 1 - a ≤ 0)
      simpa using this
    have hhalf_le1 : (1 / 2 : ℝ) ^ a ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) ha0.le
    have ht1 : (1 / 2 : ℝ) ^ a * ((1 - p) ^ n) ^ (1 - a) ≤ (2 : ℝ) ^ (a - 1) * p ^ (1 - a) := by
      have ha_le : (1 / 2 : ℝ) ^ a * ((1 - p) ^ n) ^ (1 - a) ≤ 1 * (2 : ℝ) ^ (a - 1) :=
        mul_le_mul hhalf_le1 h1 (Real.rpow_nonneg (pow_nonneg (by linarith) n) _) (by norm_num)
      have hb_le : (2 : ℝ) ^ (a - 1) ≤ (2 : ℝ) ^ (a - 1) * p ^ (1 - a) :=
        le_mul_of_one_le_right (Real.rpow_nonneg (by norm_num) _) hp_rpow_ge1
      linarith
    have hn_factor : (n : ℝ) * (1 / (2 * (n : ℝ))) ^ a ≤ 1 := by
      have h1 : (1 / (2 * (n : ℝ))) ^ a = ((2 : ℝ) ^ a)⁻¹ * ((n : ℝ) ^ a)⁻¹ := by
        rw [one_div, Real.inv_rpow (by positivity), Real.mul_rpow (by norm_num) (by positivity),
          mul_inv]
      rw [h1, ← mul_assoc, mul_comm (n : ℝ), mul_assoc]
      have hn_rpow : (n : ℝ) * ((n : ℝ) ^ a)⁻¹ ≤ 1 := by
        rw [mul_inv_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _), one_mul]
        calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (n : ℝ) ^ a := Real.rpow_le_rpow_of_exponent_le (by linarith) ha1.le
      have h2_le1 : ((2 : ℝ) ^ a)⁻¹ ≤ 1 := by
        rw [inv_le_one₀ (Real.rpow_pos_of_pos (by norm_num) _)]
        exact Real.one_le_rpow (by norm_num) ha0.le
      calc ((2 : ℝ) ^ a)⁻¹ * ((n : ℝ) * ((n : ℝ) ^ a)⁻¹)
          ≤ 1 * 1 := mul_le_mul h2_le1 hn_rpow (by positivity) (by norm_num)
        _ = 1 := one_mul 1
    have ht2 : (n : ℝ) * ((1 / (2 * (n : ℝ))) ^ a * (p * (1 - p) ^ (n - 1)) ^ (1 - a)) ≤
        (2 : ℝ) ^ (a - 1) * p ^ (1 - a) := by
      rw [Real.mul_rpow hp0.le (pow_nonneg (by linarith) _), ← mul_assoc]
      have h1' : (n : ℝ) * (1 / (2 * (n : ℝ))) ^ a * (p ^ (1 - a) * ((1 - p) ^ (n - 1)) ^ (1 - a)) ≤
          1 * (p ^ (1 - a) * (2 : ℝ) ^ (a - 1)) := by
        refine mul_le_mul hn_factor (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hp0.le _))
          (by positivity) (by norm_num)
      linarith
    have h2pow : (2 : ℝ) ^ (a - 1) * p ^ (1 - a) + (2 : ℝ) ^ (a - 1) * p ^ (1 - a) =
        (2 : ℝ) ^ a * p ^ (1 - a) := by
      have h2a : (2 : ℝ) ^ a = 2 * (2 : ℝ) ^ (a - 1) := by
        conv_lhs => rw [show a = 1 + (a - 1) by ring, Real.rpow_add (by norm_num), Real.rpow_one]
      rw [h2a]; ring
    simp only [Ij]; linarith
  have hRj_le : OMA.S_mo_463186.renyiDiv a μ (Measure.pi ν) ≤
      (a / (a - 1)) * Real.log 2 + (-Real.log p) := by
    rw [hR_joint]
    have hlog_le : Real.log Ij ≤ a * Real.log 2 + (a - 1) * (-Real.log p) := by
      calc Real.log Ij
          ≤ Real.log ((2 : ℝ) ^ a * p ^ (1 - a)) := Real.log_le_log hIj_pos hIj_le
        _ = Real.log ((2 : ℝ) ^ a) + Real.log (p ^ (1 - a)) :=
            Real.log_mul (Real.rpow_pos_of_pos (by norm_num) _).ne'
              (Real.rpow_pos_of_pos hp0 _).ne'
        _ = a * Real.log 2 + (1 - a) * Real.log p := by
            rw [Real.log_rpow (by norm_num), Real.log_rpow hp0]
        _ = a * Real.log 2 + (a - 1) * (-Real.log p) := by ring
    have hmul := mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr ham1.le)
    have hsimp : (a - 1)⁻¹ * (a * Real.log 2 + (a - 1) * (-Real.log p)) =
        (a / (a - 1)) * Real.log 2 + (-Real.log p) := by
      field_simp [ham1.ne']
    linarith
  have hLHS : (n : ℝ) * ((-Real.log p) - (a / (a - 1)) * Real.log (2 * (n : ℝ))) ≤
      ∑ i : Fin n, OMA.S_mo_463186.renyiDiv a (μ.map (fun x => x i)) (ν i) := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hRm_ge i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact h1
  have hRHS : c * OMA.S_mo_463186.renyiDiv a μ (Measure.pi ν) ≤
      C * ((a / (a - 1)) * Real.log 2 + (-Real.log p)) :=
    (mul_le_mul_of_nonneg_right hc_le hRj_nn).trans (mul_le_mul_of_nonneg_left hRj_le hC_nn)
  have hdiff : ((n : ℝ) - C) * (-Real.log p) ≥ B := by
    have h1 : 1 * B ≤ ((n : ℝ) - C) * (-Real.log p) :=
      mul_le_mul (by linarith) hneg_log_p hB_pos.le (by linarith)
    linarith
  have hcontra : B ≤ (n : ℝ) * (a / (a - 1)) * Real.log (2 * (n : ℝ)) +
      C * (a / (a - 1)) * Real.log 2 := by
    nlinarith
  simp only [B] at hcontra
  linarith

end OMA_mo_463186

theorem OMA.solution : type_of% @OMA.S_mo_463186.main := by
  intro a ha0 ha1 d hd ⟨c, hc⟩
  rcases lt_or_gt_of_ne ha1 with hlt | hgt
  · exact OMA_mo_463186.counterexample_lt_one ha0 hlt hd c hc
  · exact OMA_mo_463186.counterexample_gt_one hgt hd c hc
