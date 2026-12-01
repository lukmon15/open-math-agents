import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R3 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3
-- Credit: @Cameron-Lyons

/-!
# Reduction of `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3` via `2`-descent towers, Hasse--Weil continuation, and coarse asymptotics

This reduction decomposes `OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.H3` into three orthogonal
hypotheses without mentioning modular forms or full Mordell--Weil / Shafarevich finiteness:

* `H1` (*Pure `2`-descent finiteness*): `E(ℚ) / 2E(ℚ)` and `Ш(E)[2]` are finite.
  From `H1` alone we prove in pure abelian group theory that for *any* additive commutative groups
  `A` and `B` with `A / 2A` and `B[2]` finite, the `2^n`-quotient counts `#(A / 2^n A)` and
  `2^n`-torsion counts `#B[2^n]` are finite, nonzero, and eventually grow by fixed powers of `2`.
* `H2` (*Hasse--Weil analytic continuation and Dirichlet convergence*): the Dirichlet series of
  `E.LFunction` converges absolutely on `Re(s) > 3/2` and admits an entire analytic continuation
  `L`. From `H2` alone we prove `E.LFunction 1 = 1`, deduce that `L` cannot vanish identically, and
  conclude that `meromorphicOrderAt L 1` is automatically a finite natural number `a : ℕ`
  (independent of the continuation by `order_eq_of_continuations`).
* `H3` (*Coarse asymptotic comparability*): for any continuation `L` of order `a` at `s = 1`, the
  product `D n * s n` is within a constant factor `C` of `2 ^ (a * n)` for large `n`. Combining this
  coarse `Θ(2 ^ (a * n))` bound with the exact exponential growth proved from `H1` forces the exact
  step-by-step recurrence `D (n + 1) * s (n + 1) = 2 ^ a * (D n * s n)`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R3

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Finite (E.Point ⧸ (nsmulAddMonoidHom (2 : ℕ) : E.Point →+ E.Point).range) ∧
    Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s) ∧
    ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L

def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = a →
    let D : ℕ → ℕ := fun n ↦
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
    let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ C M : ℕ, ∀ n : ℕ, M ≤ n →
      D n * s n ≤ C * 2 ^ (a * n) ∧ 2 ^ (a * n) ≤ C * (D n * s n)

/-- Every finite additive commutative group of exponent dividing `2` has cardinality a power of `2`. -/
lemma card_eq_two_pow_of_two_nsmul {V : Type*} [AddCommGroup V] [Finite V]
    (hV : ∀ v : V, (2 : ℕ) • v = 0) : ∃ k : ℕ, Nat.card V = 2 ^ k := by
  have hp : IsPGroup 2 (Multiplicative V) := fun x ↦ ⟨1, by
    change (2 ^ 1 : ℕ) • Multiplicative.toAdd x = 0
    simpa using hV (Multiplicative.toAdd x)⟩
  obtain ⟨k, hk⟩ := hp.exists_card_eq
  exact ⟨k, (Nat.card_congr Multiplicative.toAdd.symm).trans hk⟩

-- uses note #483510
/-- If `B[2]` is finite, the `2^n`-torsion counts `#B[2^n]` are finite, nonzero, and eventually
grow by a fixed power of `2`. -/
lemma torsion_two_pow_growth {B : Type*} [AddCommGroup B]
    (hB : Finite {x : B // (2 : ℕ) • x = 0}) :
    ∃ d N : ℕ, ∀ n : ℕ, N ≤ n →
      Nat.card {x : B // (2 ^ n : ℕ) • x = 0} ≠ 0 ∧
      Nat.card {x : B // (2 ^ (n + 1) : ℕ) • x = 0} =
        2 ^ d * Nat.card {x : B // (2 ^ n : ℕ) • x = 0} := by
  let K : ℕ → AddSubgroup B := fun n ↦ (nsmulAddMonoidHom (2 ^ n) : B →+ B).ker
  let f : ∀ n : ℕ, K (n + 1) →+ B :=
    fun n ↦ (nsmulAddMonoidHom (2 ^ n) : B →+ B).comp (K (n + 1)).subtype
  have hstep : ∀ n : ℕ, K n ≤ K (n + 1) := by
    intro n x hx
    change (2 ^ n : ℕ) • x = 0 at hx
    change (2 ^ (n + 1) : ℕ) • x = 0
    rw [pow_succ', mul_smul, hx, smul_zero]
  have htwo : ∀ (n : ℕ) (x : (f n).range), (2 : ℕ) • (x : B) = 0 := by
    intro n x
    obtain ⟨y, hy⟩ := x.2
    rw [← hy]
    change (2 : ℕ) • ((2 ^ n : ℕ) • (y : B)) = 0
    rw [← mul_smul, ← pow_succ']
    exact y.2
  have hfin : ∀ n : ℕ, Finite (f n).range := fun n ↦
    Finite.of_injective
      (fun x : (f n).range ↦ (⟨x.1, htwo n x⟩ : {b : B // (2 : ℕ) • b = 0}))
      (fun _ _ h ↦ Subtype.ext (congrArg (fun y : {b : B // (2 : ℕ) • b = 0} ↦ (y : B)) h))
  have hdown : ∀ n : ℕ, (f (n + 1)).range ≤ (f n).range := by
    rintro n x ⟨y, rfl⟩
    refine ⟨⟨(2 : ℕ) • (y : B), ?_⟩, ?_⟩
    · change (2 ^ (n + 1) : ℕ) • ((2 : ℕ) • (y : B)) = 0
      rw [← mul_smul, ← pow_succ]
      exact y.2
    · change (2 ^ n : ℕ) • ((2 : ℕ) • (y : B)) = (2 ^ (n + 1) : ℕ) • (y : B)
      rw [← mul_smul, ← pow_succ]
  let sz : ℕ → ℕ := fun n ↦ Nat.card (f n).range
  have hanti : Antitone sz := antitone_nat_of_succ_le fun n ↦
    @Nat.card_le_card_of_injective _ _ (hfin n)
      (Set.inclusion (hdown n)) (Set.inclusion_injective (hdown n))
  have hrec : ∀ n : ℕ, Nat.card (K (n + 1)) = sz n * Nat.card (K n) := by
    intro n
    have hk : (f n).ker = (K n).addSubgroupOf (K (n + 1)) := rfl
    have he := AddSubgroup.addSubgroupOfEquivOfLe (hstep n)
    have hcard : Nat.card (f n).ker = Nat.card (K n) := hk ▸ Nat.card_congr he.toEquiv
    have hh := (f n).ker.card_mul_index
    rw [AddSubgroup.index_ker, hcard, mul_comm] at hh
    exact hh.symm
  have hpos : ∀ n : ℕ, Nat.card (K n) ≠ 0 := by
    intro n
    induction n with
    | zero =>
      let : Subsingleton (K 0) := ⟨fun x y ↦ by
        have hx : (2 ^ 0 : ℕ) • (x : B) = 0 := x.2
        have hy : (2 ^ 0 : ℕ) • (y : B) = 0 := y.2
        apply Subtype.ext
        simpa using hx.trans hy.symm⟩
      simp
    | succ n ih =>
      let : Finite (f n).range := hfin n
      rw [hrec n]
      exact mul_ne_zero Nat.card_pos.ne' ih
  obtain ⟨N, hN⟩ := Nat.sInf_mem (Set.range_nonempty sz)
  let : Finite (f N).range := hfin N
  obtain ⟨d, hd⟩ := card_eq_two_pow_of_two_nsmul (V := (f N).range) fun x ↦
    Subtype.ext (htwo N x)
  change sz N = 2 ^ d at hd
  refine ⟨d, N, fun n hn ↦ ⟨hpos n, ?_⟩⟩
  have heq : sz n = sz N := le_antisymm (hanti hn) (hN ▸ Nat.sInf_le (Set.mem_range_self n))
  change Nat.card (K (n + 1)) = 2 ^ d * Nat.card (K n)
  rw [hrec n, heq, hd]

/-- If `A / 2A` is finite, the `2^n`-quotient counts `#(A / 2^n A)` are finite, nonzero, and
eventually grow by a fixed power of `2`. -/
lemma quotient_two_pow_growth {A : Type*} [AddCommGroup A]
    (hA : Finite (A ⧸ (nsmulAddMonoidHom (2 : ℕ) : A →+ A).range)) :
    ∃ d N : ℕ, ∀ n : ℕ, N ≤ n →
      Nat.card (A ⧸ (nsmulAddMonoidHom (2 ^ n) : A →+ A).range) ≠ 0 ∧
      Nat.card (A ⧸ (nsmulAddMonoidHom (2 ^ (n + 1)) : A →+ A).range) =
        2 ^ d * Nat.card (A ⧸ (nsmulAddMonoidHom (2 ^ n) : A →+ A).range) := by
  let R : ℕ → AddSubgroup A := fun n ↦ (nsmulAddMonoidHom (2 ^ n) : A →+ A).range
  have hR1 : R 1 = (nsmulAddMonoidHom (2 : ℕ) : A →+ A).range := by simp [R]
  have hfin1 : Finite (A ⧸ R 1) := hR1.symm ▸ hA
  have hstep : ∀ n : ℕ, R (n + 1) ≤ R n :=
    fun n ↦ OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.range_nsmul_pow_succ_le 2 n
  let φ : ∀ n : ℕ, A →+ (↥(R n) ⧸ (R (n + 1)).addSubgroupOf (R n)) :=
    fun n ↦ (QuotientAddGroup.mk' ((R (n + 1)).addSubgroupOf (R n))).comp
      (nsmulAddMonoidHom (2 ^ n) : A →+ A).rangeRestrict
  have hsurj : ∀ n : ℕ, Function.Surjective (φ n) := by
    intro n z
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective _ z
    obtain ⟨a, ha⟩ := y.2
    exact ⟨a, congrArg (QuotientAddGroup.mk' _) (Subtype.ext ha)⟩
  have hrel : ∀ n : ℕ, (R (n + 1)).relIndex (R n) = Nat.card (A ⧸ (φ n).ker) := fun n ↦
    (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective (φ n) (hsurj n)).toEquiv).symm
  have hker_iff : ∀ (n : ℕ) (a : A), a ∈ (φ n).ker ↔ (2 ^ n : ℕ) • a ∈ R (n + 1) := by
    intro n a
    rw [AddMonoidHom.mem_ker]
    change QuotientAddGroup.mk' ((R (n + 1)).addSubgroupOf (R n)) ⟨(2 ^ n : ℕ) • a, ⟨a, rfl⟩⟩ = 0 ↔ _
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    rfl
  have hR1_le : ∀ n : ℕ, R 1 ≤ (φ n).ker := by
    rintro n _ ⟨b, rfl⟩
    rw [hker_iff]
    refine ⟨b, ?_⟩
    change (2 ^ (n + 1) : ℕ) • b = (2 ^ n : ℕ) • ((2 ^ 1 : ℕ) • b)
    rw [← mul_smul, ← pow_add]
  have hker_mono : ∀ n : ℕ, (φ n).ker ≤ (φ (n + 1)).ker := by
    intro n a ha
    rw [hker_iff] at ha ⊢
    obtain ⟨b, hb⟩ := ha
    refine ⟨b, ?_⟩
    have hb' : (2 ^ (n + 1) : ℕ) • b = (2 ^ n : ℕ) • a := hb
    calc (2 ^ (n + 2) : ℕ) • b
      _ = (2 : ℕ) • ((2 ^ (n + 1) : ℕ) • b) := by rw [pow_succ', mul_smul]
      _ = (2 : ℕ) • ((2 ^ n : ℕ) • a) := by rw [hb']
      _ = (2 ^ (n + 1) : ℕ) • a := by rw [← mul_smul, ← pow_succ']
  have hqsurj : ∀ {H K : AddSubgroup A} (hHK : H ≤ K),
      ∃ q : (A ⧸ H) →+ (A ⧸ K), Function.Surjective q := by
    intro H K hHK
    refine ⟨QuotientAddGroup.lift H (QuotientAddGroup.mk' K)
      (fun x hx ↦ (QuotientAddGroup.eq_zero_iff x).mpr (hHK hx)), ?_⟩
    intro y
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective K y
    exact ⟨QuotientAddGroup.mk' H a, rfl⟩
  have hfinQ : ∀ n : ℕ, Finite (A ⧸ (φ n).ker) := by
    intro n
    obtain ⟨q, hq⟩ := hqsurj (hR1_le n)
    exact @Finite.of_surjective _ _ hfin1 q hq
  let sz : ℕ → ℕ := fun n ↦ Nat.card (A ⧸ (φ n).ker)
  have hanti : Antitone sz := antitone_nat_of_succ_le fun n ↦ by
    obtain ⟨q, hq⟩ := hqsurj (hker_mono n)
    exact @Nat.card_le_card_of_surjective _ _ (hfinQ n) q hq
  have hrec : ∀ n : ℕ, Nat.card (A ⧸ R (n + 1)) = sz n * Nat.card (A ⧸ R n) := by
    intro n
    have hm := AddSubgroup.relIndex_mul_index (hstep n)
    rw [hrel n] at hm
    exact hm.symm
  have hpos : ∀ n : ℕ, Nat.card (A ⧸ R n) ≠ 0 := by
    intro n
    induction n with
    | zero =>
      let : Subsingleton (A ⧸ R 0) := ⟨fun x y ↦ by
        obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (R 0) x
        obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective (R 0) y
        have ha : QuotientAddGroup.mk' (R 0) a = 0 :=
          (QuotientAddGroup.eq_zero_iff a).mpr ⟨a, by simp⟩
        have hb : QuotientAddGroup.mk' (R 0) b = 0 :=
          (QuotientAddGroup.eq_zero_iff b).mpr ⟨b, by simp⟩
        exact ha.trans hb.symm⟩
      simp
    | succ n ih =>
      let : Finite (A ⧸ (φ n).ker) := hfinQ n
      rw [hrec n]
      exact mul_ne_zero Nat.card_pos.ne' ih
  obtain ⟨N, hN⟩ := Nat.sInf_mem (Set.range_nonempty sz)
  let : Finite (A ⧸ (φ N).ker) := hfinQ N
  have hexp : ∀ q : A ⧸ (φ N).ker, (2 : ℕ) • q = 0 := by
    intro q
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective ((φ N).ker) q
    rw [← map_nsmul]
    refine (QuotientAddGroup.eq_zero_iff _).mpr (hR1_le N ?_)
    exact ⟨a, by simp⟩
  obtain ⟨d, hd⟩ := card_eq_two_pow_of_two_nsmul hexp
  change sz N = 2 ^ d at hd
  refine ⟨d, N, fun n hn ↦ ⟨hpos n, ?_⟩⟩
  have heq : sz n = sz N := le_antisymm (hanti hn) (hN ▸ Nat.sInf_le (Set.mem_range_self n))
  change Nat.card (A ⧸ R (n + 1)) = 2 ^ d * Nat.card (A ⧸ R n)
  rw [hrec n, heq, hd]

/-- Evaluating an `ArithmeticFunction.eulerProduct` at `1` yields `1` whenever each local factor
evaluates to `1` at `1`. -/
lemma eulerProduct_apply_one {ι R : Type*} [CommSemiring R] (f : ι → ArithmeticFunction R)
    (hf : ∀ i, f i 1 = 1) : ArithmeticFunction.eulerProduct f 1 = 1 := by
  let : UniformSpace (ArithmeticFunction R) := ArithmeticFunction.uniformSpace
  let : TopologicalSpace R := ⊥
  let : DiscreteTopology R := ⟨rfl⟩
  have hmul : ∀ g h : ArithmeticFunction R, g 1 = 1 → h 1 = 1 → (g * h) 1 = 1 := by
    intro g h hg hh
    rw [ArithmeticFunction.mul_apply, Nat.divisorsAntidiagonal_one, Finset.sum_singleton, hg, hh,
      mul_one]
  have hprod : ∀ s : Finset ι, (∏ i ∈ s, f i) 1 = 1 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi]
      exact hmul _ _ (hf i) ih
  by_cases hm : Multipliable f
  · have hcont : Continuous (fun g : ArithmeticFunction R ↦ g 1) :=
      (continuous_apply 1).comp continuous_induced_dom
    have ht := (hcont.tendsto _).comp hm.hasProd
    have ht' : Filter.Tendsto (fun _ : Finset ι ↦ (1 : R)) Filter.atTop
        (nhds (ArithmeticFunction.eulerProduct f 1)) := by
      simpa [Function.comp, hprod, ArithmeticFunction.eulerProduct] using ht
    exact tendsto_nhds_unique ht' tendsto_const_nhds
  · unfold ArithmeticFunction.eulerProduct
    rw [tprod_eq_one_of_not_multipliable hm]
    simp

/-- The leading Dirichlet coefficient `E.LFunction 1` of any Weierstrass curve over a number field
is `1`. -/
lemma elliptic_LFunction_one {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    W.LFunction 1 = 1 := by
  unfold WeierstrassCurve.LFunction
  apply eulerProduct_apply_one
  intro p
  simp [WeierstrassCurve.localEulerFactor, WeierstrassCurve.localPowerSeries]

-- uses note #482527
theorem order_eq_of_continuations {K : Type*} [Field K] [NumberField K]
    {E : WeierstrassCurve K} {L L' : ℂ → ℂ}
    (hL : HasseWeil.HasMeromorphicContinuation E L)
    (hL' : HasseWeil.HasMeromorphicContinuation E L') :
    meromorphicOrderAt L 1 = meromorphicOrderAt L' 1 :=
  meromorphicOrderAt_congr (hL.unique hL' 1)

/-- Any entire analytic continuation of a convergent elliptic `L`-series is non-identically-zero
and hence has a finite natural meromorphic order at `s = 1`. -/
lemma exists_nat_order_of_analyticContinuation {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve K) {L : ℂ → ℂ}
    (hsum : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s)
    (hL : HasseWeil.HasAnalyticContinuation E L) :
    ∃ a : ℕ, HasseWeil.HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = a := by
  have htop : analyticOrderAt L 1 ≠ ⊤ := by
    intro htop
    have hev : ∀ᶠ z in nhds (1 : ℂ), L z = 0 := analyticOrderAt_eq_top.mp htop
    have han : AnalyticOnNhd ℂ L Set.univ := fun z _ ↦ hL.1 z
    have hzero : Set.EqOn L 0 Set.univ :=
      han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ 1) hev
    let c : ℕ → ℂ := fun n : ℕ ↦ (E.LFunction n : ℂ)
    have hlev : (fun x : ℝ ↦ LSeries c x) =ᶠ[Filter.atTop] 0 := by
      filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
      have hre : (3 / 2 : ℝ) < (x : ℂ).re := by simp; linarith
      have h1 : L x = E.LSeries x := hL.2 x hre
      have h2 : L x = 0 := hzero (Set.mem_univ _)
      simpa [WeierstrassCurve.LSeries, Function.comp_def, c] using h1.symm.trans h2
    have habs : LSeries.abscissaOfAbsConv c < ⊤ := by
      have hle : LSeries.abscissaOfAbsConv c ≤ (2 : ℂ).re :=
        (hsum 2 (by norm_num)).abscissaOfAbsConv_le
      exact lt_of_le_of_lt hle (EReal.coe_lt_top _)
    rcases LSeries_eventually_eq_zero_iff'.mp hlev with hc0 | hctop
    · have h1 : c 1 = 0 := hc0 1 one_ne_zero
      have h1' : c 1 = 1 := by simp [c, elliptic_LFunction_one]
      exact one_ne_zero (h1'.symm.trans h1)
    · exact habs.ne hctop
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp htop
  refine ⟨a, hL.hasMeromorphicContinuation, ?_⟩
  rw [(hL.1 1).meromorphicOrderAt_eq, ← ha]
  rfl

/-- An exact exponential sequence `f (N₀ + k) = 2^(c * k) * f N₀` (with `f N₀ ≠ 0`) that is
asymptotically `Θ(2^(a * n))` has growth rate `c = a`. -/
lemma exp_eq_of_theta {f : ℕ → ℕ} {c a N₀ C M : ℕ}
    (hf0 : f N₀ ≠ 0)
    (hstep : ∀ k : ℕ, f (N₀ + k) = 2 ^ (c * k) * f N₀)
    (hbound : ∀ n : ℕ, M ≤ n → f n ≤ C * 2 ^ (a * n) ∧ 2 ^ (a * n) ≤ C * f n) :
    c = a := by
  have hfpos : 1 ≤ f N₀ := Nat.pos_of_ne_zero hf0
  apply le_antisymm
  · by_contra! hlt
    let k : ℕ := max M (C * 2 ^ (a * N₀) + 1)
    have hM : M ≤ N₀ + k := le_trans (le_max_left _ _) (Nat.le_add_left _ _)
    have h1 := (hbound (N₀ + k) hM).1
    rw [hstep k] at h1
    have hca : c * k = a * k + (c - a) * k := by
      have hc : c = a + (c - a) := (Nat.add_sub_of_le hlt.le).symm
      calc c * k = (a + (c - a)) * k := by rw [← hc]
        _ = a * k + (c - a) * k := add_mul a (c - a) k
    have hank : a * (N₀ + k) = a * N₀ + a * k := mul_add a N₀ k
    have hineq : 2 ^ (a * k) * (2 ^ ((c - a) * k) * f N₀) ≤
        2 ^ (a * k) * (C * 2 ^ (a * N₀)) := by
      calc 2 ^ (a * k) * (2 ^ ((c - a) * k) * f N₀)
        _ = 2 ^ (a * k + (c - a) * k) * f N₀ := by rw [pow_add, mul_assoc]
        _ = 2 ^ (c * k) * f N₀ := by rw [← hca]
        _ ≤ C * 2 ^ (a * (N₀ + k)) := h1
        _ = C * (2 ^ (a * N₀) * 2 ^ (a * k)) := by rw [hank, pow_add]
        _ = 2 ^ (a * k) * (C * 2 ^ (a * N₀)) := by ring
    have hcancel : 2 ^ ((c - a) * k) * f N₀ ≤ C * 2 ^ (a * N₀) :=
      Nat.le_of_mul_le_mul_left hineq (by positivity)
    have hk_le : k ≤ (c - a) * k := by
      have h1ca : 1 ≤ c - a := Nat.le_sub_of_add_le' hlt
      simpa using Nat.mul_le_mul_right k h1ca
    have hpow : 2 ^ k ≤ 2 ^ ((c - a) * k) := Nat.pow_le_pow_right (by norm_num) hk_le
    have hmul : 2 ^ ((c - a) * k) ≤ 2 ^ ((c - a) * k) * f N₀ := Nat.le_mul_of_pos_right _ hfpos
    have hk_lt : k < 2 ^ k := k.lt_two_pow_self
    have hk_ge : C * 2 ^ (a * N₀) + 1 ≤ k := le_max_right _ _
    omega
  · by_contra! hlt
    let k : ℕ := max M (C * f N₀ + 1)
    have hM : M ≤ N₀ + k := le_trans (le_max_left _ _) (Nat.le_add_left _ _)
    have h2 := (hbound (N₀ + k) hM).2
    rw [hstep k] at h2
    have hac : a * k = c * k + (a - c) * k := by
      have ha : a = c + (a - c) := (Nat.add_sub_of_le hlt.le).symm
      calc a * k = (c + (a - c)) * k := by rw [← ha]
        _ = c * k + (a - c) * k := add_mul c (a - c) k
    have hak_le : a * k ≤ a * (N₀ + k) := Nat.mul_le_mul_left a (Nat.le_add_left k N₀)
    have hineq : 2 ^ (c * k) * 2 ^ ((a - c) * k) ≤ 2 ^ (c * k) * (C * f N₀) := by
      calc 2 ^ (c * k) * 2 ^ ((a - c) * k)
        _ = 2 ^ (a * k) := by rw [← pow_add, ← hac]
        _ ≤ 2 ^ (a * (N₀ + k)) := Nat.pow_le_pow_right (by norm_num) hak_le
        _ ≤ C * (2 ^ (c * k) * f N₀) := h2
        _ = 2 ^ (c * k) * (C * f N₀) := by ring
    have hcancel : 2 ^ ((a - c) * k) ≤ C * f N₀ :=
      Nat.le_of_mul_le_mul_left hineq (by positivity)
    have hk_le : k ≤ (a - c) * k := by
      have h1ac : 1 ≤ a - c := Nat.le_sub_of_add_le' hlt
      simpa using Nat.mul_le_mul_right k h1ac
    have hpow : 2 ^ k ≤ 2 ^ ((a - c) * k) := Nat.pow_le_pow_right (by norm_num) hk_le
    have hk_lt : k < 2 ^ k := k.lt_two_pow_self
    have hk_ge : C * f N₀ + 1 ≤ k := le_max_right _ _
    omega

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.H3 := by
  intro h1 h2 h3 E hE D s
  obtain ⟨hDfin, hsfin⟩ := h1 E
  obtain ⟨d₁, N₁, hD⟩ := quotient_two_pow_growth hDfin
  obtain ⟨d₂, N₂, hs⟩ := torsion_two_pow_growth hsfin
  obtain ⟨hsum, L, hLan⟩ := h2 E
  obtain ⟨a, hLmero, hLord⟩ := exists_nat_order_of_analyticContinuation E hsum hLan
  obtain ⟨C, M, hCM⟩ := h3 E L a hLmero hLord
  let N₀ : ℕ := max N₁ N₂
  let c : ℕ := d₁ + d₂
  have hcomb : ∀ n : ℕ, N₀ ≤ n →
      D n * s n ≠ 0 ∧ D (n + 1) * s (n + 1) = 2 ^ c * (D n * s n) := by
    intro n hn
    obtain ⟨hDn0, hDns⟩ := hD n (le_trans (le_max_left _ _) hn)
    obtain ⟨hsn0, hsns⟩ := hs n (le_trans (le_max_right _ _) hn)
    refine ⟨mul_ne_zero hDn0 hsn0, ?_⟩
    show D (n + 1) * s (n + 1) = 2 ^ (d₁ + d₂) * (D n * s n)
    dsimp only [D, s]
    rw [hDns, hsns, pow_add]
    ring
  have hiter : ∀ k : ℕ, D (N₀ + k) * s (N₀ + k) = 2 ^ (c * k) * (D N₀ * s N₀) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := (hcomb (N₀ + k) (Nat.le_add_right N₀ k)).2
      rw [← Nat.add_assoc]
      calc D (N₀ + k + 1) * s (N₀ + k + 1)
        _ = 2 ^ c * (D (N₀ + k) * s (N₀ + k)) := hstep
        _ = 2 ^ c * (2 ^ (c * k) * (D N₀ * s N₀)) := by rw [ih]
        _ = 2 ^ (c * (k + 1)) * (D N₀ * s N₀) := by
          rw [mul_add, mul_one, pow_add]
          ring
  have hca : c = a :=
    exp_eq_of_theta (f := fun n ↦ D n * s n) (hcomb N₀ le_rfl).1 hiter hCM
  refine ⟨L, a, hLmero, hLord, N₀, fun n hn ↦ ?_⟩
  rw [← hca]
  exact hcomb n hn

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R3
