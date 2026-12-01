import OMAStatements.S_mo_208795

namespace OMA.S_mo_208795

open Set Filter Metric
open scoped Topology unitInterval BoundedContinuousFunction NNReal

noncomputable section

/-- Pull a compact cover back to the Banach space. Baire gives a ball in one
preimage. Translating and shrinking the closed unit ball into that ball shows
that even its image closure must stay in the subspace. -/
private theorem obstruction {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : Submodule ℝ F) (T : E →L[ℝ] F) (hT : ∀ x, T x ∈ V)
    (hole : ∃ y ∈ closure (T '' closedBall 0 1), y ∉ V) : ¬ SigmaCompactSpace V := by
  intro hs
  obtain ⟨K, hK, hcov⟩ := isSigmaCompact_iff_sigmaCompactSpace.mpr hs
  have cover : ⋃ n, T ⁻¹' K n = univ := by
    rw [← preimage_iUnion, hcov]
    exact eq_univ_of_forall hT
  obtain ⟨n, x, hx⟩ := nonempty_interior_of_iUnion_of_closed
    (fun i => (hK i).isClosed.preimage T.continuous) cover
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let a := r / 2
  have ha : 0 < a := half_pos hr
  let shift : F → F := fun z => T x + a • z
  have hclosed : IsClosed (shift ⁻¹' K n) :=
    (hK n).isClosed.preimage (continuous_const.add (continuous_const.smul continuous_id))
  have hsub : T '' closedBall 0 1 ⊆ shift ⁻¹' K n := by
    rintro _ ⟨u, hu, rfl⟩
    have hu' : ‖u‖ ≤ 1 := by simpa [mem_closedBall] using hu
    have hb : x + a • u ∈ ball x r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
      exact (mul_le_of_le_one_right ha.le hu').trans_lt (half_lt_self hr)
    simpa [shift, map_add, map_smul] using hball hb
  obtain ⟨y, hy, hout⟩ := hole
  have hmem : T x + a • y ∈ K n := closure_minimal hsub hclosed hy
  have hV : T x + a • y ∈ V  := by
    change T x + a • y ∈ (V : Set F)
    rw [← hcov]
    exact mem_iUnion.mpr ⟨n, hmem⟩
  exact hout ((V.smul_mem_iff ha.ne').mp ((V.add_mem_iff_right (hT x)).mp hV))

/-- Compact closures of uniformly bounded, uniformly Lipschitz families. -/
private theorem closed_cover :
    ∃ A : ℕ → Set cOne, (∀ n, IsClosed (A n) ∧ TotallyBounded (A n)) ∧
      ⋃ n, A n = univ := by
  let embed : cOne → I →ᵇ ℝ := fun f => BoundedContinuousFunction.mkOfCompact f.val
  have he : IsUniformInducing embed :=
    (ContinuousMap.isUniformInducing_equivBoundedOfCompact I ℝ).comp
      isUniformEmbedding_subtype_val.isUniformInducing
  let B (n : ℕ) : Set (I →ᵇ ℝ) := {f | ‖f‖ ≤ n ∧ LipschitzWith n f}
  have hc (n : ℕ) : IsCompact (closure (B n)) := by
    apply BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 (n : ℝ))
      (isCompact_closedBall ..)
    · intro f x hf
      simpa [Metric.mem_closedBall] using (f.norm_coe_le_norm x).trans hf.1
    · exact (LipschitzWith.uniformEquicontinuous _ (n : ℝ≥0) fun f => f.2.2).equicontinuous
  refine ⟨fun n => embed ⁻¹' closure (B n), fun n => ⟨isClosed_closure.preimage he.isInducing.continuous,
    totallyBounded_preimage he (hc n).totallyBounded⟩, eq_univ_of_forall ?_⟩
  intro f
  obtain ⟨g, hg, hgf⟩ := f.property
  obtain ⟨k, hk⟩ := hg.exists_lipschitzOnWith one_ne_zero (convex_Icc ..) isCompact_Icc
  obtain ⟨n, hn⟩ := exists_nat_ge (max ‖embed f‖ (k : ℝ))
  refine mem_iUnion.mpr ⟨n, subset_closure ⟨(le_max_left ..).trans hn, ?_⟩⟩
  have heq : (fun x : I => g x) = (⇑(embed f)) := funext hgf
  rw [← heq]
  apply hk.to_restrict.weaken
  exact_mod_cast (le_max_right ..).trans hn

private abbrev BFun := ℝ →ᵇ ℝ

private def primitive (f : BFun) (x : ℝ) := ∫ t in (1/2 : ℝ)..x, f t

private theorem primitive_derivative (f : BFun) (x : ℝ) :
    HasDerivAt (primitive f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (f.continuous.intervalIntegrable ..)
    f.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter f.continuous.continuousAt

private theorem primitive_smooth (f : BFun) : ContDiff ℝ 1 (primitive f) := by
  apply contDiff_one_iff_deriv.mpr
  exact ⟨fun x => (primitive_derivative f x).differentiableAt,
    (show deriv (primitive f) = f from funext fun x => (primitive_derivative f x).deriv) ▸
      f.continuous⟩

private def integrate : BFun →L[ℝ] C(I, ℝ) := by
  let L : BFun →ₗ[ℝ] C(I, ℝ) := {
    toFun := fun f => ⟨fun x => primitive f x, (primitive_smooth f).continuous.comp continuous_subtype_val⟩
    map_add' := by
      intro f g
      ext x
      exact intervalIntegral.integral_add (f.continuous.intervalIntegrable ..)
        (g.continuous.intervalIntegrable ..)
    map_smul' := by
      intro a f
      ext x
      exact intervalIntegral.integral_smul a (fun t => f t) }
  apply L.mkContinuous 1
  intro f
  rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg f)]
  intro x
  apply (intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t => f t) (fun t _ => f.norm_coe_le_norm t)).trans
  apply mul_le_of_le_one_right (norm_nonneg f)
  exact abs_le.mpr ⟨by linarith [x.2.1], by linarith [x.2.2]⟩

private def corner : C(I, ℝ) :=
  ⟨fun x => |(x : ℝ) - 1/2|, by fun_prop⟩

private theorem corner_not_mem : corner ∉ cOne := by
  rintro ⟨g, hg, heq⟩
  have hnb : Icc (0 : ℝ) 1 ∈ 𝓝 (1/2 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hd := (hg.differentiableOn one_ne_zero _ (mem_of_mem_nhds hnb)).differentiableAt hnb
  have he : (fun x : ℝ => |x - 1/2|) =ᶠ[𝓝 (1/2 : ℝ)] g := by
    filter_upwards [hnb] with x hx
    exact (heq ⟨x, hx⟩).symm
  have hab := hd.congr_of_eventuallyEq he
  have htrans : DifferentiableAt ℝ (fun x : ℝ => x + 1/2) 0 := by fun_prop
  apply not_differentiableAt_abs_zero
  have hab' : DifferentiableAt ℝ (fun x : ℝ => |x - 1/2|) (0 + 1/2) := by simpa using hab
  simpa [Function.comp_def] using hab'.comp 0 htrans

/-- Rounding the corner with sqrt((x-1/2)^2 + e^2) gives primitives
with derivatives bounded by one and uniform approximation error at most e. -/
private theorem corner_mem_closure : corner ∈ closure (integrate '' closedBall 0 1) := by
  apply Metric.mem_closure_iff.mpr
  intro δ hδ
  let e := δ / 2
  have he : 0 < e := half_pos hδ
  let s (x : ℝ) := Real.sqrt ((x - 1/2)^2 + e^2)
  let d (x : ℝ) := (x - 1/2) / s x
  have hpos (x : ℝ) : 0 < s x := by dsimp [s]; positivity
  have hlow (x : ℝ) : |x - 1/2| ≤ s x := Real.abs_le_sqrt (by nlinarith [sq_nonneg e])
  have hupp (x : ℝ) : s x ≤ |x - 1/2| + e := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [sq_abs (x - 1/2), mul_nonneg (abs_nonneg (x - 1/2)) he.le]⟩
  have hd (x : ℝ) : HasDerivAt s (d x) x := by
    have h := (((hasDerivAt_id x).sub_const (1/2 : ℝ)).pow 2).add_const (e^2)
    convert (h.sqrt (by change (x - 1/2)^2 + e^2 ≠ 0; positivity)) using 1 <;>
      simp [s, d, id, div_eq_mul_inv] <;> ring
  have hdc : Continuous d := by
    apply Continuous.div (continuous_id.sub continuous_const) _ (fun x => (hpos x).ne')
    exact continuous_iff_continuousAt.mpr <| fun x => (hd x).continuousAt
  have hbd (x : ℝ) : ‖d x‖ ≤ 1 := by
    change |(x - 1/2) / s x| ≤ 1
    rw [abs_div, abs_of_pos (hpos x), div_le_one (hpos x)]
    exact hlow x
  let f : BFun := BoundedContinuousFunction.ofNormedAddCommGroup d hdc 1 hbd
  have hf : f ∈ closedBall 0 1 := by
    simpa [mem_closedBall] using
      (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hdc zero_le_one hbd)
  refine ⟨integrate f, ⟨f, hf, rfl⟩, ContinuousMap.dist_lt_of_nonempty ?_⟩
  intro x
  have hval : integrate f x = s x - e := by
    change (∫ t in (1/2 : ℝ)..↑x, d t) = s x - e
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hdc.intervalIntegrable ..)]
    simp [s, Real.sqrt_sq he.le]
  rw [Real.dist_eq, hval]
  change |(|(x : ℝ) - 1/2|) - (s x - e)| < δ
  exact (abs_le.mpr ⟨by linarith [hupp x, he], by linarith [hlow x]⟩ : _ ≤ e).trans_lt
    (half_lt_self hδ)

end

end OMA.S_mo_208795

open OMA.S_mo_208795 in
theorem OMA.solution : type_of% @OMA.S_mo_208795.main := by
  refine ⟨⟨inferInstance, closed_cover, obstruction cOne integrate ?_
    ⟨corner, corner_mem_closure, corner_not_mem⟩⟩, @obstruction⟩
  exact fun f => ⟨primitive f, (primitive_smooth f).contDiffOn, fun _ => rfl⟩
