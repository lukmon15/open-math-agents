import OMAStatements.S_mo_334614
import Mathlib

namespace OMA.P_mo_334614

open Set Filter Topology
open OMA.S_mo_334614

/-- A preconnected set in the target of a chart whose preimage misses the frontier of the closed
set `K` is pulled back into the interior of `K` or into the complement of `K`. -/
lemma piece {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosed K)
    (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (T : Set (EuclideanSpace ℝ (Fin n))) (hT : IsPreconnected T) (hTt : T ⊆ φ.target)
    (hTS : ∀ z ∈ T, φ.symm z ∉ frontier K) :
    φ.symm '' T ⊆ interior K ∨ φ.symm '' T ⊆ Kᶜ := by
  have hP : IsPreconnected (φ.symm '' T) := hT.image _ (φ.continuousOn_symm.mono hTt)
  refine hP.subset_or_subset isOpen_interior hK.isOpen_compl ?_ ?_
  · exact Set.disjoint_left.2 fun y hy hyc => hyc (interior_subset hy)
  · rintro y ⟨z, hz, rfl⟩
    by_cases hy : φ.symm z ∈ K
    · left
      by_contra hni
      exact hTS z hz ⟨subset_closure hy, hni⟩
    · right
      exact hy

/-- The line `t ↦ z + t • v` tends to `z` as `t` tends to `0` from the right. -/
lemma tendsto_line {n : ℕ} (z v : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun t : ℝ => z + t • v) (𝓝[>] 0) (𝓝 z) := by
  have hc : Continuous (fun t : ℝ => z + t • v) := by fun_prop
  have h := hc.tendsto 0
  simp only [zero_smul, add_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- If the points `z + t • v` lie in `T` for small positive `t`, then the preimage of `z` under
the chart lies in the closure of the preimage of `T`. -/
lemma mem_closure_symm_image {n : ℕ}
    (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    {z v : EuclideanSpace ℝ (Fin n)} (hz : z ∈ φ.target) {T : Set (EuclideanSpace ℝ (Fin n))}
    (hT : ∀ᶠ t : ℝ in 𝓝[>] 0, z + t • v ∈ T) :
    φ.symm z ∈ closure (φ.symm '' T) := by
  have h2 : Tendsto (fun t : ℝ => φ.symm (z + t • v)) (𝓝[>] 0) (𝓝 (φ.symm z)) :=
    (φ.continuousAt_symm hz).tendsto.comp (tendsto_line z v)
  exact mem_closure_of_tendsto h2 (hT.mono fun t ht => Set.mem_image_of_mem _ ht)

/-- The open half ball `{z ∈ ball c r | 0 < s * z i}` is preconnected. -/
lemma halfBall_preconnected {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r s : ℝ) (i : Fin n) :
    IsPreconnected (Metric.ball c r ∩ {z : EuclideanSpace ℝ (Fin n) | 0 < s * z i}) := by
  have hl : IsLinearMap ℝ (fun z : EuclideanSpace ℝ (Fin n) => s * z i) :=
    ((s • EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ).isLinear
  exact ((convex_ball c r).inter (convex_halfSpace_gt hl 0)).isPreconnected

/-- The local statement: around a frontier point that lies in the closure of the interior, all
points of `K` lie in the closure of the interior. -/
lemma local_lemma {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosed K)
    (hS : IsEmbeddedSubmanifold (frontier K)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier K) (hxA : x ∈ closure (interior K)) :
    ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ x ∈ U ∧ U ∩ K ⊆ closure (interior K) := by
  obtain ⟨φ, k, hxs, hφ⟩ := hS x hx
  have hc : φ x ∈ φ.target := φ.map_source hxs
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 φ.open_target _ hc
  have hUo : IsOpen (φ.source ∩ φ ⁻¹' Metric.ball (φ x) r) :=
    φ.isOpen_inter_preimage Metric.isOpen_ball
  have hxU : x ∈ φ.source ∩ φ ⁻¹' Metric.ball (φ x) r := ⟨hxs, Set.mem_preimage.2 (Metric.mem_ball_self hr)⟩
  have key : ∀ y ∈ φ.source, (y ∈ frontier K ↔ ∀ i : Fin n, k ≤ (i : ℕ) → φ y i = 0) := by
    intro y hy
    constructor
    · intro hyS
      have h : φ y ∈ φ '' (φ.source ∩ frontier K) := ⟨y, ⟨hy, hyS⟩, rfl⟩
      rw [hφ] at h
      exact h.2
    · intro h
      have h' : φ y ∈ φ.target ∩ {y | ∀ i : Fin n, k ≤ (i : ℕ) → y i = 0} :=
        ⟨φ.map_source hy, h⟩
      rw [← hφ] at h'
      obtain ⟨s, ⟨hs, hsS⟩, hsy⟩ := h'
      have := φ.injOn hs hy hsy
      rwa [← this]
  obtain ⟨w, hwU, hwI⟩ := mem_closure_iff.1 hxA _ hUo hxU
  by_cases hk : ∃ i : Fin n, k ≤ (i : ℕ)
  swap
  · exfalso
    have hwS : w ∈ frontier K := (key w hwU.1).2 (fun i hi => (hk ⟨i, hi⟩).elim)
    exact hwS.2 hwI
  obtain ⟨i, hi⟩ := hk
  -- the two open half balls and their preimages
  have hTt : ∀ s : ℝ, Metric.ball (φ x) r ∩ {z : EuclideanSpace ℝ (Fin n) | 0 < s * z i} ⊆
      φ.target := fun s z hz => hball hz.1
  have hP : ∀ s : ℝ,
      φ.symm '' (Metric.ball (φ x) r ∩ {z : EuclideanSpace ℝ (Fin n) | 0 < s * z i}) ⊆ interior K ∨
      φ.symm '' (Metric.ball (φ x) r ∩ {z : EuclideanSpace ℝ (Fin n) | 0 < s * z i}) ⊆ Kᶜ := by
    intro s
    refine piece hK φ _ (halfBall_preconnected _ _ _ _) (hTt s) ?_
    intro z hz hzS
    have h0 := (key _ (φ.map_target (hTt s hz))).1 hzS i hi
    rw [φ.right_inv (hTt s hz)] at h0
    have h1 : 0 < s * z i := hz.2
    rw [h0, mul_zero] at h1
    exact lt_irrefl _ h1
  have hP' : ∀ s : ℝ,
      (φ.symm '' (Metric.ball (φ x) r ∩ {z : EuclideanSpace ℝ (Fin n) | 0 < s * z i}) ∩
        K).Nonempty →
      φ.symm '' (Metric.ball (φ x) r ∩ {z : EuclideanSpace ℝ (Fin n) | 0 < s * z i}) ⊆
        interior K := by
    rintro s ⟨p, hp, hpK⟩
    rcases hP s with h | h
    · exact h
    · exact absurd hpK (h hp)
  have hmem : ∀ s : ℝ, ∀ y ∈ φ.source ∩ φ ⁻¹' Metric.ball (φ x) r, 0 < s * φ y i →
      y ∈ φ.symm '' (Metric.ball (φ x) r ∩ {z : EuclideanSpace ℝ (Fin n) | 0 < s * z i}) :=
    fun s y hy h => ⟨φ y, ⟨Set.mem_preimage.1 hy.2, h⟩, φ.left_inv hy.1⟩
  have hcl : ∀ s : ℝ, s ≠ 0 → ∀ y ∈ φ.source ∩ φ ⁻¹' Metric.ball (φ x) r, φ y i = 0 →
      y ∈ closure
        (φ.symm '' (Metric.ball (φ x) r ∩ {z : EuclideanSpace ℝ (Fin n) | 0 < s * z i})) := by
    intro s hs y hy h0
    have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, φ y + t • EuclideanSpace.single i s ∈
        Metric.ball (φ x) r ∩ {z : EuclideanSpace ℝ (Fin n) | 0 < s * z i} := by
      have ha : ∀ᶠ t : ℝ in 𝓝[>] 0, φ y + t • EuclideanSpace.single i s ∈ Metric.ball (φ x) r :=
        (tendsto_line (φ y) (EuclideanSpace.single i s)).eventually
          (Metric.isOpen_ball.mem_nhds (Set.mem_preimage.1 hy.2))
      have hb : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
      filter_upwards [ha, hb] with t hta htb
      refine ⟨hta, ?_⟩
      have hpos : 0 < t * (s * s) := mul_pos htb (mul_self_pos.2 hs)
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
        if_true, h0, zero_add, smul_eq_mul]
      linarith
    have h2 := mem_closure_symm_image φ (φ.map_source hy.1) h1
    rwa [φ.left_inv hy.1] at h2
  -- some sign has its piece inside the interior
  have hsign : ∃ s : ℝ, s ≠ 0 ∧
      φ.symm '' (Metric.ball (φ x) r ∩ {z : EuclideanSpace ℝ (Fin n) | 0 < s * z i}) ⊆
        interior K := by
    rcases lt_trichotomy (φ w i) 0 with h | h | h
    · refine ⟨-1, by norm_num, hP' (-1) ⟨w, hmem (-1) w hwU (by linarith), interior_subset hwI⟩⟩
    · refine ⟨1, one_ne_zero, hP' 1 ?_⟩
      obtain ⟨p, hpI, hp⟩ :=
        mem_closure_iff.1 (hcl 1 one_ne_zero w hwU h) _ isOpen_interior hwI
      exact ⟨p, hp, interior_subset hpI⟩
    · refine ⟨1, one_ne_zero, hP' 1 ⟨w, hmem 1 w hwU (by linarith), interior_subset hwI⟩⟩
  obtain ⟨s, hs0, hPs⟩ := hsign
  refine ⟨_, hUo, hxU, ?_⟩
  rintro y ⟨hyU, hyK⟩
  rcases lt_trichotomy (s * φ y i) 0 with h | h | h
  · have hy' := hmem (-s) y hyU (by linarith)
    exact subset_closure (hP' (-s) ⟨y, hy', hyK⟩ hy')
  · have h0 : φ y i = 0 := by
      rcases mul_eq_zero.1 h with h | h
      · exact absurd h hs0
      · exact h
    exact closure_mono hPs (hcl s hs0 y hyU h0)
  · exact subset_closure (hPs (hmem s y hyU h))

/-- The theorem without the hypothesis on the dimension. -/
theorem closure_interior_eq {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosed K)
    (hconn : IsConnected K) (hint : (interior K).Nonempty)
    (hS : IsEmbeddedSubmanifold (frontier K)) : K = closure (interior K) := by
  refine Set.Subset.antisymm ?_ (closure_minimal interior_subset hK)
  intro y hyK
  by_contra hyA
  obtain ⟨p, hp⟩ := hint
  have hcover : K ⊆ closure (interior K) ∪ closure (K \ closure (interior K)) := by
    intro z hz
    by_cases hzA : z ∈ closure (interior K)
    · exact Or.inl hzA
    · exact Or.inr (subset_closure ⟨hz, hzA⟩)
  obtain ⟨x, hxK, hxA, hxD⟩ := isPreconnected_closed_iff.1 hconn.isPreconnected _ _
    isClosed_closure isClosed_closure hcover
    ⟨p, interior_subset hp, subset_closure hp⟩ ⟨y, hyK, subset_closure ⟨hyK, hyA⟩⟩
  have hxI : x ∉ interior K := by
    intro hxI
    obtain ⟨q, hqI, hq⟩ := mem_closure_iff.1 hxD _ isOpen_interior hxI
    exact hq.2 (subset_closure hqI)
  obtain ⟨U, hUo, hxU, hU⟩ := local_lemma hK hS ⟨subset_closure hxK, hxI⟩ hxA
  obtain ⟨q, hqU, hq⟩ := mem_closure_iff.1 hxD U hUo hxU
  exact hq.2 (hU ⟨hqU, hq.1⟩)

end OMA.P_mo_334614

theorem OMA.solution : type_of% @OMA.S_mo_334614.main := by
  intro n K _ hK hconn hint hS
  exact OMA.P_mo_334614.closure_interior_eq hK hconn hint hS
