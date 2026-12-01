import OMAStatements.S_arxiv_2111_09037

namespace OMA.S_arxiv_2111_09037

open scoped ENNReal NNReal Matrix.Norms.Operator ComplexConjugate
open Polynomial Module Filter

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private abbrev B := (transition G).map (Nat.castRingHom ℂ)

private theorem nat_power (k : ℕ) (e f : G.Dart) :
    (transition G ^ k) e f = walks G k e f := by
  induction k generalizing e f with
  | zero => simp [walks, Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, walks]
    apply Finset.sum_congr rfl
    intro g _
    by_cases h : g.snd = f.fst ∧ g.fst ≠ f.snd <;> simp [transition, h, ih]

private theorem complex_power (k : ℕ) (e f : G.Dart) :
    (B G ^ k) e f = (walks G k e f : ℂ) := by
  rw [B, ← Matrix.map_pow, Matrix.map_apply, nat_power]
  rfl

private def maxWalks (k : ℕ) :=
  Finset.univ.sup (fun e : G.Dart => ∑ f : G.Dart, walks G k e f)

private theorem power_norm (k : ℕ) : ‖B G ^ k‖₊ = (maxWalks G k : ℝ≥0) := by
  classical
  rw [Matrix.linfty_opNNNorm_def]
  simp only [complex_power, Complex.nnnorm_natCast, ← Nat.cast_sum]
  unfold maxWalks
  have h (s : Finset G.Dart) (w : G.Dart → ℕ) :
      (s.sup fun i => (w i : ℝ≥0)) = (s.sup w : ℕ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp only [Finset.sup_insert, ih, Nat.cast_max]
  exact h _ _

private theorem sum_emb_le {I J : Type*} [Fintype I] [Fintype J] (ι : I ↪ J)
    (f : J → ℕ) : ∑ i, f (ι i) ≤ ∑ j, f j := by
  rw [← Finset.sum_map]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private theorem node_addition (H : SimpleGraph (Option V)) [DecidableRel H.Adj]
    (h : ∀ u v, H.Adj (some u) (some v) ↔ G.Adj u v) :
    perron G ≤ perron H := by
  let lift : G.Dart ↪ H.Dart := {
    toFun := fun e => ⟨(some e.fst, some e.snd), (h _ _).2 e.adj⟩
    inj' := by
      intro a b hab
      apply SimpleGraph.Dart.ext
      exact Prod.ext (Option.some.inj (congrArg (fun d : H.Dart => d.fst) hab))
        (Option.some.inj (congrArg (fun d : H.Dart => d.snd) hab)) }
  have hw (k : ℕ) (e f : G.Dart) : walks G k e f ≤ walks H k (lift e) (lift f) := by
    induction k generalizing e f with
    | zero => simp [walks]
    | succ k ih =>
      rw [walks, walks]
      refine le_trans ?_ (sum_emb_le lift _)
      apply Finset.sum_le_sum
      intro g _
      change (if g.snd = f.fst ∧ g.fst ≠ f.snd then _ else 0) ≤
        (if some g.snd = some f.fst ∧ some g.fst ≠ some f.snd then _ else 0)
      by_cases hg : g.snd = f.fst ∧ g.fst ≠ f.snd
      · rw [if_pos hg, if_pos ⟨congrArg some hg.1, fun hh => hg.2 (Option.some.inj hh)⟩]
        exact ih e g
      · rw [if_neg hg]
        exact Nat.zero_le _
  have hm (k : ℕ) : maxWalks G k ≤ maxWalks H k := by
    apply Finset.sup_le
    intro e _
    exact (Finset.sum_le_sum (fun f _ => hw k e f)).trans
      ((sum_emb_le lift (walks H k (lift e))).trans
        (Finset.le_sup (f := fun g => ∑ j, walks H k g j) (Finset.mem_univ (lift e))))
  apply le_of_tendsto_of_tendsto' (spectrum.gelfand_formula (B G))
    (spectrum.gelfand_formula (B H))
  intro k
  apply ENNReal.rpow_le_rpow _ (by positivity)
  rw [power_norm, power_norm]
  exact_mod_cast hm k

private theorem walk_upper (k : ℕ) (hk : 0 < k) :
    perron G ≤ (maxWalks G k : ℝ≥0∞) ^ (1 / (k : ℝ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  cases isEmpty_or_nonempty G.Dart with
  | inl h =>
    simp [perron, spectralRadius]
  | inr h =>
    have hu := spectrum.spectralRadius_le_pow_nnnorm_pow_one_div ℂ (B G) k
    rw [power_norm] at hu
    simpa [perron, B] using hu

-- Polynomial expressions in an operator are detected by their trace pairings
-- precisely when its eigenspaces span the space.
private theorem diagonal_iff_trace {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (f : End ℂ E) :
    (⨆ z : ℂ, f.eigenspace z) = ⊤ ↔
      ∀ p : ℂ[X], (∀ q : ℂ[X], LinearMap.trace ℂ E (aeval f (p * q)) = 0) →
        aeval f p = 0 := by
  classical
  constructor
  · intro h p htr
    let D := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top f.eigenspaces_iSupIndep h
    let I := (z : ℂ) × Fin (finrank ℂ (f.eigenspace z))
    let b : Basis I ℂ E := D.collectedBasis fun z => finBasis ℂ (f.eigenspace z)
    let _ : Fintype I := FiniteDimensional.fintypeBasisIndex b
    let μ : I → ℂ := Sigma.fst
    have he (i : I) : f (b i) = μ i • b i :=
      Module.End.mem_eigenspace_iff.mp (D.collectedBasis_mem _ i)
    obtain ⟨q, hq⟩ := (Polynomial.exists_eval_eq_iff μ (fun i => conj (p.eval (μ i)))).mpr
      (fun i j hij => by simp [hij])
    have ht := htr q
    rw [LinearMap.trace_eq_matrix_trace _ b, Matrix.trace] at ht
    have hz : ∑ i : I, (Complex.normSq (p.eval (μ i)) : ℂ) = 0 := by
      convert ht using 1
      apply Finset.sum_congr rfl
      intro i _
      simp [LinearMap.toMatrix_apply, Module.End.aeval_apply_of_mem_apply_eq_smul (he i),
        hq]
      rw [mul_comm, Complex.mul_conj]
    have hr : ∑ i : I, Complex.normSq (p.eval (μ i)) = 0 := by exact_mod_cast hz
    apply b.ext
    intro i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg
      (p.eval (μ i)))).mp hr i (Finset.mem_univ i)
    simp [Module.End.aeval_apply_of_mem_apply_eq_smul (he i), Complex.normSq_eq_zero.mp hi]
  · intro h
    obtain ⟨n, hn, s, _, hnil, hs, hsum⟩ := f.exists_isNilpotent_isSemisimple
    obtain ⟨p, hp⟩ := Algebra.adjoin_mem_exists_aeval ℂ f hn
    have hn0 : n = 0 := by
      rw [← hp]
      apply h
      intro q
      rw [map_mul]
      apply IsNilpotent.eq_zero
      apply LinearMap.isNilpotent_trace_of_isNilpotent
      exact ((Commute.all p q).map (aeval f)).isNilpotent_mul_right (hp.symm ▸ hnil)
    simpa [hsum, hn0] using hs.iSup_eigenspace_eq_top

private theorem diagonal_iff_matrix_trace {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) :
    (⨆ z : ℂ, Module.End.eigenspace A.toLin' z) = ⊤ ↔
      ∀ p : ℂ[X], (∀ q : ℂ[X], (aeval A (p * q)).trace = 0) → aeval A p = 0 := by
  have h (p : ℂ[X]) : aeval A.toLin' p = (aeval A p).toLin' :=
    aeval_algHom_apply Matrix.toLinAlgEquiv' A p
  simpa only [h, Matrix.trace_toLin'_eq, LinearEquiv.map_eq_zero_iff] using
    (diagonal_iff_trace A.toLin')

private def combination {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)
    (c : Fin (Fintype.card I) → ℂ) := ∑ k, c k • A ^ k.val

private theorem combination_is_eval {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)
    (c : Fin (Fintype.card I) → ℂ) :
    ∃ p : ℂ[X], aeval A p = combination A c := by
  refine ⟨∑ k, monomial k.val (c k), ?_⟩
  simp [combination, aeval_monomial, Algebra.smul_def]

private theorem eval_is_combination {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)
    (p : ℂ[X]) : ∃ c, aeval A p = combination A c := by
  let r := p %ₘ A.charpoly
  have hr : r.degree < (Fintype.card I : WithBot ℕ) := by
    simpa [r, Matrix.charpoly_degree_eq_dim] using degree_modByMonic_lt p A.charpoly_monic
  refine ⟨fun k => r.coeff k, ?_⟩
  rw [A.aeval_eq_aeval_mod_charpoly p]
  change aeval A r = _
  have he := Polynomial.sum_fin (fun i t => monomial i (R := ℂ) t)
    (fun i => monomial_zero_right _) hr
  rw [Polynomial.sum_monomial_eq] at he
  conv_lhs => rw [← he]
  simp [combination, aeval_monomial, Algebra.smul_def]

private theorem open_kernel (c : Fin (Fintype.card G.Dart) → ℂ) :
    c ∈ LinearMap.ker (openCounts G).mulVecLin ↔ combination (B G) c = 0 := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro h
    ext e f
    simpa [openCounts, Matrix.mulVec, dotProduct, combination, Matrix.sum_apply,
      complex_power, mul_comm] using congrFun h (e, f)
  · intro h
    funext ⟨e, f⟩
    simpa [openCounts, Matrix.mulVec, dotProduct, combination, Matrix.sum_apply,
      complex_power, mul_comm] using congrArg (fun M : Matrix G.Dart G.Dart ℂ => M e f) h

private theorem closed_kernel (c : Fin (Fintype.card G.Dart) → ℂ) :
    c ∈ LinearMap.ker (closedCounts G).mulVecLin ↔
      ∀ i : Fin (Fintype.card G.Dart), ((B G ^ i.val) * combination (B G) c).trace = 0 := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  apply forall_congr'
  intro i
  have htrace (k : ℕ) : (B G ^ k).trace = ∑ e, (walks G k e e : ℂ) := by
    simp [Matrix.trace, Matrix.diag, complex_power]
  simp only [closedCounts, combination, Matrix.mulVec, dotProduct, Pi.zero_apply,
    Finset.mul_sum, mul_smul_comm, ← pow_add, Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul, htrace]
  simp only [mul_comm]
  simp only [Finset.mul_sum]

private theorem graph_criterion :
    (⨆ z : ℂ, Module.End.eigenspace (B G).toLin' z) = ⊤ ↔
      (openCounts G).rank = (closedCounts G).rank := by
  let A := B G
  let U := (openCounts G).mulVecLin
  let T := (closedCounts G).mulVecLin
  have hle : LinearMap.ker U ≤ LinearMap.ker T := by
    intro c hc
    exact (closed_kernel G c).2 (by simp [(open_kernel G c).1 hc])
  have hrank : (openCounts G).rank = (closedCounts G).rank ↔
      LinearMap.ker T ≤ LinearMap.ker U := by
    change finrank ℂ (LinearMap.range U) = finrank ℂ (LinearMap.range T) ↔ _
    have hu := U.finrank_range_add_finrank_ker
    have ht := T.finrank_range_add_finrank_ker
    constructor
    · intro h
      exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).ge
    · intro h
      have he := congrArg (fun S : Submodule ℂ _ => finrank ℂ S) (le_antisymm hle h)
      omega
  rw [hrank, diagonal_iff_matrix_trace]
  constructor
  · intro hd c hc
    apply (open_kernel G c).2
    obtain ⟨p, hp⟩ := combination_is_eval A c
    rw [← hp]
    apply hd
    intro q
    obtain ⟨b, hb⟩ := eval_is_combination A q
    rw [mul_comm, map_mul, hp, hb]
    have hz := (closed_kernel G c).1 hc
    simpa [combination, Finset.sum_mul, smul_mul_assoc, Matrix.trace_sum,
      Matrix.trace_smul, A] using
      (show ∑ i, b i • ((A ^ i.val) * combination A c).trace = 0 by simp [A, hz])
  · intro h p hp
    obtain ⟨c, hc⟩ := eval_is_combination A p
    rw [hc]
    apply (open_kernel G c).1
    apply h
    apply (closed_kernel G c).2
    intro i
    have ht := hp (X ^ i.val)
    rw [mul_comm, map_mul, map_pow, aeval_X, hc] at ht
    exact ht

end OMA.S_arxiv_2111_09037

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_09037.main := by
  constructor
  · intro V _ _ G _
    exact OMA.S_arxiv_2111_09037.graph_criterion G
  · intro V _ _ G H _ _ h
    exact ⟨OMA.S_arxiv_2111_09037.node_addition G H h, OMA.S_arxiv_2111_09037.walk_upper H⟩
