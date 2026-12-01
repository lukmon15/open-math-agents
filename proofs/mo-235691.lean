import OMAStatements.S_mo_235691

namespace OMA.S_mo_235691

open Finset MvPolynomial AddMonoidAlgebra

private theorem first_mono {n : ℕ} :
    Monotone (fun d : Lex (Fin (n+1) →₀ ℕ) => (ofLex d) 0) := by
  intro a b h
  rcases h.lt_or_eq with h | rfl
  · obtain ⟨i, hi, hab⟩ := Finsupp.Lex.lt_iff.mp h
    obtain rfl | hi' := eq_or_lt_of_le (Fin.zero_le i)
    · exact hab.le
    · exact (hi _ hi').le
  · exact le_rfl

/-- The greatest leading monomial after elementary-symmetric substitution has first
exponent at least the ordinary degree of every monomial in the input. -/
private theorem totalDegree_bound {n D : ℕ} (A : MvPolynomial (Fin n) ℤ)
    (hD : ∀ i, ((esymmAlgHom (Fin n) ℤ n A).val).degreeOf i ≤ D) :
    A.totalDegree ≤ D := by
  classical
  cases n with
  | zero =>
    rw [totalDegree, Finset.sup_le_iff]
    intro t _
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp
  | succ n =>
    by_cases hA : A = 0
    · simp [hA]
    let p := (esymmAlgHom (Fin (n+1)) ℤ (n+1) A).val
    have hp : p ≠ 0 := by
      intro h
      apply hA
      apply esymmAlgHom_fin_injective ℤ (m := n+1) le_rfl
      exact Subtype.ext (by simpa [p] using h)
    let term := fun t : Fin (n+1) →₀ ℕ => esymmAlgHomMonomial (Fin (n+1)) t (A.coeff t)
    let deg := fun t => (term t).supDegree toLex
    have hdeg (t) (ht : t ∈ A.support) :
        ⇑(ofLex (deg t)) = Fin.accumulate (n+1) (n+1) t :=
      supDegree_esymmAlgHomMonomial (mem_support_iff.mp ht) t le_rfl
    have hinj : Set.InjOn deg A.support := by
      intro t ht u hu h
      apply DFunLike.ext'
      apply Fin.accumulate_injective (m := n+1) le_rfl
      rw [← hdeg t ht, ← hdeg u hu, h]
    obtain ⟨u, hu, hmax⟩ :=
      Finset.exists_mem_eq_sup A.support (support_nonempty.mpr hA) deg
    have hmax' (t) (ht : t ∈ A.support) : deg t ≤ deg u :=
      (Finset.le_sup (f := deg) ht).trans_eq hmax
    have hsum : p = ∑ t ∈ A.support, term t := by
      change (esymmAlgHom _ _ _ A).val = _
      conv_lhs => rw [A.as_sum, map_sum, AddSubmonoidClass.coe_finsetSum]
      rfl
    have hlead : p.supDegree toLex = deg u := by
      rw [hsum]
      exact (supDegree_leadingCoeff_sum_eq (f := term) hu
        (fun t ht hne => (hmax' t ht).lt_of_ne (hinj.ne ht hu hne))).1
    obtain ⟨v, hv, he⟩ := exists_supDegree_mem_support toLex hp
    rw [totalDegree, Finset.sup_le_iff]
    intro t ht
    calc
      t.sum (fun _ e => e) = (ofLex (deg t)) 0 := by
        rw [congrFun (hdeg t ht) (0 : Fin (n+1))]
        simp [Fin.accumulate_apply, Finsupp.sum_fintype]
      _ ≤ (ofLex (deg u)) 0 := first_mono (hmax' t ht)
      _ = v 0 := by rw [← hlead, he]; rfl
      _ ≤ p.degreeOf 0 := monomial_le_degreeOf _ hv
      _ ≤ D := hD 0

private theorem coeff_symmetric (n m k : ℕ) :
    ((orbitPolynomial n m).coeff k).IsSymmetric := by
  classical
  intro e
  let f := (rename e : MvPolynomial (Fin n) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ)
  change f.toRingHom ((orbitPolynomial n m).coeff k) = _
  rw [← Polynomial.coeff_map]
  suffices (orbitPolynomial n m).map f.toRingHom = orbitPolynomial n m by rw [this]
  have hs := powersetCard_map e.toEmbedding (n - m) (univ : Finset (Fin n))
  rw [map_univ_equiv] at hs
  simp [orbitPolynomial, f, Polynomial.map_prod, Polynomial.map_sub]
  conv_rhs => rw [hs]
  simp [mapEmbedding_apply]

private theorem coeff_degree (n m j : ℕ) (hm : m ≤ n) (hj : j ≤ n.choose m)
    (i : Fin n) :
    ((orbitPolynomial n m).coeff (n.choose m - j)).degreeOf i ≤ j * m := by
  classical
  let S := (univ : Finset (Fin n)).powersetCard (n - m)
  have hcard : S.card = n.choose m := by simp [S, Nat.choose_symm hm]
  let r := fun s : Finset (Fin n) => -(∏ k ∈ s, (X k : MvPolynomial (Fin n) ℤ) ^ m)
  have hcoeff : (orbitPolynomial n m).coeff (n.choose m - j) =
      ∑ t ∈ S.powersetCard j, ∏ s ∈ t, r s := by
    have h := S.prod_X_add_C_coeff r (k := n.choose m - j) (by rw [hcard]; omega)
    rw [hcard, Nat.sub_sub_self hj] at h
    simpa [orbitPolynomial, S, r, sub_eq_add_neg] using h
  have hr (s : Finset (Fin n)) : (r s).degreeOf i ≤ m := by
    unfold r
    rw [degreeOf_neg]
    apply (degreeOf_prod_le ..).trans
    calc
      _ ≤ ∑ k ∈ s, m * (if i = k then 1 else 0) := by
        gcongr with k
        simpa only [degreeOf_X] using degreeOf_pow_le i (X k : MvPolynomial (Fin n) ℤ) m
      _ ≤ m := by
        by_cases hi : i ∈ s <;> simp [mul_ite, hi]
  rw [hcoeff]
  apply (degreeOf_sum_le ..).trans
  apply Finset.sup_le
  intro t ht
  apply (degreeOf_prod_le ..).trans
  calc
    _ ≤ ∑ _s ∈ t, m := Finset.sum_le_sum (fun s _ => hr s)
    _ = j * m := by simp [(Finset.mem_powersetCard.mp ht).2]

private theorem solutionAux : type_of% @OMA.S_mo_235691.main := by
  intro n m j hm hj
  let p := (orbitPolynomial n m).coeff (n.choose m - j)
  obtain ⟨A, hA⟩ := (esymmAlgHom_fin_bijective ℤ n).2
    (⟨p, coeff_symmetric n m _⟩ : symmetricSubalgebra (Fin n) ℤ)
  have hval := congrArg Subtype.val hA
  refine ⟨A, ⟨(esymmAlgHom_apply A).symm.trans hval, totalDegree_bound A ?_⟩, ?_⟩
  · intro i
    rw [hval]
    exact coeff_degree n m j hm hj i
  · intro B hB
    apply esymmAlgHom_fin_injective ℤ (m := n) le_rfl
    apply Subtype.ext
    exact ((esymmAlgHom_apply B).trans hB.1).trans hval.symm

end OMA.S_mo_235691

theorem OMA.solution : type_of% @OMA.S_mo_235691.main :=
  OMA.S_mo_235691.solutionAux
