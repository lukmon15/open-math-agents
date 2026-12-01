import OMAStatements.S_arxiv_1910_01095
import Mathlib

open scoped BigOperators

namespace OMA.P_arxiv_1910_01095

open OMA.S_arxiv_1910_01095
open MvPolynomial

private def boundedPolynomials (K : Type) [Field K] (n d : ℕ) :
    Submodule K (MvPolynomial (Fin n) K) where
  carrier := {p | p.totalDegree ≤ d}
  zero_mem' := by simp
  add_mem' hp hq := (totalDegree_add _ _).trans (max_le hp hq)
  smul_mem' r _ hp := (totalDegree_smul_le r _).trans hp

/-- Express the coefficient functional on a block as a weighted sum of point evaluations. -/
private theorem exists_coefficient_weights {K : Type} [Field K] {n d : ℕ}
    (S : Finset (Fin n → K)) (hS : DegreeExceeds S d) (α : Fin n →₀ ℕ) :
    ∃ w : S → K, ∀ b : Fin n →₀ ℕ, (∑ j, b j) ≤ d →
      (∑ x : S, w x * ∏ j, x.val j ^ b j) = if b = α then 1 else 0 := by
  classical
  let V := boundedPolynomials K n d
  let E : V →ₗ[K] (S → K) :=
    LinearMap.pi fun x => (aeval x.val).toLinearMap.comp V.subtype
  have hE : LinearMap.ker E = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro q hq
    apply Subtype.ext
    exact hS _ q.property (fun x hx => congrFun hq ⟨x, hx⟩)
  obtain ⟨B, hB⟩ := E.exists_leftInverse_of_injective hE
  let L : (S → K) →ₗ[K] K := (lcoeff K α).comp (V.subtype.comp B)
  have hL (q : V) : L (E q) = coeff α q.val := by
    have hq : B (E q) = q := DFunLike.congr_fun hB q
    change coeff α ((B (E q)).val) = coeff α q.val
    rw [hq]
  let w : S → K := fun x => L (Pi.single x (1 : K))
  have hw (f : S → K) : L f = ∑ x : S, w x * f x := by
    conv_lhs => rw [← LinearMap.sum_single_apply (fun _ : S => K) f]
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hsingle : Pi.single x (f x) = f x • Pi.single x (1 : K) := by
      simpa only [smul_eq_mul, mul_one] using (Pi.single_smul' x (f x) (1 : K))
    rw [hsingle, map_smul]
    exact mul_comm _ _
  refine ⟨w, fun b hb => ?_⟩
  let q : V := ⟨monomial b 1, by
    change (monomial b (1 : K)).totalDegree ≤ d
    simpa [totalDegree_monomial b one_ne_zero, Finsupp.sum_fintype] using hb⟩
  have hqb (x : S) : E q x = ∏ j, x.val j ^ b j := by
    change eval x.val (monomial b 1) = _
    rw [eval_monomial, one_mul, Finsupp.prod_fintype]
    exact fun _ => pow_zero _
  calc
    (∑ x : S, w x * ∏ j, x.val j ^ b j) = L (E q) := by
      rw [hw]
      simp only [hqb]
    _ = if b = α then 1 else 0 := by rw [hL]; exact coeff_monomial _ _ _

private noncomputable def blockExponent {m : ℕ} {widths : Fin m → ℕ}
    (a : Variables widths →₀ ℕ) (i : Fin m) : Fin (widths i) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => a ⟨i, j⟩

private theorem eval_as_block_sum {K : Type} [Field K] {m : ℕ} {widths : Fin m → ℕ}
    (p : MvPolynomial (Variables widths) K) (t : (i : Fin m) → Fin (widths i) → K) :
    eval (fun j => t j.1 j.2) p =
      ∑ a ∈ p.support, coeff a p * ∏ i, ∏ j, t i j ^ blockExponent a i j := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [eval_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sigma]
  rfl

theorem grid_nonzero {K : Type} [Field K] {m : ℕ} {widths : Fin m → ℕ}
    (p : MvPolynomial (Variables widths) K) (d : Fin m → ℕ)
    (S : (i : Fin m) → Finset (Fin (widths i) → K))
    (hbound : ∀ a ∈ p.support, ∀ i, monomialBlockDegree a i ≤ d i)
    (α : Variables widths →₀ ℕ) (hα : α ∈ p.support)
    (hS : ∀ i, DegreeExceeds (S i) (d i)) :
    ∃ t : (i : Fin m) → Fin (widths i) → K, (∀ i, t i ∈ S i) ∧
      eval (fun j => t j.1 j.2) p ≠ 0 := by
  classical
  choose w hw using fun i : Fin m =>
    exists_coefficient_weights (S i) (hS i) (blockExponent α i)
  let blockSum (i : Fin m) (a : Variables widths →₀ ℕ) : K :=
    ∑ x : S i, w i x * ∏ j, x.val j ^ blockExponent a i j
  have hblock (a : Variables widths →₀ ℕ) (ha : a ∈ p.support) (i : Fin m) :
      blockSum i a = if blockExponent a i = blockExponent α i then 1 else 0 :=
    hw i (blockExponent a i) (hbound a ha i)
  have hprod (a : Variables widths →₀ ℕ) (ha : a ∈ p.support) (hne : a ≠ α) :
      (∏ i, blockSum i a) = 0 := by
    have hdiffer : ∃ i, blockExponent a i ≠ blockExponent α i := by
      by_contra! heq
      apply hne
      ext ⟨i, j⟩
      exact DFunLike.congr_fun (heq i) j
    obtain ⟨i, hi⟩ := hdiffer
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hblock a ha i, if_neg hi])
  have hfactor (a : Variables widths →₀ ℕ) :
      (∑ t : (i : Fin m) → ↥(S i), (∏ i, w i (t i)) *
          ∏ i, ∏ j, (t i).val j ^ blockExponent a i j) =
        ∏ i, blockSum i a := by
    simp only [blockSum, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.prod_mul_distrib]
  have heval (t : (i : Fin m) → ↥(S i)) :
      eval (fun j => (t j.1).val j.2) p =
        ∑ a ∈ p.support, coeff a p * ∏ i, ∏ j, (t i).val j ^ blockExponent a i j :=
    eval_as_block_sum p (fun i => (t i).val)
  have hsum :
      (∑ t : (i : Fin m) → ↥(S i), (∏ i, w i (t i)) *
          eval (fun j => (t j.1).val j.2) p) = coeff α p := by
    calc
      _ = ∑ a ∈ p.support, coeff a p * ∏ i, blockSum i a := by
        simp only [heval, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← hfactor, Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring
      _ = coeff α p := by
        rw [Finset.sum_eq_single α]
        · simp [hblock α hα]
        · intro a ha hne
          rw [hprod a ha hne, mul_zero]
        · exact fun h => (h hα).elim
  by_contra! h
  have hv (t : (i : Fin m) → ↥(S i)) : eval (fun j => (t j.1).val j.2) p = 0 :=
    h (fun i => (t i).val) (fun i => (t i).property)
  simp only [hv, mul_zero, Finset.sum_const_zero] at hsum
  exact (mem_support_iff.mp hα) hsum.symm

end OMA.P_arxiv_1910_01095

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_01095.main := by
  intro K _ m widths _ _ p d S hbound hwitness hS
  obtain ⟨α, hα, _⟩ := hwitness
  exact OMA.P_arxiv_1910_01095.grid_nonzero p d S hbound α hα hS
