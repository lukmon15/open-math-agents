import OMAStatements.S_mo_156254
import Mathlib

namespace OMA.P_mo_156254

open MvPolynomial

/-- The field of algebraic numbers inside the complex numbers. -/
noncomputable abbrev K : IntermediateField ℚ ℂ := algebraicClosure ℚ ℂ

instance instACK : IsAlgClosed K := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed

/-- Apply a `K`-linear functional to every coefficient. -/
noncomputable def G {σ : Type*} (φ : ℂ →ₗ[K] K) (f : MvPolynomial σ ℂ) : MvPolynomial σ K :=
  ∑ m ∈ f.support, monomial m (φ (coeff m f))

lemma eval_G {σ : Type*} (φ : ℂ →ₗ[K] K) (f : MvPolynomial σ ℂ) (a : σ → K) :
    eval a (G φ f) = φ (eval (fun i => (a i : ℂ)) f) := by
  have h1 := congrArg (eval (fun i => (a i : ℂ))) (support_sum_monomial_coeff f)
  rw [map_sum] at h1
  simp only [eval_monomial] at h1
  rw [← h1, map_sum, G, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval_monomial]
  have h2 : (m.prod fun i e => (a i : ℂ) ^ e) = ((m.prod fun i e => a i ^ e : K) : ℂ) := by
    simp [Finsupp.prod]
  have h3 : ∀ (k : K) (c : ℂ), c * (k : ℂ) = k • c := by
    intro k c
    rw [Algebra.smul_def, mul_comm]
    rfl
  rw [h2, h3, map_smul, smul_eq_mul, mul_comm]

lemma null {n : ℕ} (S : Finset (MvPolynomial (Fin n) ℚ)) (g : MvPolynomial (Fin n) K)
    (hg : ∀ a : Fin n → K, (∀ p ∈ S, aeval a p = 0) → eval a g = 0)
    (x : Fin n → ℂ) (hx : ∀ p ∈ S, aeval x p = 0) : aeval x g = 0 := by
  set I : Ideal (MvPolynomial (Fin n) K) :=
    Ideal.span ((fun p => map (algebraMap ℚ K) p) '' (S : Set (MvPolynomial (Fin n) ℚ))) with hI
  have hmem : g ∈ vanishingIdeal K (zeroLocus K I) := by
    intro a ha
    rw [aeval_eq_eval]
    apply hg
    intro p hp
    have := ha (map (algebraMap ℚ K) p) (Ideal.subset_span ⟨p, hp, rfl⟩)
    rwa [aeval_map_algebraMap] at this
  rw [vanishingIdeal_zeroLocus_eq_radical] at hmem
  obtain ⟨k, hk⟩ := hmem
  have hle : I ≤ RingHom.ker (aeval x : MvPolynomial (Fin n) K →ₐ[K] ℂ) := by
    rw [hI, Ideal.span_le]
    rintro _ ⟨p, hp, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker]
    rw [aeval_map_algebraMap]
    exact hx p hp
  have h := hle hk
  rw [RingHom.mem_ker, map_pow] at h
  exact eq_zero_of_pow_eq_zero h

lemma decomp {σ ι : Type*} (b : Module.Basis ι K ℂ) (f : MvPolynomial σ ℂ) (x : σ → ℂ)
    (h : ∀ i, aeval x (G (b.coord i) f) = 0) : eval x f = 0 := by
  classical
  let T : Finset ι := f.support.biUnion fun m => (b.repr (coeff m f)).support
  have hc : ∀ m ∈ f.support, coeff m f = ∑ i ∈ T, ((b.repr (coeff m f) i : K) : ℂ) * b i := by
    intro m hm
    conv_lhs => rw [← b.linearCombination_repr (coeff m f)]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    have hsub : (b.repr (coeff m f)).support ⊆ T := by
      intro i hi
      exact Finset.mem_biUnion.mpr ⟨m, hm, hi⟩
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def]
      rfl
    · intro i _ hi
      rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
  have h1 := congrArg (eval x) (support_sum_monomial_coeff f)
  rw [map_sum] at h1
  simp only [eval_monomial] at h1
  rw [← h1]
  have h2 : ∀ i, ∑ m ∈ f.support, ((b.repr (coeff m f) i : K) : ℂ) * (m.prod fun j e => x j ^ e)
      = 0 := by
    intro i
    have := h i
    rw [G, map_sum] at this
    simp only [aeval_monomial] at this
    exact this
  calc ∑ m ∈ f.support, coeff m f * (m.prod fun j e => x j ^ e)
      = ∑ m ∈ f.support, ∑ i ∈ T,
          b i * (((b.repr (coeff m f) i : K) : ℂ) * (m.prod fun j e => x j ^ e)) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        conv_lhs => rw [hc m hm]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = ∑ i ∈ T, b i *
          ∑ m ∈ f.support, ((b.repr (coeff m f) i : K) : ℂ) * (m.prod fun j e => x j ^ e) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
    _ = 0 := by
        simp only [h2, mul_zero, Finset.sum_const_zero]

end OMA.P_mo_156254

theorem OMA.solution : type_of% @OMA.S_mo_156254.main := by
  intro n S f hf x hx
  apply OMA.P_mo_156254.decomp (Module.Basis.ofVectorSpace OMA.P_mo_156254.K ℂ) f x
  intro i
  apply OMA.P_mo_156254.null S _ _ x hx
  intro a ha
  rw [OMA.P_mo_156254.eval_G, hf, map_zero]
  · intro j
    exact mem_algebraicClosure_iff.mp (a j).2
  · intro p hp
    have h := congrArg (algebraMap OMA.P_mo_156254.K ℂ) (ha p hp)
    rw [map_zero, ← MvPolynomial.aeval_algebraMap_apply] at h
    exact h
